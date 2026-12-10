{-# LANGUAGE BangPatterns, MagicHash, UnboxedTuples #-}
{-# OPTIONS_GHC -Wall -fwarn-tabs #-}
-- |
-- Module      : Data.Text.Internal.Read.Lexer
-- License     : BSD-2-Clause
-- Portability : GHC
--
-- Single-pass ASCII decimal and exponential scanners operating directly
-- on UTF-8 'ByteArray#' buffers without intermediate allocations, plus
-- a chunk-stepping fallback for lazy 'Data.Text.Lazy.Text' inputs that
-- straddle chunk boundaries.
module Data.Text.Internal.Read.Lexer
    ( scanSignedNumber
    , scanExactIntegerBA
    , LazyScanResult(..)
    , scanLazyNumber
    , scanExactIntegerLazy
    , isDotOrE
    ) where

import Data.Array.Byte (ByteArray(..))
import Data.Text.Internal (Text(..))
import qualified Data.Text.Internal.Lazy as TL
import Data.Text.Internal.Read (maxExponentDigits)
import Data.Word (Word8, Word64)
import GHC.Exts
import GHC.Word (Word8(..))

----------------------------------------------------------------
-- ASCII byte constants & small helpers

asciiZero, asciiDot, asciiPlus, asciiMinus, asciiLowerE, asciiUpperE :: Word8
asciiZero   = 0x30 -- '0'
asciiDot    = 0x2E -- '.'
asciiPlus   = 0x2B -- '+'
asciiMinus  = 0x2D -- '-'
asciiLowerE = 0x65 -- 'e'
asciiUpperE = 0x45 -- 'E'

peekByte :: ByteArray# -> Int# -> Word8
{-# INLINE peekByte #-}
peekByte ba# i# = W8# (indexWord8Array# ba# i#)

isDigitByte :: Word8 -> Bool
{-# INLINE isDigitByte #-}
isDigitByte w = w - asciiZero <= 9

isExpMarker :: Word8 -> Bool
{-# INLINE isExpMarker #-}
isExpMarker c = c == asciiLowerE || c == asciiUpperE

isDotOrE :: Word8 -> Bool
{-# INLINE isDotOrE #-}
isDotOrE c = c == asciiDot || c == asciiLowerE || c == asciiUpperE

hasFractionalPart :: ByteArray# -> Int# -> Int# -> Bool
{-# INLINE hasFractionalPart #-}
hasFractionalPart ba# end# i# =
    isTrue# ((i# +# 1#) <# end#)
    && peekByte ba# i# == asciiDot
    && isDigitByte (peekByte ba# (i# +# 1#))

word8ToInt# :: Word8 -> Int#
{-# INLINE word8ToInt# #-}
word8ToInt# w = case fromIntegral w :: Int of I# i# -> i#

clampInc# :: Int# -> Int#
{-# INLINE clampInc# #-}
clampInc# e# = if isTrue# (e# <# 10000000#) then e# +# 1# else e#

clampDec# :: Int# -> Int#
{-# INLINE clampDec# #-}
clampDec# e# = if isTrue# (e# ># -10000000#) then e# -# 1# else e#

clampInc :: Int -> Int
{-# INLINE clampInc #-}
clampInc e = if e < 10000000 then e + 1 else e

clampDec :: Int -> Int
{-# INLINE clampDec #-}
clampDec e = if e > -10000000 then e - 1 else e

----------------------------------------------------------------
-- Stage 1: Fast unboxed ByteArray# scanner into (Word64, Int)

-- | Scan a signed decimal/exponential number starting at @off#@ of length
-- @len#@ in @ba#@.
--
-- Returns @(# status#, consumed#, mantissa, exp10, truncated# #)@ where
-- @status#@ is:
--
--   * @0#@: input does not start with a digit (after optional sign)
--   * @-1#@: exponent out of range (more than 'maxExponentDigits' significant digits)
--   * @1#@: positive (or unsigned) number succeeded
--   * @2#@: negative number succeeded
scanSignedNumber :: ByteArray# -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanSignedNumber #-}
scanSignedNumber ba# off# len#
    | isTrue# (len# <=# 0#) = (# 0#, 0#, 0, 0, 0# #)
    | otherwise =
        let !end# = off# +# len#
            !c0   = peekByte ba# off#
        in if c0 == asciiMinus
           then scanAfterSign ba# off# end# (off# +# 1#) 2#
           else if c0 == asciiPlus
                then scanAfterSign ba# off# end# (off# +# 1#) 1#
                else scanAfterSign ba# off# end# off#         1#

scanAfterSign :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanAfterSign #-}
scanAfterSign ba# off# end# i# signStatus#
    | isTrue# (i# >=# end#) || not (isDigitByte (peekByte ba# i#)) = (# 0#, 0#, 0, 0, 0# #)
    | otherwise = skipLeadZeros ba# off# end# i# signStatus#

skipLeadZeros :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE skipLeadZeros #-}
skipLeadZeros ba# off# end# i# signStatus#
    | isTrue# (i# <# end#) && peekByte ba# i# == asciiZero =
        skipLeadZeros ba# off# end# (i# +# 1#) signStatus#
    | otherwise =
        scanIntDigits ba# off# end# i# signStatus# 0 0# 0# 0#

scanIntDigits :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Word64 -> Int# -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanIntDigits #-}
scanIntDigits ba# off# end# i# signStatus# !mant !ndig !exp10 !trunc
    | isTrue# (i# <# end#) && d <= 9 =
        if isTrue# (ndig <# 19#)
        then scanIntDigits ba# off# end# (i# +# 1#) signStatus# (mant * 10 + fromIntegral d) (ndig +# 1#) exp10 trunc
        else scanIntDigits ba# off# end# (i# +# 1#) signStatus# mant ndig (clampInc# exp10) (if d /= 0 then 1# else trunc)
    | otherwise =
        scanDot ba# off# end# i# signStatus# mant ndig exp10 trunc
  where
    d = peekByte ba# i# - asciiZero

scanDot :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Word64 -> Int# -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanDot #-}
scanDot ba# off# end# i# signStatus# !mant !ndig !exp10 !trunc
    | not (hasFractionalPart ba# end# i#) = scanExponent ba# off# end# i# signStatus# mant exp10 trunc
    | isTrue# (ndig ==# 0#)               = skipFracZeros ba# off# end# (i# +# 1#) signStatus# exp10
    | otherwise                           = scanFracDigits ba# off# end# (i# +# 1#) signStatus# mant ndig exp10 trunc

skipFracZeros :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE skipFracZeros #-}
skipFracZeros ba# off# end# i# signStatus# !exp10
    | isTrue# (i# <# end#) && peekByte ba# i# == asciiZero =
        skipFracZeros ba# off# end# (i# +# 1#) signStatus# (clampDec# exp10)
    | otherwise =
        scanFracDigits ba# off# end# i# signStatus# 0 0# exp10 0#

scanFracDigits :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Word64 -> Int# -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanFracDigits #-}
scanFracDigits ba# off# end# i# signStatus# !mant !ndig !exp10 !trunc
    | isTrue# (i# <# end#) && d <= 9 =
        if isTrue# (ndig <# 19#)
        then scanFracDigits ba# off# end# (i# +# 1#) signStatus# (mant * 10 + fromIntegral d) (ndig +# 1#) (exp10 -# 1#) trunc
        else scanFracDigits ba# off# end# (i# +# 1#) signStatus# mant ndig exp10 (if d /= 0 then 1# else trunc)
    | otherwise =
        scanExponent ba# off# end# i# signStatus# mant exp10 trunc
  where
    d = peekByte ba# i# - asciiZero

scanExponent :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Word64 -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanExponent #-}
scanExponent ba# off# end# i# signStatus# !mant !exp10 !trunc
    | isTrue# (i# <# end#) && isExpMarker (peekByte ba# i#) =
        scanExpSign ba# off# end# i# (i# +# 1#) signStatus# mant exp10 trunc
    | otherwise =
        (# signStatus#, i# -# off#, mant, I# exp10, trunc #)

scanExpSign :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Int# -> Word64 -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanExpSign #-}
scanExpSign ba# off# end# eStart# j# signStatus# !mant !exp10 !trunc
    | isTrue# (j# >=# end#) = (# signStatus#, eStart# -# off#, mant, I# exp10, trunc #)
    | c == asciiMinus       = scanExpFirst ba# off# end# eStart# (j# +# 1#) True  signStatus# mant exp10 trunc
    | c == asciiPlus        = scanExpFirst ba# off# end# eStart# (j# +# 1#) False signStatus# mant exp10 trunc
    | otherwise             = scanExpFirst ba# off# end# eStart# j#         False signStatus# mant exp10 trunc
  where
    c = peekByte ba# j#

scanExpFirst :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Bool -> Int# -> Word64 -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanExpFirst #-}
scanExpFirst ba# off# end# eStart# j# !neg signStatus# !mant !exp10 !trunc
    | isTrue# (j# <# end#) && d <= 9 =
        if d == 0
        then skipExpZeros ba# off# end# (j# +# 1#) neg signStatus# mant exp10 trunc
        else scanExpDigits ba# off# end# (j# +# 1#) (word8ToInt# d) 1# neg signStatus# mant exp10 trunc
    | otherwise =
        (# signStatus#, eStart# -# off#, mant, I# exp10, trunc #)
  where
    d = peekByte ba# j# - asciiZero

skipExpZeros :: ByteArray# -> Int# -> Int# -> Int# -> Bool -> Int# -> Word64 -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE skipExpZeros #-}
skipExpZeros ba# off# end# j# !neg signStatus# !mant !exp10 !trunc
    | isTrue# (j# <# end#) && peekByte ba# j# == asciiZero =
        skipExpZeros ba# off# end# (j# +# 1#) neg signStatus# mant exp10 trunc
    | otherwise =
        scanExpDigits ba# off# end# j# 0# 0# neg signStatus# mant exp10 trunc

scanExpDigits :: ByteArray# -> Int# -> Int# -> Int# -> Int# -> Int# -> Bool -> Int# -> Word64 -> Int# -> Int# -> (# Int#, Int#, Word64, Int, Int# #)
{-# INLINE scanExpDigits #-}
scanExpDigits ba# off# end# j# !acc !edig !neg signStatus# !mant !exp10 !trunc
    | isTrue# (j# <# end#) && d <= 9 =
        if isTrue# (edig >=# maxExpDig#)
        then (# -1#, 0#, 0, 0, 0# #)
        else scanExpDigits ba# off# end# (j# +# 1#) ((acc *# 10#) +# word8ToInt# d) (edig +# 1#) neg signStatus# mant exp10 trunc
    | otherwise =
        (# signStatus#, j# -# off#, mant, I# (if neg then exp10 -# acc else exp10 +# acc), trunc #)
  where
    d = peekByte ba# j# - asciiZero
    !(I# maxExpDig#) = maxExponentDigits

-- | Re-scan an already-validated @[off#, off# + len#)@ slice (which may begin
-- with @\'+\'@ or @\'-\'@) into an exact @(mantissa :: Integer, exp10 :: Int)@
-- pair, capping significant digits at @maxDig@ and collapsing any non-zero
-- trailing digits into a sticky @1@.
scanExactIntegerBA :: Int -> ByteArray# -> Int# -> Int# -> (Integer, Int)
scanExactIntegerBA !maxDig ba# off# len# =
    let !end#   = off# +# len#
        !c0     = peekByte ba# off#
        !start# = if c0 == asciiMinus || c0 == asciiPlus then off# +# 1# else off#
    in exactSkipLead maxDig ba# end# start#

exactSkipLead :: Int -> ByteArray# -> Int# -> Int# -> (Integer, Int)
exactSkipLead !maxDig ba# end# i#
    | isTrue# (i# <# end#) && peekByte ba# i# == asciiZero =
        exactSkipLead maxDig ba# end# (i# +# 1#)
    | otherwise =
        exactIntDigits maxDig ba# end# i# 0 0 0 False

exactIntDigits :: Int -> ByteArray# -> Int# -> Int# -> Integer -> Int -> Int -> Bool -> (Integer, Int)
exactIntDigits !maxDig ba# end# i# !acc !ndig !exp10 !sticky
    | isTrue# (i# <# end#) && d <= 9 =
        if ndig < maxDig
        then exactIntDigits maxDig ba# end# (i# +# 1#) (acc * 10 + fromIntegral d) (ndig + 1) exp10 sticky
        else exactIntDigits maxDig ba# end# (i# +# 1#) acc ndig (exp10 + 1) (sticky || d /= 0)
    | otherwise =
        exactDot maxDig ba# end# i# acc ndig exp10 sticky
  where
    d = peekByte ba# i# - asciiZero

exactDot :: Int -> ByteArray# -> Int# -> Int# -> Integer -> Int -> Int -> Bool -> (Integer, Int)
exactDot !maxDig ba# end# i# !acc !ndig !exp10 !sticky
    | not (hasFractionalPart ba# end# i#) = exactFinish ba# end# i# acc exp10 sticky
    | ndig == 0                           = exactSkipFracZeros maxDig ba# end# (i# +# 1#) exp10
    | otherwise                           = exactFracDigits maxDig ba# end# (i# +# 1#) acc ndig exp10 sticky

exactSkipFracZeros :: Int -> ByteArray# -> Int# -> Int# -> Int -> (Integer, Int)
exactSkipFracZeros !maxDig ba# end# i# !exp10
    | isTrue# (i# <# end#) && peekByte ba# i# == asciiZero =
        exactSkipFracZeros maxDig ba# end# (i# +# 1#) (exp10 - 1)
    | otherwise =
        exactFracDigits maxDig ba# end# i# 0 0 exp10 False

exactFracDigits :: Int -> ByteArray# -> Int# -> Int# -> Integer -> Int -> Int -> Bool -> (Integer, Int)
exactFracDigits !maxDig ba# end# i# !acc !ndig !exp10 !sticky
    | isTrue# (i# <# end#) && d <= 9 =
        if ndig < maxDig
        then exactFracDigits maxDig ba# end# (i# +# 1#) (acc * 10 + fromIntegral d) (ndig + 1) (exp10 - 1) sticky
        else exactFracDigits maxDig ba# end# (i# +# 1#) acc ndig exp10 (sticky || d /= 0)
    | otherwise =
        exactFinish ba# end# i# acc exp10 sticky
  where
    d = peekByte ba# i# - asciiZero

exactFinish :: ByteArray# -> Int# -> Int# -> Integer -> Int -> Bool -> (Integer, Int)
exactFinish ba# end# i# !acc !exp10 !sticky =
    let !expFinal
            | isTrue# (i# <# end#) && isExpMarker (peekByte ba# i#) =
                exp10 + exactSignedExp ba# end# (i# +# 1#)
            | otherwise = exp10
    in if sticky then (acc * 10 + 1, expFinal - 1) else (acc, expFinal)

exactSignedExp :: ByteArray# -> Int# -> Int# -> Int
exactSignedExp ba# end# j#
    | isTrue# (j# >=# end#) = 0
    | c == asciiMinus       = negate (exactExpDigits ba# end# (j# +# 1#) 0)
    | c == asciiPlus        = exactExpDigits ba# end# (j# +# 1#) 0
    | otherwise             = exactExpDigits ba# end# j# 0
  where
    c = peekByte ba# j#

exactExpDigits :: ByteArray# -> Int# -> Int# -> Int -> Int
exactExpDigits ba# end# j# !acc
    | isTrue# (j# <# end#) && d <= 9 =
        exactExpDigits ba# end# (j# +# 1#) (acc * 10 + fromIntegral d)
    | otherwise = acc
  where
    d = peekByte ba# j# - asciiZero

----------------------------------------------------------------
-- Lazy Text chunk-stepping scanner (fallback for chunk boundaries)

data LazyScanResult
    = LazyInvalidDigit
    | LazyExpOutOfRange
    | LazyOk !Bool !Word64 !Int !Bool TL.Text

unconsByte :: TL.Text -> Maybe (Word8, TL.Text)
{-# INLINE unconsByte #-}
unconsByte TL.Empty = Nothing
unconsByte (TL.Chunk (Text arr@(ByteArray ba#) off@(I# off#) len) ts) =
    let !b = peekByte ba# off#
        !rest = if len <= 1 then ts else TL.Chunk (Text arr (off + 1) (len - 1)) ts
    in Just (b, rest)

scanLazyNumber :: TL.Text -> LazyScanResult
scanLazyNumber tl0 = case unconsByte tl0 of
    Nothing -> LazyInvalidDigit
    Just (c0, tl1)
        | c0 == asciiMinus -> lazyAfterSign True  tl1
        | c0 == asciiPlus  -> lazyAfterSign False tl1
        | otherwise        -> lazyAfterSign False tl0

lazyAfterSign :: Bool -> TL.Text -> LazyScanResult
lazyAfterSign !neg tl = case unconsByte tl of
    Just (c, _) | isDigitByte c -> lazySkipLead neg tl
    _                           -> LazyInvalidDigit

lazySkipLead :: Bool -> TL.Text -> LazyScanResult
lazySkipLead !neg tl = case unconsByte tl of
    Just (c, tl') | c == asciiZero -> lazySkipLead neg tl'
    _                              -> lazyIntDigits neg 0 0 0 False tl

lazyIntDigits :: Bool -> Word64 -> Int -> Int -> Bool -> TL.Text -> LazyScanResult
lazyIntDigits !neg !mant !ndig !exp10 !trunc tl = case unconsByte tl of
    Just (c, tl') | d <= 9 ->
        if ndig < 19
        then lazyIntDigits neg (mant * 10 + fromIntegral d) (ndig + 1) exp10 trunc tl'
        else lazyIntDigits neg mant ndig (clampInc exp10) (trunc || d /= 0) tl'
      where d = c - asciiZero
    _ -> lazyDot neg mant ndig exp10 trunc tl

lazyDot :: Bool -> Word64 -> Int -> Int -> Bool -> TL.Text -> LazyScanResult
lazyDot !neg !mant !ndig !exp10 !trunc tl = case unconsByte tl of
    Just (c, tl1) | c == asciiDot -> case unconsByte tl1 of
        Just (c2, _) | isDigitByte c2 ->
            if ndig == 0
            then lazySkipFracZeros neg exp10 tl1
            else lazyFracDigits neg mant ndig exp10 trunc tl1
        _ -> lazyExponent neg mant exp10 trunc tl
    _ -> lazyExponent neg mant exp10 trunc tl

lazySkipFracZeros :: Bool -> Int -> TL.Text -> LazyScanResult
lazySkipFracZeros !neg !exp10 tl = case unconsByte tl of
    Just (c, tl') | c == asciiZero -> lazySkipFracZeros neg (clampDec exp10) tl'
    _                              -> lazyFracDigits neg 0 0 exp10 False tl

lazyFracDigits :: Bool -> Word64 -> Int -> Int -> Bool -> TL.Text -> LazyScanResult
lazyFracDigits !neg !mant !ndig !exp10 !trunc tl = case unconsByte tl of
    Just (c, tl') | d <= 9 ->
        if ndig < 19
        then lazyFracDigits neg (mant * 10 + fromIntegral d) (ndig + 1) (exp10 - 1) trunc tl'
        else lazyFracDigits neg mant ndig exp10 (trunc || d /= 0) tl'
      where d = c - asciiZero
    _ -> lazyExponent neg mant exp10 trunc tl

lazyExponent :: Bool -> Word64 -> Int -> Bool -> TL.Text -> LazyScanResult
lazyExponent !neg !mant !exp10 !trunc tl = case unconsByte tl of
    Just (c, tl1) | isExpMarker c -> case unconsByte tl1 of
        Nothing -> LazyOk neg mant exp10 trunc tl
        Just (sc, tl2)
            | sc == asciiMinus -> lazyExpFirst neg mant exp10 trunc tl True  tl2
            | sc == asciiPlus  -> lazyExpFirst neg mant exp10 trunc tl False tl2
            | otherwise        -> lazyExpFirst neg mant exp10 trunc tl False tl1
    _ -> LazyOk neg mant exp10 trunc tl

lazyExpFirst :: Bool -> Word64 -> Int -> Bool -> TL.Text -> Bool -> TL.Text -> LazyScanResult
lazyExpFirst !neg !mant !exp10 !trunc eStart !eNeg tl = case unconsByte tl of
    Just (c, tl') | d <= 9 ->
        if d == 0
        then lazySkipExpZeros neg mant exp10 trunc eNeg tl'
        else lazyExpDigits neg mant exp10 trunc eNeg (fromIntegral d) 1 tl'
      where d = c - asciiZero
    _ -> LazyOk neg mant exp10 trunc eStart

lazySkipExpZeros :: Bool -> Word64 -> Int -> Bool -> Bool -> TL.Text -> LazyScanResult
lazySkipExpZeros !neg !mant !exp10 !trunc !eNeg tl = case unconsByte tl of
    Just (c, tl') | c == asciiZero -> lazySkipExpZeros neg mant exp10 trunc eNeg tl'
    _                              -> lazyExpDigits neg mant exp10 trunc eNeg 0 0 tl

lazyExpDigits :: Bool -> Word64 -> Int -> Bool -> Bool -> Int -> Int -> TL.Text -> LazyScanResult
lazyExpDigits !neg !mant !exp10 !trunc !eNeg !acc !edig tl = case unconsByte tl of
    Just (c, tl') | d <= 9 ->
        if edig >= maxExponentDigits
        then LazyExpOutOfRange
        else lazyExpDigits neg mant exp10 trunc eNeg (acc * 10 + fromIntegral d) (edig + 1) tl'
      where d = c - asciiZero
    _ -> LazyOk neg mant (if eNeg then exp10 - acc else exp10 + acc) trunc tl

----------------------------------------------------------------
-- Stage 4 exact re-scanner for Lazy Text (>19-digit boundary inputs)

scanExactIntegerLazy :: Int -> TL.Text -> (Integer, Int)
scanExactIntegerLazy !maxDig tl0 =
    let tl1 = case unconsByte tl0 of
            Just (c, rest) | c == asciiMinus || c == asciiPlus -> rest
            _                                                  -> tl0
    in lazyExactSkipLead maxDig tl1

lazyExactSkipLead :: Int -> TL.Text -> (Integer, Int)
lazyExactSkipLead !maxDig tl = case unconsByte tl of
    Just (c, tl') | c == asciiZero -> lazyExactSkipLead maxDig tl'
    _                              -> lazyExactIntDigits maxDig 0 0 0 False tl

lazyExactIntDigits :: Int -> Integer -> Int -> Int -> Bool -> TL.Text -> (Integer, Int)
lazyExactIntDigits !maxDig !acc !ndig !exp10 !sticky tl = case unconsByte tl of
    Just (c, tl') | d <= 9 ->
        if ndig < maxDig
        then lazyExactIntDigits maxDig (acc * 10 + fromIntegral d) (ndig + 1) exp10 sticky tl'
        else lazyExactIntDigits maxDig acc ndig (exp10 + 1) (sticky || d /= 0) tl'
      where d = c - asciiZero
    _ -> lazyExactDot maxDig acc ndig exp10 sticky tl

lazyExactDot :: Int -> Integer -> Int -> Int -> Bool -> TL.Text -> (Integer, Int)
lazyExactDot !maxDig !acc !ndig !exp10 !sticky tl = case unconsByte tl of
    Just (c, tl1) | c == asciiDot -> case unconsByte tl1 of
        Just (c2, _) | isDigitByte c2 ->
            if ndig == 0
            then lazyExactSkipFracZeros maxDig exp10 tl1
            else lazyExactFracDigits maxDig acc ndig exp10 sticky tl1
        _ -> lazyExactFinish acc exp10 sticky tl
    _ -> lazyExactFinish acc exp10 sticky tl

lazyExactSkipFracZeros :: Int -> Int -> TL.Text -> (Integer, Int)
lazyExactSkipFracZeros !maxDig !exp10 tl = case unconsByte tl of
    Just (c, tl') | c == asciiZero -> lazyExactSkipFracZeros maxDig (exp10 - 1) tl'
    _                              -> lazyExactFracDigits maxDig 0 0 exp10 False tl

lazyExactFracDigits :: Int -> Integer -> Int -> Int -> Bool -> TL.Text -> (Integer, Int)
lazyExactFracDigits !maxDig !acc !ndig !exp10 !sticky tl = case unconsByte tl of
    Just (c, tl') | d <= 9 ->
        if ndig < maxDig
        then lazyExactFracDigits maxDig (acc * 10 + fromIntegral d) (ndig + 1) (exp10 - 1) sticky tl'
        else lazyExactFracDigits maxDig acc ndig exp10 (sticky || d /= 0) tl'
      where d = c - asciiZero
    _ -> lazyExactFinish acc exp10 sticky tl

lazyExactFinish :: Integer -> Int -> Bool -> TL.Text -> (Integer, Int)
lazyExactFinish !acc !exp10 !sticky tl =
    let !expFinal = case unconsByte tl of
            Just (c, tl1) | isExpMarker c -> exp10 + lazyExactSignedExp tl1
            _                             -> exp10
    in if sticky then (acc * 10 + 1, expFinal - 1) else (acc, expFinal)

lazyExactSignedExp :: TL.Text -> Int
lazyExactSignedExp tl = case unconsByte tl of
    Nothing -> 0
    Just (c, tl')
        | c == asciiMinus -> negate (lazyExactExpDigits 0 tl')
        | c == asciiPlus  -> lazyExactExpDigits 0 tl'
        | otherwise       -> lazyExactExpDigits 0 tl

lazyExactExpDigits :: Int -> TL.Text -> Int
lazyExactExpDigits !acc tl = case unconsByte tl of
    Just (c, tl') | d <= 9 -> lazyExactExpDigits (acc * 10 + fromIntegral d) tl'
      where d = c - asciiZero
    _ -> acc

{-# LANGUAGE BangPatterns, CPP, MagicHash, UnboxedTuples #-}
{-# OPTIONS_GHC -Wall -fwarn-tabs #-}
-- |
-- Module      : Data.Text.Internal.Read.FastFloat
-- License     : BSD-2-Clause
-- Portability : GHC
--
-- Fast, bit-exact IEEE 754 round-to-nearest-even parsers for
-- 'Double' (binary64) and 'Float' (binary32), combining:
--
--   1. Single-pass unboxed 'ByteArray#' scanning ("Data.Text.Internal.Read.Lexer").
--   2. Clinger (1990) hardware FP fast path for short exact inputs.
--   3. Eisel-Lemire (2020) + Mushtak-Lemire (2022) 128-bit fast path
--      ("Data.Text.Internal.Read.Pow5").
--   4. Exact 'Integer' fallback ("Data.Text.Internal.Read.Exact")
--      for >19-digit truncated boundary inputs.
module Data.Text.Internal.Read.FastFloat
    ( readDoubleStrict
    , readFloatStrict
    , readDoubleLazy
    , readFloatLazy
    ) where

#include "MachDeps.h"

import Data.Array.Byte (ByteArray(..))
import Data.Bits (Bits(..), countLeadingZeros)
import Data.Text.Internal (Text(..))
import qualified Data.Text.Internal as T
import qualified Data.Text.Internal.Lazy as TL
import Data.Word (Word32, Word64)
#ifdef WORDS_BIGENDIAN
import Data.Word (byteSwap64)
#endif
import GHC.Exts
import GHC.Float (castWord64ToDouble, castWord32ToFloat)
import GHC.Word (Word8(..), Word64(..))

import Data.Text.Internal.Read.Exact
import Data.Text.Internal.Read.Lexer
import Data.Text.Internal.Read.Pow5

----------------------------------------------------------------
-- IEEE 754 constants

doubleMaxExactMantissa :: Word64
doubleMaxExactMantissa = 9007199254740991   -- 2^53 - 1

doubleInfBits, doubleImplicitBit, doubleCarryBit, doubleMantissaMask :: Word64
doubleInfBits      = 0x7FF0000000000000     -- +Infinity
doubleImplicitBit  = 0x0010000000000000     -- 2^52
doubleCarryBit     = 0x0020000000000000     -- 2^53
doubleMantissaMask = 0x000FFFFFFFFFFFFF     -- 2^52 - 1

floatMaxExactMantissa :: Word64
floatMaxExactMantissa = 16777215            -- 2^24 - 1

floatInfBits, floatMantissaMask :: Word32
floatInfBits      = 0x7F800000              -- +Infinity
floatMantissaMask = 0x007FFFFF              -- 2^23 - 1

floatImplicitBit, floatCarryBit :: Word64
floatImplicitBit = 0x00800000               -- 2^23
floatCarryBit    = 0x01000000               -- 2^24

-- | Fixed-point @log2(10) * 2^16@; exact for all @q in [-342, 308]@.
log2TenScaled :: Int
log2TenScaled = 152170 + 65536

----------------------------------------------------------------
-- Public entry points: Strict Text

readDoubleStrict :: Text -> Either String (Double, Text)
readDoubleStrict (Text arr@(ByteArray ba#) (I# off#) (I# len#)) =
    case scanSignedNumber ba# off# len# of
        (# 0#, _, _, _, _ #) -> Left "input does not start with a digit"
        (# -1#, _, _, _, _ #) -> Left "exponent out of range"
        (# status#, n#, mant, exp10, tr# #) ->
            let !mag  = convertDoubleBA ba# off# n# mant exp10 (isTrue# (tr# /=# 0#))
                !val  = if isTrue# (status# ==# 2#) then negate mag else mag
                !rest = if isTrue# (n# ==# len#)
                        then T.empty
                        else Text arr (I# (off# +# n#)) (I# (len# -# n#))
            in Right (val, rest)

readFloatStrict :: Text -> Either String (Float, Text)
readFloatStrict (Text arr@(ByteArray ba#) (I# off#) (I# len#)) =
    case scanSignedNumber ba# off# len# of
        (# 0#, _, _, _, _ #) -> Left "input does not start with a digit"
        (# -1#, _, _, _, _ #) -> Left "exponent out of range"
        (# status#, n#, mant, exp10, tr# #) ->
            let !mag  = convertFloatBA ba# off# n# mant exp10 (isTrue# (tr# /=# 0#))
                !val  = if isTrue# (status# ==# 2#) then negate mag else mag
                !rest = if isTrue# (n# ==# len#)
                        then T.empty
                        else Text arr (I# (off# +# n#)) (I# (len# -# n#))
            in Right (val, rest)

----------------------------------------------------------------
-- Public entry points: Lazy Text

readDoubleLazy :: TL.Text -> Either String (Double, TL.Text)
readDoubleLazy TL.Empty = Left "input does not start with a digit"
readDoubleLazy tl@(TL.Chunk t@(Text arr@(ByteArray ba#) (I# off#) (I# len#)) ts) =
    case ts of
        TL.Empty -> case readDoubleStrict t of
            Left msg          -> Left msg
            Right (val, rest) -> Right (val, toLazyRest rest)
        _ -> case scanSignedNumber ba# off# len# of
            (# -1#, _, _, _, _ #) -> Left "exponent out of range"
            (# 0#, _, _, _, _ #)
                -- A single-byte chunk containing '+' or '-' may be followed by digits in ts
                | isTrue# (len# >=# 2#) -> Left "input does not start with a digit"
                | otherwise -> readDoubleLazySlow tl
            (# status#, n#, mant, exp10, tr# #)
                | isTrue# ((n# +# 2#) <# len#)
                  || (isTrue# (n# <# len#) && not (isDotOrE (W8# (indexWord8Array# ba# (off# +# n#))))) ->
                    let !mag  = convertDoubleBA ba# off# n# mant exp10 (isTrue# (tr# /=# 0#))
                        !val  = if isTrue# (status# ==# 2#) then negate mag else mag
                        !rest = TL.Chunk (Text arr (I# (off# +# n#)) (I# (len# -# n#))) ts
                    in Right (val, rest)
                | otherwise -> readDoubleLazySlow tl

readDoubleLazySlow :: TL.Text -> Either String (Double, TL.Text)
readDoubleLazySlow tl = case scanLazyNumber tl of
    LazyInvalidDigit  -> Left "input does not start with a digit"
    LazyExpOutOfRange -> Left "exponent out of range"
    LazyOk !neg !mant !exp10 !trunc rest ->
        let !mag = convertDoubleLazy tl mant exp10 trunc
            !val = if neg then negate mag else mag
        in Right (val, rest)

readFloatLazy :: TL.Text -> Either String (Float, TL.Text)
readFloatLazy TL.Empty = Left "input does not start with a digit"
readFloatLazy tl@(TL.Chunk t@(Text arr@(ByteArray ba#) (I# off#) (I# len#)) ts) =
    case ts of
        TL.Empty -> case readFloatStrict t of
            Left msg          -> Left msg
            Right (val, rest) -> Right (val, toLazyRest rest)
        _ -> case scanSignedNumber ba# off# len# of
            (# -1#, _, _, _, _ #) -> Left "exponent out of range"
            (# 0#, _, _, _, _ #)
                | isTrue# (len# >=# 2#) -> Left "input does not start with a digit"
                | otherwise -> readFloatLazySlow tl
            (# status#, n#, mant, exp10, tr# #)
                | isTrue# ((n# +# 2#) <# len#)
                  || (isTrue# (n# <# len#) && not (isDotOrE (W8# (indexWord8Array# ba# (off# +# n#))))) ->
                    let !mag  = convertFloatBA ba# off# n# mant exp10 (isTrue# (tr# /=# 0#))
                        !val  = if isTrue# (status# ==# 2#) then negate mag else mag
                        !rest = TL.Chunk (Text arr (I# (off# +# n#)) (I# (len# -# n#))) ts
                    in Right (val, rest)
                | otherwise -> readFloatLazySlow tl

readFloatLazySlow :: TL.Text -> Either String (Float, TL.Text)
readFloatLazySlow tl = case scanLazyNumber tl of
    LazyInvalidDigit  -> Left "input does not start with a digit"
    LazyExpOutOfRange -> Left "exponent out of range"
    LazyOk !neg !mant !exp10 !trunc rest ->
        let !mag = convertFloatLazy tl mant exp10 trunc
            !val = if neg then negate mag else mag
        in Right (val, rest)

toLazyRest :: Text -> TL.Text
{-# INLINE toLazyRest #-}
toLazyRest t@(Text _ _ len)
    | len == 0  = TL.Empty
    | otherwise = TL.Chunk t TL.Empty

----------------------------------------------------------------
-- Top-level 4-stage orchestration

convertDoubleBA :: ByteArray# -> Int# -> Int# -> Word64 -> Int -> Bool -> Double
{-# INLINE convertDoubleBA #-}
convertDoubleBA ba# off# n# !mant !exp10 !truncated
    | mant == 0       = 0.0
    | isClingerDouble = clingerDouble mant exp10
    | not truncated   = castWord64ToDouble (eiselLemireDoubleBits mant exp10)
    | otherwise       = bracketDoubleBA ba# off# n# mant exp10
  where
    !isClingerDouble = not truncated && mant <= doubleMaxExactMantissa && exp10 >= -22 && exp10 <= 22

bracketDoubleBA :: ByteArray# -> Int# -> Int# -> Word64 -> Int -> Double
{-# INLINE bracketDoubleBA #-}
bracketDoubleBA ba# off# n# !mant !exp10
    | loBits == hiBits = castWord64ToDouble loBits
    | otherwise        = let !(exactM, exactQ) = scanExactIntegerBA doubleMaxExactDigits ba# off# n#
                         in castWord64ToDouble (exactDoubleBits exactM exactQ)
  where
    !loBits = eiselLemireDoubleBits mant exp10
    !hiBits = eiselLemireDoubleBits (mant + 1) exp10

convertDoubleLazy :: TL.Text -> Word64 -> Int -> Bool -> Double
{-# INLINE convertDoubleLazy #-}
convertDoubleLazy tl !mant !exp10 !truncated
    | mant == 0       = 0.0
    | isClingerDouble = clingerDouble mant exp10
    | not truncated   = castWord64ToDouble (eiselLemireDoubleBits mant exp10)
    | otherwise       =
        let !loBits = eiselLemireDoubleBits mant exp10
            !hiBits = eiselLemireDoubleBits (mant + 1) exp10
        in if loBits == hiBits
           then castWord64ToDouble loBits
           else let !(exactM, exactQ) = scanExactIntegerLazy doubleMaxExactDigits tl
                in castWord64ToDouble (exactDoubleBits exactM exactQ)
  where
    !isClingerDouble = not truncated && mant <= doubleMaxExactMantissa && exp10 >= -22 && exp10 <= 22

convertFloatBA :: ByteArray# -> Int# -> Int# -> Word64 -> Int -> Bool -> Float
{-# INLINE convertFloatBA #-}
convertFloatBA ba# off# n# !mant !exp10 !truncated
    | mant == 0      = 0.0
    | isClingerFloat = clingerFloat mant exp10
    | not truncated  = castWord32ToFloat (eiselLemireFloatBits mant exp10)
    | otherwise      = bracketFloatBA ba# off# n# mant exp10
  where
    !isClingerFloat = not truncated && mant <= floatMaxExactMantissa && exp10 >= -10 && exp10 <= 10

bracketFloatBA :: ByteArray# -> Int# -> Int# -> Word64 -> Int -> Float
{-# INLINE bracketFloatBA #-}
bracketFloatBA ba# off# n# !mant !exp10
    | loBits == hiBits = castWord32ToFloat loBits
    | otherwise        = let !(exactM, exactQ) = scanExactIntegerBA floatMaxExactDigits ba# off# n#
                         in castWord32ToFloat (exactFloatBits exactM exactQ)
  where
    !loBits = eiselLemireFloatBits mant exp10
    !hiBits = eiselLemireFloatBits (mant + 1) exp10

convertFloatLazy :: TL.Text -> Word64 -> Int -> Bool -> Float
{-# INLINE convertFloatLazy #-}
convertFloatLazy tl !mant !exp10 !truncated
    | mant == 0      = 0.0
    | isClingerFloat = clingerFloat mant exp10
    | not truncated  = castWord32ToFloat (eiselLemireFloatBits mant exp10)
    | otherwise      =
        let !loBits = eiselLemireFloatBits mant exp10
            !hiBits = eiselLemireFloatBits (mant + 1) exp10
        in if loBits == hiBits
           then castWord32ToFloat loBits
           else let !(exactM, exactQ) = scanExactIntegerLazy floatMaxExactDigits tl
                in castWord32ToFloat (exactFloatBits exactM exactQ)
  where
    !isClingerFloat = not truncated && mant <= floatMaxExactMantissa && exp10 >= -10 && exp10 <= 10

----------------------------------------------------------------
-- Stage 2: Clinger (1990) hardware FP fast path

clingerDouble :: Word64 -> Int -> Double
{-# INLINE clingerDouble #-}
clingerDouble !mant !exp10
    | exp10 == 0 = fromIntegral mant
    | exp10 > 0  = fromIntegral mant * pow10Double exp10
    | otherwise  = fromIntegral mant / pow10Double (negate exp10)

clingerFloat :: Word64 -> Int -> Float
{-# INLINE clingerFloat #-}
clingerFloat !mant !exp10
    | exp10 == 0 = fromIntegral mant
    | exp10 > 0  = fromIntegral mant * pow10Float exp10
    | otherwise  = fromIntegral mant / pow10Float (negate exp10)

pow10Double :: Int -> Double
{-# INLINE pow10Double #-}
pow10Double e = case e of
    0  -> 1e0;  1  -> 1e1;  2  -> 1e2;  3  -> 1e3;  4  -> 1e4
    5  -> 1e5;  6  -> 1e6;  7  -> 1e7;  8  -> 1e8;  9  -> 1e9
    10 -> 1e10; 11 -> 1e11; 12 -> 1e12; 13 -> 1e13; 14 -> 1e14
    15 -> 1e15; 16 -> 1e16; 17 -> 1e17; 18 -> 1e18; 19 -> 1e19
    20 -> 1e20; 21 -> 1e21; _  -> 1e22

pow10Float :: Int -> Float
{-# INLINE pow10Float #-}
pow10Float e = case e of
    0 -> 1e0; 1 -> 1e1; 2 -> 1e2; 3 -> 1e3; 4 -> 1e4
    5 -> 1e5; 6 -> 1e6; 7 -> 1e7; 8 -> 1e8; 9 -> 1e9
    _ -> 1e10

----------------------------------------------------------------
-- Stage 3: Eisel-Lemire (2020) + Mushtak-Lemire (2022)

lookupPow5Host :: Int -> (# Word64, Word64 #)
{-# INLINE lookupPow5Host #-}
lookupPow5Host !q =
    let !(# hi0, lo0 #) = lookupPow5LE q
#ifdef WORDS_BIGENDIAN
    in (# byteSwap64 hi0, byteSwap64 lo0 #)
#else
    in (# hi0, lo0 #)
#endif

-- | Compute 128-bit @wNorm * pow5(q)@ with lazy 192-bit refinement.
computeProduct :: Word64 -> Int -> Word64 -> Int -> (# Word64, Word64 #)
{-# INLINE computeProduct #-}
computeProduct !wNorm !q !carryMask !tieMinQ =
    let !(# hi, lo #)         = lookupPow5Host q
        !(# upper0, lower0 #) = mul64x64 wNorm hi
    in if (upper0 .&. carryMask) == carryMask || (lower0 <= 1 && q >= tieMinQ && q < 0)
       then let !(# upper2, _ #) = mul64x64 wNorm lo
                !lowerSum = lower0 + upper2
                !upper1   = if lowerSum < lower0 then upper0 + 1 else upper0
            in (# upper1, lowerSum #)
       else (# upper0, lower0 #)

-- | Apply round-to-nearest-even to a shifted significand with round bit in bit 0.
roundEvenMantissa :: Word64 -> Word64 -> Int -> Int -> Int -> Int -> Word64
{-# INLINE roundEvenMantissa #-}
roundEvenMantissa !upper !lower !shiftAmt !q !tieMinQ !tieMaxQ =
    let !mant0   = upper `unsafeShiftR` shiftAmt
        !remMask = (1 `unsafeShiftL` shiftAmt) - 1
        !exactEvenTie = (mant0 .&. 3) == 1 && (upper .&. remMask) == 0
                        && lower <= 1 && q >= tieMinQ && q <= tieMaxQ
    in if exactEvenTie
       then mant0 `unsafeShiftR` 1
       else (mant0 + (mant0 .&. 1)) `unsafeShiftR` 1

-- | Convert @w * 10^q@ (@w > 0@) to IEEE 754 binary64 bits.
eiselLemireDoubleBits :: Word64 -> Int -> Word64
{-# INLINE eiselLemireDoubleBits #-}
eiselLemireDoubleBits !w !q
    | q < pow5MinExp = 0
    | q > pow5MaxExp = doubleInfBits
    | otherwise =
        let !lz       = countLeadingZeros w
            !wNorm    = w `unsafeShiftL` lz
            !(# upper, lower #) = computeProduct wNorm q 0x1FF (-4)
            !upperBit = fromIntegral (upper `unsafeShiftR` 63) :: Int
            !p2       = ((log2TenScaled * q) `unsafeShiftR` 16) + 63 - lz + upperBit + 1023
        in roundDouble upper lower p2 upperBit q

roundDouble :: Word64 -> Word64 -> Int -> Int -> Int -> Word64
{-# INLINE roundDouble #-}
roundDouble !upper !lower !p2 !upperBit !q
    | p2 < -53  = 0
    | p2 <= 0   = roundSubnormalDouble upper (upperBit + 9 + (1 - p2))
    | otherwise = roundNormalDouble upper lower p2 (upperBit + 9) q

roundSubnormalDouble :: Word64 -> Int -> Word64
{-# INLINE roundSubnormalDouble #-}
roundSubnormalDouble !upper !subShift
    | subShift >= 64            = 0
    | sub1 >= doubleImplicitBit = doubleImplicitBit
    | otherwise                 = sub1
  where
    sub0 = upper `unsafeShiftR` subShift
    sub1 = (sub0 + (sub0 .&. 1)) `unsafeShiftR` 1

roundNormalDouble :: Word64 -> Word64 -> Int -> Int -> Int -> Word64
{-# INLINE roundNormalDouble #-}
roundNormalDouble !upper !lower !p2 !shiftAmt !q
    | p2' >= 2047 = doubleInfBits
    | otherwise   = (fromIntegral p2' `unsafeShiftL` 52) .|. (mant' .&. doubleMantissaMask)
  where
    !mant1 = roundEvenMantissa upper lower shiftAmt q (-4) 23
    !(# p2', mant' #)
        | mant1 >= doubleCarryBit = (# p2 + 1, mant1 `unsafeShiftR` 1 #)
        | otherwise               = (# p2, mant1 #)

-- | Convert @w * 10^q@ (@w > 0@) to IEEE 754 binary32 bits.
eiselLemireFloatBits :: Word64 -> Int -> Word32
{-# INLINE eiselLemireFloatBits #-}
eiselLemireFloatBits !w !q
    | q < -65   = 0
    | q > 39    = floatInfBits
    | otherwise =
        let !lz       = countLeadingZeros w
            !wNorm    = w `unsafeShiftL` lz
            !(# upper, lower #) = computeProduct wNorm q 0x3FFFFFFFFF (-17)
            !upperBit = fromIntegral (upper `unsafeShiftR` 63) :: Int
            !p2       = ((log2TenScaled * q) `unsafeShiftR` 16) + 63 - lz + upperBit + 127
        in roundFloat upper lower p2 upperBit q

roundFloat :: Word64 -> Word64 -> Int -> Int -> Int -> Word32
{-# INLINE roundFloat #-}
roundFloat !upper !lower !p2 !upperBit !q
    | p2 < -24  = 0
    | p2 <= 0   = roundSubnormalFloat upper (upperBit + 38 + (1 - p2))
    | otherwise = roundNormalFloat upper lower p2 (upperBit + 38) q

roundSubnormalFloat :: Word64 -> Int -> Word32
{-# INLINE roundSubnormalFloat #-}
roundSubnormalFloat !upper !subShift
    | subShift >= 64           = 0
    | sub1 >= floatImplicitBit = fromIntegral floatImplicitBit
    | otherwise                = fromIntegral sub1
  where
    sub0 = upper `unsafeShiftR` subShift
    sub1 = (sub0 + (sub0 .&. 1)) `unsafeShiftR` 1

roundNormalFloat :: Word64 -> Word64 -> Int -> Int -> Int -> Word32
{-# INLINE roundNormalFloat #-}
roundNormalFloat !upper !lower !p2 !shiftAmt !q
    | p2' >= 255 = floatInfBits
    | otherwise  = (fromIntegral p2' `unsafeShiftL` 23) .|. (fromIntegral mant' .&. floatMantissaMask)
  where
    !mant1 = roundEvenMantissa upper lower shiftAmt q (-17) 10
    !(# p2', mant' #)
        | mant1 >= floatCarryBit = (# p2 + 1, mant1 `unsafeShiftR` 1 #)
        | otherwise              = (# p2, mant1 #)

----------------------------------------------------------------
-- Low-level 64x64 -> 128-bit multiplication

-- | Full 64x64 -> 128-bit unsigned multiplication returning @(# hi, lo #)@.
mul64x64 :: Word64 -> Word64 -> (# Word64, Word64 #)
{-# INLINE mul64x64 #-}
#if WORD_SIZE_IN_BITS == 64
#if MIN_VERSION_base(4,16,0)
mul64x64 (W64# a#) (W64# b#) =
    case timesWord2# (word64ToWord# a#) (word64ToWord# b#) of
        (# hi#, lo# #) -> (# W64# (wordToWord64# hi#), W64# (wordToWord64# lo#) #)
#else
mul64x64 (W64# a#) (W64# b#) =
    case timesWord2# a# b# of
        (# hi#, lo# #) -> (# W64# hi#, W64# lo# #)
#endif
#else
mul64x64 a b =
    let !aLo = a .&. 0xFFFFFFFF; !aHi = a `unsafeShiftR` 32
        !bLo = b .&. 0xFFFFFFFF; !bHi = b `unsafeShiftR` 32
        !p0 = aLo * bLo; !p1 = aLo * bHi; !p2 = aHi * bLo; !p3 = aHi * bHi
        !mid = (p0 `unsafeShiftR` 32) + (p1 .&. 0xFFFFFFFF) + (p2 .&. 0xFFFFFFFF)
        !lo  = (p0 .&. 0xFFFFFFFF) .|. (mid `unsafeShiftL` 32)
        !hi  = p3 + (p1 `unsafeShiftR` 32) + (p2 `unsafeShiftR` 32) + (mid `unsafeShiftR` 32)
    in (# hi, lo #)
#endif

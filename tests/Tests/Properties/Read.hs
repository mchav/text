-- | Tests for readers

{-# LANGUAGE OverloadedStrings, ScopedTypeVariables #-}
{-# OPTIONS_GHC -fno-warn-missing-signatures #-}
module Tests.Properties.Read
    ( testRead
    ) where

import Data.Bits (finiteBitSize)
import Data.Char (isDigit, isHexDigit)
import Data.Ratio ((%))
import Data.Word (Word32, Word64)
import GHC.Float (castDoubleToWord64, castWord64ToDouble, castFloatToWord32, castWord32ToFloat)
import Numeric (showFFloat, showHex)
import Test.Tasty (TestTree, testGroup, localOption, mkTimeout)
import Test.Tasty.QuickCheck (QuickCheckTests(..), testProperty)
import Test.QuickCheck
import Tests.QuickCheckUtils (BigInt(Big))
import qualified Data.Text as T
import qualified Data.Text.Lazy as TL
import qualified Data.Text.Lazy.Read as TL
import qualified Data.Text.Read as T

-- Reading.

t_decimal n s =
    T.signed T.decimal (T.pack (show n) `T.append` t) === Right (n,t)
    where t = T.dropWhile isDigit s
tl_decimal n s =
    TL.signed TL.decimal (TL.pack (show n) `TL.append` t) === Right (n,t)
    where t = TL.dropWhile isDigit s

t_decimal_int (n :: Int) = t_decimal n
t_decimal_integer (Big n) = t_decimal n

tl_decimal_int (n :: Int) = tl_decimal n
tl_decimal_integer (Big n) = tl_decimal n

t_hexadecimal n s ox =
    T.hexadecimal (T.concat [p, T.pack (showHex n ""), t]) === Right (n,t)
    where t = T.dropWhile isHexDigit s
          p = if ox then "0x" else ""
tl_hexadecimal n s ox =
    TL.hexadecimal (TL.concat [p, TL.pack (showHex n ""), t]) === Right (n,t)
    where t = TL.dropWhile isHexDigit s
          p = if ox then "0x" else ""

t_hexadecimal_int (Positive (n :: Int)) = t_hexadecimal n
t_hexadecimal_integer (Positive (Big n)) = t_hexadecimal n

tl_hexadecimal_int (Positive (n :: Int)) = tl_hexadecimal n
tl_hexadecimal_integer (Positive (Big n)) = tl_hexadecimal n

isFloaty c = c `elem` ("+-.0123456789eE" :: String)

t_read_rational :: Double -> T.Text -> Property
t_read_rational n s =
  case T.rational (T.pack (show n) `T.append` t) of
    Left err       -> counterexample err $ property False
    Right (n', t') -> t === t' .&&. n' === n''
  where
    t = T.dropWhile isFloaty s
    n'' = read (show n) :: Double

t_read_double :: Double -> T.Text -> Property
t_read_double n s =
  case T.double (T.pack (show n) `T.append` t) of
    Left err       -> counterexample err $ property False
    Right (n', t') -> t === t' .&&. castDoubleToWord64 n' === castDoubleToWord64 n''
  where
    t = T.dropWhile isFloaty s
    n'' = read (show n) :: Double

tl_read_rational :: Double -> TL.Text -> Property
tl_read_rational n s =
  case TL.rational (TL.pack (show n) `TL.append` t) of
    Left err       -> counterexample err $ property False
    Right (n', t') -> t === t' .&&. n' === n''
  where
    t = TL.dropWhile isFloaty s
    n'' = read (show n) :: Double

tl_read_double :: Double -> TL.Text -> Property
tl_read_double n s =
  case TL.double (TL.pack (show n) `TL.append` t) of
    Left err       -> counterexample err $ property False
    Right (n', t') -> t === t' .&&. castDoubleToWord64 n' === castDoubleToWord64 n''
  where
    t = TL.dropWhile isFloaty s
    n'' = read (show n) :: Double

-- | Split a 'String' into 1-character chunks to stress lazy chunk boundaries.
toSingleCharChunks :: String -> TL.Text
toSingleCharChunks = TL.fromChunks . map T.singleton

prop_roundTrip_finiteDoubleBits :: Word64 -> Property
prop_roundTrip_finiteDoubleBits w =
  let x = castWord64ToDouble w
      s = show x
      expected = castDoubleToWord64 x
  in not (isNaN x || isInfinite x) ==>
       conjoin
         [ case T.double (T.pack s) of
             Right (d, r) -> T.null r .&&. castDoubleToWord64 d === expected
             Left err     -> counterexample ("T.double: " ++ err) False
         , case TL.double (TL.pack s) of
             Right (d, r) -> TL.null r .&&. castDoubleToWord64 d === expected
             Left err     -> counterexample ("TL.double: " ++ err) False
         , case TL.double (toSingleCharChunks s) of
             Right (d, r) -> TL.null r .&&. castDoubleToWord64 d === expected
             Left err     -> counterexample ("TL.double chunked: " ++ err) False
         , case T.rational (T.pack s) of
             Right (d, r) -> T.null r .&&. castDoubleToWord64 d === expected
             Left err     -> counterexample ("T.rational: " ++ err) False
         , case TL.rational (toSingleCharChunks s) of
             Right (d, r) -> TL.null r .&&. castDoubleToWord64 d === expected
             Left err     -> counterexample ("TL.rational chunked: " ++ err) False
         ]

prop_roundTrip_finiteFloatBits :: Word32 -> Property
prop_roundTrip_finiteFloatBits w =
  let x = castWord32ToFloat w
      s = show x
      expected = castFloatToWord32 x
  in not (isNaN x || isInfinite x) ==>
       conjoin
         [ case T.rational (T.pack s) of
             Right (f, r) -> T.null r .&&. castFloatToWord32 f === expected
             Left err     -> counterexample ("T.rational Float: " ++ err) False
         , case TL.rational (toSingleCharChunks s) of
             Right (f, r) -> TL.null r .&&. castFloatToWord32 f === expected
             Left err     -> counterexample ("TL.rational Float chunked: " ++ err) False
         ]

checkDouble :: String -> Double -> Property
checkDouble s expected =
  let expectedBits = castDoubleToWord64 expected
  in conjoin
       [ case T.double (T.pack s) of
           Right (d, r) -> T.null r .&&. castDoubleToWord64 d === expectedBits
           Left err     -> counterexample ("T.double " ++ s ++ ": " ++ err) False
       , case TL.double (TL.pack s) of
           Right (d, r) -> TL.null r .&&. castDoubleToWord64 d === expectedBits
           Left err     -> counterexample ("TL.double " ++ s ++ ": " ++ err) False
       , case TL.double (toSingleCharChunks s) of
           Right (d, r) -> TL.null r .&&. castDoubleToWord64 d === expectedBits
           Left err     -> counterexample ("TL.double chunked " ++ s ++ ": " ++ err) False
       ]

roundTripDecimalDouble :: Double -> Property
roundTripDecimalDouble x = checkDouble (showFFloat Nothing x "") x

-- | Numbers without a fractional part, such as @123e-310@, which 'show' never produces.
t_read_rational_exponent :: Integer -> Int -> Property
t_read_rational_exponent m e =
  T.rational (T.pack s) === Right (read s :: Double, mempty)
  where s = show m ++ "e" ++ show (e `mod` 800 - 400)

tl_read_rational_exponent :: Integer -> Int -> Property
tl_read_rational_exponent m e =
  TL.rational (TL.pack s) === Right (read s :: Double, mempty)
  where s = show m ++ "e" ++ show (e `mod` 800 - 400)

-- | The number of exponent digits that always fit in an 'Int'.
exponentDigits :: Int
exponentDigits = (finiteBitSize (0 :: Int) - 1) * 3 `div` 10

-- | Numbers with the largest and smallest exponents that are in range.
atExponentBounds :: [String]
atExponentBounds = ["1e" ++ nines, "1e-" ++ nines]
  where nines = replicate exponentDigits '9'

-- | Numbers with exponents just out of range, and far out of range.
outOfExponentRange :: [String]
outOfExponentRange =
  [ "1e1" ++ zeros, "1e-1" ++ zeros
  , "1e" ++ show (maxBound :: Int), "1e" ++ show (minBound :: Int)
  , "1e18446744073709551616" ]
  where zeros = replicate exponentDigits '0'

testRead :: TestTree
testRead =
  testGroup "read" [
    testProperty "t_decimal_int" t_decimal_int,
    testProperty "tl_decimal_int" tl_decimal_int,
    testProperty "t_hexadecimal_int" t_hexadecimal_int,
    testProperty "tl_hexadecimal_int" tl_hexadecimal_int,

    testProperty "t_decimal_integer" t_decimal_integer,
    testProperty "tl_decimal_integer" tl_decimal_integer,
    testProperty "t_hexadecimal_integer" t_hexadecimal_integer,
    testProperty "tl_hexadecimal_integer" tl_hexadecimal_integer,

    testProperty "t_double" t_read_double,
    testProperty "tl_double" tl_read_double,

    testProperty "t_rational" t_read_rational,
    testProperty "t_rational 1.3e-2" (t_read_rational 1.3e-2),
    testProperty "tl_rational" tl_read_rational,
    testProperty "tl_rational 9e-3" (tl_read_rational 9e-3),
    testProperty "t_rational_exponent" t_read_rational_exponent,
    testProperty "tl_rational_exponent" tl_read_rational_exponent,

    testGroup "IEEE 754 exact rounding & boundary cases" [
      localOption (QuickCheckTests 1000) $
        testProperty "arbitrary finite Double bit patterns round-trip"
          prop_roundTrip_finiteDoubleBits,
      localOption (QuickCheckTests 1000) $
        testProperty "arbitrary finite Float bit patterns round-trip"
          prop_roundTrip_finiteFloatBits,
      testProperty "round-trip Double fixed-point decimal" $ once $ conjoin $
        map roundTripDecimalDouble
          [ 0.0, -0.0
          , 0.22205470678050226
          , 0.22205470678050224
          , 123.456
          , 9007199254740992.0
          ],
      testProperty "Double special values & extremes" $ once $ conjoin
        [ checkDouble "0.0" 0.0
        , checkDouble "-0.0" (-0.0)
        , checkDouble "+0.0" 0.0
        , checkDouble "5e-324" 5e-324
        , checkDouble "2.2250738585072014e-308" 2.2250738585072014e-308
        , checkDouble "1.7976931348623157e308" 1.7976931348623157e308
        , checkDouble "2.4703282292062327e-324" 0.0
        , checkDouble "-2.4703282292062327e-324" (-0.0)
        , checkDouble "1.7976931348623159e308" (1 / 0)
        , checkDouble "-1.7976931348623159e308" (-1 / 0)
        , checkDouble "0e999999999999" 0.0
        , checkDouble "-0e999999999999" (-0.0)
        ],
      testProperty "Double halfway tie-to-even (2^53 + 1 -> 2^53)" $ once $
        checkDouble "9007199254740993" 9007199254740992.0,
      testProperty "Double halfway tie-to-even (2^53 + 3 -> 2^53 + 4)" $ once $
        checkDouble "9007199254740995" 9007199254740996.0,
      testProperty "Double >19-digit exact halfway tie (1 + 2^-53 -> 1.0)" $ once $
        checkDouble "1.00000000000000011102230246251565404236316680908203125" 1.0,
      testProperty "Double >19-digit just above halfway" $ once $
        checkDouble "1.000000000000000111022302462515654042363166809082031251" (1.0 + 2.220446049250313e-16),
      testProperty "Double subnormal exact halfway tie (2^-1075 -> 0.0)" $ once $
        let halfSubnormal = "2.4703282292062327208828439643411068618252990130716238221279284125033775363510437593264991818081799618989828234772285886546332835517796989819938739800539093906315035659515570226392290858392449105184435931802849936536152500319370457678249219365623669863658480757001585769269903706311928279558551332927834338409351978015531246597263579574622766465272827220056374006485499977096599470454020828166226237857393450736339007967761930577506740176324673600968951340535537458516661134223766678604162159680461914467291840300530057530849048765391711386591646239524912623653881879636239373280423891018672348497668235089863388587925628302755995657524455507255189313690836254779186948667994968324049705821028513185451396213837722826145437693412532098591327667236328125"
        in checkDouble (halfSubnormal ++ "e-324") 0.0
           .&&. checkDouble (halfSubnormal ++ "1e-324") 5e-324,
      testProperty "Lexing remainders & errors" $ once $ conjoin
        [ T.double "123.abc" === Right (123.0, ".abc")
        , T.double "123e+x" === Right (123.0, "e+x")
        , T.double "123.e4" === Right (123.0, ".e4")
        , T.double ".5" === Left "input does not start with a digit"
        , T.double "+" === Left "input does not start with a digit"
        , T.double "-" === Left "input does not start with a digit"
        , T.double "" === Left "input does not start with a digit"
        , TL.double (TL.fromChunks ["+", "3.14"]) === Right (3.14, "")
        , TL.double (TL.fromChunks ["123.", "45"]) === Right (123.45, "")
        , TL.double (TL.fromChunks ["123.", "abc"]) === Right (123.0, ".abc")
        , TL.double (TL.fromChunks ["123e", "+", "4"]) === Right (123e4, "")
        , TL.double (TL.fromChunks ["123e+", "x"]) === Right (123.0, "e+x")
        , TL.double (TL.fromChunks ["123 ", "45"]) === Right (123.0, " 45")
        , TL.double (TL.fromChunks ["+"]) === Left "input does not start with a digit"
        , TL.double "" === Left "input does not start with a digit"
        ],
      testProperty "Rational exact parsing" $ once $
        (T.rational "0.22205470678050226" :: Either String (Rational, T.Text))
          === Right (22205470678050226 % 100000000000000000, "")
    ],

    localOption (mkTimeout 100000) $ testGroup "DDoS attacks" [
      testProperty "t_double large positive exponent" $
        T.double (T.pack "1.1e100000000") === Right (1 / 0, mempty),
      testProperty "t_double large negative exponent" $
        T.double (T.pack "1.1e-100000000") === Right (0.0, mempty),
      testProperty "tl_double large positive exponent" $
        TL.double (TL.pack "1.1e100000000") === Right (1 / 0, mempty),
      testProperty "tl_double large negative exponent" $
        TL.double (TL.pack "1.1e-100000000") === Right (0.0, mempty),

      testProperty "t_rational large positive exponent" $
        T.rational (T.pack "1.1e100000000") === Right (1 / 0 :: Double, mempty),
      testProperty "t_rational large negative exponent" $
        T.rational (T.pack "1.1e-100000000") === Right (0.0 :: Double, mempty),
      testProperty "tl_rational large positive exponent" $
        TL.rational (TL.pack "1.1e100000000") === Right (1 / 0 :: Double, mempty),
      testProperty "tl_rational large negative exponent" $
        TL.rational (TL.pack "1.1e-100000000") === Right (0.0 :: Double, mempty),

      testProperty "t_double exponent at the bounds" $
        map (T.double . T.pack) atExponentBounds === [Right (1 / 0, mempty), Right (0.0, mempty)],
      testProperty "tl_double exponent at the bounds" $
        map (TL.double . TL.pack) atExponentBounds === [Right (1 / 0, mempty), Right (0.0, mempty)],
      testProperty "t_rational exponent at the bounds" $
        map (T.rational . T.pack) atExponentBounds === [Right (1 / 0 :: Double, mempty), Right (0.0, mempty)],
      testProperty "tl_rational exponent at the bounds" $
        map (TL.rational . TL.pack) atExponentBounds === [Right (1 / 0 :: Double, mempty), Right (0.0, mempty)],

      testProperty "t_double exponent out of range" $
        conjoin [T.double (T.pack t) === Left "exponent out of range" | t <- outOfExponentRange],
      testProperty "tl_double exponent out of range" $
        conjoin [TL.double (TL.pack t) === Left "exponent out of range" | t <- outOfExponentRange],
      testProperty "t_rational exponent out of range" $
        conjoin [T.rational (T.pack t) === (Left "exponent out of range" :: Either String (Double, T.Text)) | t <- outOfExponentRange],
      testProperty "tl_rational exponent out of range" $
        conjoin [TL.rational (TL.pack t) === (Left "exponent out of range" :: Either String (Double, TL.Text)) | t <- outOfExponentRange],

      testProperty "t_double long exponent" $ once $
        T.double (T.append "1e" (T.replicate 10000 "9")) === Left "exponent out of range",
      testProperty "tl_double long exponent" $ once $
        TL.double (TL.append "1e-" (TL.replicate 10000 "9")) === Left "exponent out of range",
      testProperty "t_double exponent with many leading zeros" $ once $
        T.double (T.concat ["1e-", T.replicate 10000 "0", "3"]) === Right (1.0e-3, mempty),
      testProperty "tl_double exponent with many leading zeros" $ once $
        TL.double (TL.concat ["1e", TL.replicate 10000 "0", "3"]) === Right (1000.0, mempty)
      ]

    ]

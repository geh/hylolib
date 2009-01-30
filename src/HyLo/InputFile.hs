module HyLo.InputFile ( InputFile, parse, write, unit_tests )

where

import Test.QuickCheck ( Property, (==>) )
import HyLo.Test       ( UnitTest, runTest )

import HyLo.Formula          ( Formula, mapSig, boundVars )
import HyLo.Signature.Simple ( NomSymbol(..), PropSymbol, RelSymbol )

import qualified HyLo.InputFile.Lexer  as L
import qualified HyLo.InputFile.Parser as P

type InputFile = [Formula NomSymbol PropSymbol RelSymbol]

parse :: String -> InputFile
parse = P.parse . L.lexify

write :: InputFile -> String
write input = unlines $ "begin":addSemicolon (map show input) ++ ["end"]
    where addSemicolon (x:xs@(_:_)) = (x ++ ";") : addSemicolon xs
          addSemicolon xs           = xs


-- -------------------
-- QuickCheck stuff
-- -------------------

prop_parseWrite :: InputFile -> Property
prop_parseWrite in_f = (not . null $ in_f') ==>
                         show in_f' == (show . parse . write $ in_f')
    where in_f' = map only_vars_bound in_f
          only_vars_bound f = mapSig mn id id f
            where mn n@(N i) | n `elem` bound_vars = X i
                  mn n = n
                  bound_vars = boundVars f

unit_tests :: UnitTest
unit_tests = [("parse . write == id", runTest prop_parseWrite)]

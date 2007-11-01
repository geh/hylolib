{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances #-}
module HyLo.Model.Herbrand( HerbrandModel, herbrand, inducedModel, expand,
                            unit_tests )

where

import Test.QuickCheck ( Arbitrary(..) )
import HyLo.Test       ( UnitTest, runTest )

import Data.Set ( Set, union )
import qualified Data.Set as Set

import Data.Map ( Map )
import qualified Data.Map as Map

import Data.Foldable ( foldMap, toList )

import HyLo.Formula.NNF ( At, Nom, Prop, Diam, Formula(At,Nom) )

import qualified HyLo.Formula.NNF as NNF

import HyLo.Model ( Model, ModelsRel(..), Valuation, model )

import HyLo.Signature ( HasSignature(..), Signature, merge, nomSymbols )
import HyLo.Signature.Simple ( NomSymbol, PropSymbol, RelSymbol )

data HerbrandModel n p r where
    H :: (Ord n, Ord p, Ord r, Ord v)
      => Set (NNF.Formula n p r v (At Nom Nom))
      -> Set (NNF.Formula n p r v (At Nom Prop))
      -> Set (NNF.Formula n p r v (At Nom (Diam Nom)))
      -> HerbrandModel n p r

herbrand :: (Ord n, Ord p, Ord r, Ord v)
         => Set (NNF.Formula n p r v (At Nom Nom))
         -> Set (NNF.Formula n p r v (At Nom Prop))
         -> Set (NNF.Formula n p r v (At Nom (Diam Nom)))
         -> HerbrandModel n p r
herbrand = H

instance (Ord r, Ord n, Ord p,
          ModelsRel (Model n n p r, Valuation v n, n) f n p r v)
      => ModelsRel (HerbrandModel n p r, Valuation v n, n) f n p r v where
    (m,g,w) |= f = (inducedModel m, g, w) |= f

instance (Ord r, Ord n, Ord p,
          ModelsRel (Model n n p r, Valuation v n)  f n p r v)
      => ModelsRel (HerbrandModel n p r, Valuation v n) f n p r v where
    (m,g) |= f = (inducedModel m, g) |= f

instance (Ord r, Ord n, Ord p) => HasSignature (HerbrandModel n p r) n p r where
    getSignature = getSignature . inducedModel

inducedModel :: (Ord r, Ord n, Ord p) => HerbrandModel n p r -> Model n n p r
inducedModel (H es ps rs) = model w rel vp vn sig
    where sig = setSig es `merge` setSig ps `merge` setSig rs
          vn  = repr (foldr addEquiv emptyMF . map NNF.flatten $ toList es)
          vp  = map (\(i,p)   -> (p,vn i))      . map NNF.flatten . toList $ ps
          rel = map (\(i,r,j) -> (vn i,r,vn j)) . map NNF.flatten . toList $ rs
          w   = Set.map vn (nomSymbols sig)

setSig :: (Ord n, Ord p, Ord r)
       => Set (NNF.Formula n p r v (At Nom f)) -> Signature n p r
setSig = foldMap getSignature

expand :: Signature n p r -> HerbrandModel n p r -> HerbrandModel n p r
expand sig (H es ps rs) = H es' ps rs
    where es' = es `union` Set.fromAscList [At i (Nom i) | i <- is]
          is  = Set.toAscList (nomSymbols sig)


newtype MF a = MF{unMF :: Map a a} deriving Show

emptyMF :: MF a
emptyMF = MF Map.empty

repr :: Ord a => MF a -> a -> a
repr mf a = maybe a (repr mf) (Map.lookup a $ unMF mf)

addEquiv :: Ord a => (a,a) -> MF a -> MF a
addEquiv (a,b) mf@(MF m) = case compare a b of
                             EQ -> mf
                             LT -> addOrd b a
                             GT -> addOrd a b
    where addOrd x y = case Map.lookup x m of
                         Nothing -> MF (Map.insert x y m)
                         Just z  -> addEquiv (repr mf y, repr mf z) mf

-- -----------------------
-- QuickCheck stuff
-- -----------------------

instance (Arbitrary n, Arbitrary p, Arbitrary r, Ord n, Ord p, Ord r)
      => Arbitrary (HerbrandModel n p r) where
    arbitrary = do es <- arbitrary
                   ps <- arbitrary
                   rs <- arbitrary
                   return $ herbrand (es :: SetF n p r (At Nom Nom))
                                     (ps :: SetF n p r (At Nom Prop))
                                     (rs :: SetF n p r (At Nom (Diam Nom)))
    coarbitrary (H es ps rs) = coarbitrary (Set.size es) .
                               coarbitrary (Set.size ps) .
                               coarbitrary (Set.size rs)

type SetF n p r f = Set (NNF.Formula n p r () f)

prop_sets_are_true :: SetF NomSymbol PropSymbol RelSymbol (At Nom Nom)
                   -> SetF NomSymbol PropSymbol RelSymbol (At Nom Prop)
                   -> SetF NomSymbol PropSymbol RelSymbol (At Nom (Diam Nom))
                   -> Valuation () NomSymbol
                   -> Bool
prop_sets_are_true es ps rs g = and $ [(m,g) |= f | f <- Set.toList es] ++
                                      [(m,g) |= f | f <- Set.toList ps] ++
                                      [(m,g) |= f | f <- Set.toList rs]
    where m = herbrand es ps rs

unit_tests :: UnitTest
unit_tests = [("forms in sets are true", runTest prop_sets_are_true)]
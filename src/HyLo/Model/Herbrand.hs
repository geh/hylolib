{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances #-}
module HyLo.Model.Herbrand( HerbrandModel, herbrand, inducedModel,
                            expand, removeWorld,
                            unit_tests )
where

import Test.QuickCheck ( Arbitrary(..), Property, (==>) )
import HyLo.Test       ( UnitTest, runTest )

import Data.Set ( Set )
import qualified Data.Set as Set

import Data.Map ( Map )
import qualified Data.Map as Map

import Data.Foldable ( foldMap, toList )

import Text.Read ( Read(..), ReadPrec, get, lift )
import Text.ParserCombinators.ReadP ( skipSpaces )

import HyLo.Formula.NNF ( At, Nom, Prop, Diam, Formula )

import qualified HyLo.Formula.NNF as NNF

import HyLo.Model ( Model, ModelsRel(..), Valuation, model, equiv )
import qualified HyLo.Model as M

import HyLo.Signature ( HasSignature(..), Signature, merge,
                        nomSymbols, propSymbols, relSymbols,
                        buildSignature )
import HyLo.Signature.Simple ( NomSymbol, PropSymbol, RelSymbol )

data HerbrandModel n p r where
    H :: (Ord n, Ord p, Ord r, Ord v, Show v)
      => Set (NNF.Formula n p r v (At Nom Nom))
      -> Set (NNF.Formula n p r v (At Nom Prop))
      -> Set (NNF.Formula n p r v (At Nom (Diam Nom)))
      -> Maybe (Signature n p r)
      -> HerbrandModel n p r

herbrand :: (Ord n, Ord p, Ord r, Ord v, Show v)
         => Set (NNF.Formula n p r v (At Nom Nom))
         -> Set (NNF.Formula n p r v (At Nom Prop))
         -> Set (NNF.Formula n p r v (At Nom (Diam Nom)))
         -> HerbrandModel n p r
herbrand es ps rs = H es ps rs Nothing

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
inducedModel (H es ps rs expS) = model w rel vp vn s
    where s   = maybe id merge expS $ setSig es `merge`
                                      setSig ps `merge`
                                      setSig rs
          vn  = repr (foldr addEquiv emptyMF . map NNF.flatten $ toList es)
          vp  = map (\(i,p)   -> (p,vn i))      . map NNF.flatten . toList $ ps
          rel = map (\(i,r,j) -> (vn i,r,vn j)) . map NNF.flatten . toList $ rs
          w   = Set.map vn (nomSymbols s)

setSig :: (Ord n, Ord p, Ord r)
       => Set (NNF.Formula n p r v (At Nom f)) -> Signature n p r
setSig = foldMap getSignature

expand :: (Ord n, Ord p, Ord r)
       => Signature n p r
       -> HerbrandModel n p r
       -> HerbrandModel n p r
expand s (H es ps rs Nothing)   = H es ps rs (Just s)
expand s (H es ps rs (Just s')) = H es ps rs (Just $ s `merge` s')

removeWorld :: (Ord n, Ord p, Ord r)
            => n
            -> HerbrandModel n p r
            -> HerbrandModel n p r
removeWorld n (H ns ps rs s) = H ns' ps' rs' (Just s'')
  where (ns', nout) = Set.partition (not . hasNom n) ns
        (ps', pout) = Set.partition (not . hasNom n) ps
        (rs', rout) = Set.partition (not . hasNom n) rs
        s' = maybe id merge s $ setSig nout `merge`
                                setSig pout `merge`
                                setSig rout
        s'' = buildSignature (Set.delete n $ nomSymbols s')
                             (propSymbols s')
                             (relSymbols  s')

hasNom :: (Ord n, Ord p, Ord r) => n -> NNF.Formula n p r v f -> Bool
hasNom n =  (n `Set.member`) . nomSymbols . getSignature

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
                   s  <- arbitrary
                   return $ H (es :: SetF n p r (At Nom Nom)) ps rs s
    coarbitrary (H es ps rs s) = coarbitrary (Set.size es) .
                                 coarbitrary (Set.size ps) .
                                 coarbitrary (Set.size rs) .
                                 coarbitrary s

instance (Show n, Show p, Show r) => Show (HerbrandModel n p r) where
    show (H ns pr rs s) = unwords ["H", show ns, show pr, show rs, show s]

instance (Read n, Read p, Read r, Ord n, Ord p, Ord r)
      => Read (HerbrandModel n p r) where
    readPrec = do 'H' <- get
                  blanks
                  ns <- readPrec :: ReadPrec (SetF n p r (At Nom Nom))
                  blanks
                  ps <- readPrec
                  blanks
                  rs <- readPrec
                  blanks
                  s  <- readPrec
                  return $ H ns ps rs s
        where blanks = lift skipSpaces


type SetF n p r f = Set (NNF.Formula n p r () f)

type TestHerbrandModel = HerbrandModel NomSymbol PropSymbol RelSymbol

prop_sets_are_true :: SetF NomSymbol PropSymbol RelSymbol (At Nom Nom)
                   -> SetF NomSymbol PropSymbol RelSymbol (At Nom Prop)
                   -> SetF NomSymbol PropSymbol RelSymbol (At Nom (Diam Nom))
                   -> Valuation () NomSymbol
                   -> Bool
prop_sets_are_true es ps rs g = and $ [(m,g) |= f | f <- Set.toList es] ++
                                      [(m,g) |= f | f <- Set.toList ps] ++
                                      [(m,g) |= f | f <- Set.toList rs]
    where m = herbrand es ps rs

prop_expandAlmostCommutes :: TestHerbrandModel
                          -> Signature NomSymbol PropSymbol RelSymbol
                          -> Property
prop_expandAlmostCommutes h s = Set.null (nomSymbols s) ==>
                  inducedModel (expand s h) `equiv` M.expand s (inducedModel h)

prop_readShow :: TestHerbrandModel -> Bool
prop_readShow h = inducedModel h `equiv` (inducedModel . read . show $ h)

unit_tests :: UnitTest
unit_tests = [
  ("read/show - HerbrandModel",           runTest prop_readShow),
  ("forms in sets are true",              runTest prop_sets_are_true),
  ("expand/inducedModel almost commutes", runTest prop_expandAlmostCommutes)]
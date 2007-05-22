{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances #-}
module Logics.HyLo.Model(Model(..), Valuation, newVal,
                         HerbrandModel(Herbrand), inducedModel,
                         ModelsRel(..))

where

import Prelude hiding((!!))

import Data.List(foldl')

import Data.Map(Map, (!))
import qualified Data.Map as Map(empty, insert, alter, findWithDefault, keysSet, elems)

import Data.Set(Set)
import qualified Data.Set as Set(singleton, insert, member, fromList, toList, fold)

import Logics.HyLo.Signature()
import qualified Logics.HyLo.Formula as F(Formula)
import Logics.HyLo.Formula(Formula(..))

import Logics.HyLo.Formula.NNF(At, Nom, Prop, Diam, doCasePL)
import qualified Logics.HyLo.Formula.NNF as NNF(AtFormula, Formula, PosLit, unNNF, label, subformula, symbol, rel)

data Model worlds nom prop rel = Model{worlds :: Set worlds,
                                       rels   :: Map rel  (Set (a,a)),
                                       valP   :: Map prop (Set a),
                                       valN   :: Map nom   a}

instance (Ord nom, Ord prop, Ord rel) => HasSignature (Model ws nom prop rel) nom prop rel where
    getSignature m = buildSignature (Map.keysSet $ rels m) (Map.keysSet $ valP m) (Map.keysSet $ valN m)

successors :: Eq a => Model a nom prop rel -> rel -> a -> [a]
successors m r w = [v' | (v, v') <- Set.toList $ (rels m) ! r, v == w]

data Valuation var a = Valuation (Map var a) a

newVal :: a -> Valuation var a
newVal = Valuation Map.empty

(!!) :: Ord var => Valuation var a -> var -> a
(Valuation v def) !! x = Map.findWithDefault def x v

(??) :: Ord var => Valuation var a -> (var, a) -> Valuation var a
(Valuation v def) ?? (x,a) = Valuation (Map.insert x a v) def


class ModelsRel m f where
    (|=) :: m -> f -> Bool

instance (Ord a, Ord var => ModelsRel (Model a nom prop rel, Valuation var a, a) (F.Formula nom prop rel var) where
    (_, _, _) |= Top            = True
    (_, _, _) |= Bot            = False
    (m, _, w) |= (Prop p)       = w `Set.member` (valP m ! p)
    (m, _, w) |= (Nom  n)       = w == (valN m ! n)
    (_, g, w) |= (SVar x)       = w == g !! x
    (m, g, w) |= (Neg f)        = not $ (m, g, w) |= f
    (m, g, w) |= (f1 :&: f2)    = (m, g, w) |= f1  &&  (m, g, w) |= f2
    (m, g, w) |= (f1 :|: f2)    = (m, g, w) |= f1  ||  (m, g, w) |= f2
    (m, g, w) |= (f1 :-->: f2)  = (m, g, w) |= (Neg f1 :|: f2)
    (m, g, w) |= (f1 :<-->: f2) = (m, g, w) |= f1 == (m, g, w) |= f2
    (m, g, w) |= (Diam r f)     = or  [(m, g, w') |= f | w' <- successors m r w]
    (m, g, w) |= (Box  r f)     = and [(m, g, w') |= f | w' <- successors m r w]
    (m, g, _) |= (At  n f)      = (m, g, valN m ! n) |= f
    (m, g, _) |= (Atv x f)      = (m, g, g !! x)     |= f
    (m, g, _) |= (E f)          = or  [(m, g, w') |= f | w' <- Set.toList (worlds m)]
    (m, g, _) |= (A f)          = and [(m, g, w') |= f | w' <- Set.toList (worlds m)]
    (m, g, w) |= (Down x f)     = (m, g ?? (x,w), w) |= f

instance Ord a => ModelsRel (Model a, Valuation a, a) NNF.AtFormula where
    (m, g, w) |= f = (m, g, w) |= NNF.unNNF f

instance Ord a => ModelsRel (Model a, Valuation a, a) NNF.PosLit where
    (m, g, w) |= f = (m, g, w) |= NNF.unNNF f

newtype HerbrandModel = Herbrand{unHerbrand :: Set NNF.PosLit}

instance ModelsRel (Model NomSymbol, Valuation NomSymbol, NomSymbol) f =>
         ModelsRel (HerbrandModel, Valuation NomSymbol, NomSymbol) f where
    (m, g, w) |= f = (inducedModel m, g, w) |= f


inducedModel :: HerbrandModel -> Model NomSymbol
inducedModel hm = Model{worlds = Set.fromList . Map.elems $ valNom,
                        rels   = mkRels    valNom nomRelNoms,
                        valP   = mkValProp valNom nomProps,
                        valN   = valNom}
    where (es, ps, rs) = classify hm
          valNom       = mkValNom nomNoms
          nomNoms      = concat [map (\f -> (NNF.label f, symbolSubf f)) es,
                                 map (\f -> (NNF.label f, NNF.label f)) ps,
                                 map (\f -> (NNF.label f, symbolSubf . NNF.subformula $ f)) rs]
          nomProps     = map (\f -> (NNF.label f, symbolSubf f)) ps
          nomRelNoms   = map (\f -> let d_f = NNF.subformula f in (NNF.label f, NNF.rel d_f, symbolSubf d_f)) rs
          symbolSubf f = NNF.symbol . NNF.subformula $ f


classify :: HerbrandModel -> ([NNF.Formula (At Nom Nom)], [NNF.Formula (At Nom Prop)], [NNF.Formula (At Nom (Diam Nom))])
classify = Set.fold classifyAccum ([], [], []) . unHerbrand
    where classifyAccum pl (es, ps, rs) = doCasePL pl (\f -> (f:es,   ps,   rs))
                                                      (\f -> (  es, f:ps,   rs))
                                                      (\f -> (  es,   ps, f:rs))

mkValNom :: [(NomSymbol, NomSymbol)] -> Map NomSymbol NomSymbol
mkValNom  []        = Map.empty
mkValNom ((i,j):ns) = case compare i j of
                          GT -> registerNom i j $ registerNom j j v
                          EQ -> registerNom i i v
                          LT -> registerNom j i $ registerNom i i v
                      where v                  = mkValNom ns
                            registerNom s t    = Map.alter (tryWith t) s
                            tryWith s Nothing  = Just s
                            tryWith s (Just t) = if (s < t) then (Just s) else (Just t)

mkValProp :: (Map NomSymbol NomSymbol) -> [(NomSymbol, PropSymbol)] -> Map PropSymbol (Set NomSymbol)
mkValProp v = foldl' (\m (i,p) -> Map.alter (addWorld $ v!i) p m) Map.empty
    where addWorld w  Nothing  = Just $ Set.singleton w
          addWorld w (Just ws) = Just $ Set.insert w ws

mkRels :: (Map NomSymbol NomSymbol) -> [(NomSymbol, RelSymbol, NomSymbol)] -> Map RelSymbol (Set (NomSymbol, NomSymbol))
mkRels v = foldl' (\m (i,r,j) -> Map.alter (addRel (v!i, v!j)) r m) Map.empty
    where addRel p  Nothing  = Just $ Set.singleton p
          addRel p (Just ps) = Just $ Set.insert p ps
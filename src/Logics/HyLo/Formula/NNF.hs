{-# OPTIONS_GHC -fglasgow-exts -fno-warn-incomplete-patterns #-}
module Logics.HyLo.Formula.NNF(NNF(..), Atom(..), HasSubformula(..), HasSubformulas(..), HasLabel(..), HasRel(..),
                               AtFormula, nnfAtFormula,
                               AtFormulaCases(..), withDefault,
                               PosLit, asPosLit,
                               CaseAnalysis(..), doCasePL,
                               Formula, Prop, Nom, SVar, Neg, (:&:), (:|:), Diam, Box, At, Down)

where

import Logics.HyLo.Signature(HasSignature(..))
import qualified Logics.HyLo.Formula as F(Formula(..), nnf)

data Top

data Prop
data Nom
data SVar

data Neg f
data (:&:) l r
data (:|:) l r

data Diam f
data Box f
data At a f
data Down f

class NNF a nom prop rel var | a -> nom, a -> prop, a -> rel, a -> var where
    unNNF :: a -> F.Formula nom prop rel var

data Formula nom prop rel var f where
    Top      ::                                Formula nom prop rel var Top
    NegTop   ::                                Formula nom prop rel var (Neg Top)
    Nom      :: nom                         -> Formula nom prop rel var Nom
    Prop     :: prop                        -> Formula nom prop rel var Prop
    SVar     :: var                         -> Formula nom prop rel var SVar
    NegProp  :: prop                        -> Formula nom prop rel var (Neg Prop)
    NegNom   :: nom                         -> Formula nom prop rel var (Neg Nom)
    NegSVar  :: var                         -> Formula nom prop rel var (Neg SVar)
    (:&:)    :: Formula nom prop rel var f1 ->
                Formula nom prop rel var f2 -> Formula nom prop rel var (f1 :&: f2)
    (:|:)    :: Formula nom prop rel var f1 ->
                Formula nom prop rel var f2 -> Formula nom prop rel var (f1 :|: f2)
    Diam     :: rel                         ->
                Formula nom prop rel var f  -> Formula nom prop rel var (Diam f)
    Box      :: rel                         ->
                Formula nom prop rel var f  -> Formula nom prop rel var (Box f)
    At       :: nom                         ->
                Formula nom prop rel var f  -> Formula nom prop rel var (At Nom f)
    Atv      :: var                         ->
                Formula nom prop rel var f  -> Formula nom prop rel var (At SVar f)
    Down     :: var                         ->
                Formula nom prop rel var f  -> Formula nom prop rel var (Down f)

instance NNF (Formula nom prop rel var f) nom prop rel var where
    unNNF  Top        = F.Top
    unNNF  NegTop     = F.Neg F.Top
    unNNF (Prop p)    = F.Prop p
    unNNF (NegProp p) = F.Neg $ F.Prop p
    unNNF (Nom n)     = F.Nom n
    unNNF (NegNom n)  = F.Neg $ F.Nom n
    unNNF (SVar v)    = F.SVar v
    unNNF (NegSVar v) = F.Neg $ F.SVar v
    unNNF (f1 :&: f2) = (unNNF f1) F.:&: (unNNF f2)
    unNNF (f1 :|: f2) = (unNNF f1) F.:|: (unNNF f2)
    unNNF (Diam r f)  = F.Diam r (unNNF f)
    unNNF (Box  r f)  = F.Box  r (unNNF f)
    unNNF (At n f)    = F.At n (unNNF f)
    unNNF (Atv v f)   = F.Atv v (unNNF f)
    unNNF (Down v f)  = F.Down v (unNNF f)

instance (Ord nom, Ord prop, Ord rel) => HasSignature (Formula nom prop rel var f) nom prop rel where
    getSignature = getSignature . unNNF

class CaseAnalysis a b where
    doCase :: a -> b


data AtFormulaCases nom prop rel var r = Cases{
    atTop     :: Formula nom prop rel var (At Nom Top)  -> r,
    atProp    :: Formula nom prop rel var (At Nom Prop) -> r,
    atNom     :: Formula nom prop rel var (At Nom Nom)  -> r,
    --
    atNegTop  :: Formula nom prop rel var (At Nom (Neg Top)) -> r,
    atNegProp :: Formula nom prop rel var (At Nom (Neg Prop)) -> r,
    atNegNom  :: Formula nom prop rel var (At Nom (Neg Nom))  -> r,
    --
    atConj    :: forall f1 f2 . Formula nom prop rel var (At Nom (f1 :&: f2)) -> r,
    atDisj    :: forall f1 f2 . Formula nom prop rel var (At Nom (f1 :|: f2)) -> r,
    --
    atDiamNom :: Formula nom prop rel var (At Nom (Diam Nom))          -> r,
    atDiamF   :: forall f . Formula nom prop rel var (At Nom (Diam f)) -> r,
    atBoxF    :: forall f . Formula nom prop rel var (At Nom (Box f))  -> r,
    --
    atDownF   :: forall f . Formula nom prop rel var (At Nom (Down f))   -> r
}


withDefault :: (forall f . Formula nom prop rel var f -> r) -> AtFormulaCases nom prop rel var r
withDefault f = Cases f f f  f f f  f f  f f f  f


instance CaseAnalysis (Formula nom prop rel var (At Nom f)) (AtFormulaCases nom prop rel var r -> r) where
    doCase f@(At _ Top)              = flip atTop     f
    doCase f@(At _ (Prop _))         = flip atProp    f
    doCase f@(At _ (Nom  _))         = flip atNom     f
    doCase f@(At _ (NegTop))         = flip atNegTop  f
    doCase f@(At _ (NegProp _))      = flip atNegProp f
    doCase f@(At _ (NegNom _))       = flip atNegNom  f
    doCase f@(At _ (_ :&: _))        = flip atConj    f
    doCase f@(At _ (_ :|: _))        = flip atDisj    f
    doCase f@(At _ (Diam _ (Nom _))) = flip atDiamNom f
    doCase f@(At _ (Diam _ _))       = flip atDiamF   f
    doCase f@(At _ (Box _ _))        = flip atBoxF    f
    doCase f@(At _ (Down _ _))       = flip atDownF   f
    doCase (At _ f@(At _ _))         = doCase f
    doCase _                         = error "doCase: Not a valid case!"


data AtFormula nom prop rel var where OpaqueAt :: Formula nom prop rel var (At Nom f) -> AtFormula nom prop rel var

instance NNF (AtFormula nom prop rel var) nom prop rel var where
    unNNF (OpaqueAt f) = unNNF f

instance CaseAnalysis (AtFormula nom prop rel var) (AtFormulaCases nom prop rel var r -> r) where
    doCase (OpaqueAt at_f) = doCase at_f

-- HACK!
-- Due to broken GADT + Typeclasses interaction in GHC < 6.8, we need to use doCaseAF
-- instead of doCase (unless we want to obfuscate every use of doCase with explicit type signatures)
-- Once GHC 6.8 is out, replace doCaseAF with doCase
doCaseAF :: AtFormula nom prop rel var -> AtFormulaCases nom prop rel var r -> r
doCaseAF = doCase


nnfAtFormula :: (F.Formula nom prop rel var) -> nom -> AtFormula nom prop rel var
nnfAtFormula f = opaqueToAt (unsafeFromF . F.nnf $ f)


data OpaqueFormula nom prop rel var where Opaque :: Formula nom prop rel var f -> OpaqueFormula nom prop rel var

opaqueToAt :: OpaqueFormula nom prop rel var -> nom -> AtFormula nom prop rel var
opaqueToAt opaque_f i = maybeAddPrefix i opaque_f

maybeAddPrefix :: nom -> OpaqueFormula nom prop rel var ->  AtFormula nom prop rel var
maybeAddPrefix _ (Opaque f@(At _ _)) = OpaqueAt f
maybeAddPrefix i (Opaque f)          = opaqueToAt (Opaque $ At i f) i

unsafeFromF :: F.Formula nom prop rel var -> OpaqueFormula nom prop rel var
unsafeFromF        F.Top       = Opaque Top
unsafeFromF (F.Neg F.Top)      = Opaque NegTop
unsafeFromF        (F.Prop p)  = Opaque $ Prop p
unsafeFromF (F.Neg (F.Prop p)) = Opaque $ NegProp p
unsafeFromF        (F.Nom n)   = Opaque $ Nom n
unsafeFromF (F.Neg (F.Nom n))  = Opaque $ NegNom n
unsafeFromF        (F.SVar v)  = Opaque $ SVar v
unsafeFromF (F.Neg (F.SVar v)) = Opaque $ NegSVar v
unsafeFromF (f1 F.:&: f2)      = let conj = \(Opaque f1') (Opaque f2') -> Opaque (f1' :&: f2')
                                 in  conj (unsafeFromF f1) (unsafeFromF f2)
unsafeFromF (f1 F.:|: f2)      = let disj = \(Opaque f1') (Opaque f2') -> Opaque (f1' :|: f2')
                                 in  disj (unsafeFromF f1) (unsafeFromF f2)
unsafeFromF (F.Diam r f)       = let diam = \(Opaque f') -> Opaque (Diam r f')
                                 in  diam (unsafeFromF f)
unsafeFromF (F.Box  r f)       = let box  = \(Opaque f') -> Opaque (Box r f')
                                 in  box (unsafeFromF f)
unsafeFromF (F.At n f)         = let at  = \(Opaque f') -> Opaque (At   n f')
                                 in  at (unsafeFromF f)
unsafeFromF (F.Atv v f)        = let atv = \(Opaque f') -> Opaque (Atv  v f')
                                 in  atv (unsafeFromF f)
unsafeFromF (F.Down v f)       = let down = \(Opaque f') -> Opaque (Down v f')
                                 in  down (unsafeFromF f)

data PosLit nom prop rel var where
    EqPL   :: Formula nom prop rel var (At Nom Nom)        -> PosLit nom prop rel var
    PropPL :: Formula nom prop rel var (At Nom Prop)       -> PosLit nom prop rel var
    RelPL  :: Formula nom prop rel var (At Nom (Diam Nom)) -> PosLit nom prop rel var

asPosLit :: AtFormula nom prop rel var -> Maybe (PosLit nom prop rel var)
asPosLit at_f = doCaseAF at_f  (withDefault (const Nothing)){atNom     = Just . EqPL,
                                                             atProp    = Just . PropPL,
                                                             atDiamNom = Just . RelPL}


instance NNF (PosLit nom prop rel var) nom prop rel var where
    unNNF f = doCasePL f unNNF unNNF unNNF


instance (Ord nom, Ord prop, Ord rel) => HasSignature (PosLit nom prop rel var) nom prop rel where
    getSignature f = doCasePL f getSignature getSignature getSignature

instance CaseAnalysis (PosLit nom prop rel var) ((Formula nom prop rel var (At Nom Nom)        -> r) ->
                                                 (Formula nom prop rel var (At Nom Prop)       -> r) ->
                                                 (Formula nom prop rel var (At Nom (Diam Nom)) -> r) -> r) where
    doCase (EqPL   f) c1  _  _ = c1 f
    doCase (PropPL f)  _ c2  _ = c2 f
    doCase (RelPL  f)  _  _ c3 = c3 f

-- HACK!
-- Due to broken GADT + Typeclasses interaction in GHC < 6.8, we need to use doCasePL
-- instead of doCase (unless we want to obfuscate every use of doCase with explicit type signatures)
-- Once GHC 6.8 is out, replace doCasePL with doCase
doCasePL :: (PosLit nom prop rel var)
         -> (Formula nom prop rel var (At Nom Nom) -> r)
         -> (Formula nom prop rel var (At Nom Prop) -> r)
         -> (Formula nom prop rel var (At Nom (Diam Nom)) -> r)
         -> r
doCasePL = doCase


class HasLabel a nom | a -> nom where
    label :: a -> nom

instance HasLabel (Formula nom prop rel var (At Nom f)) nom where
    label (At n _) = n

instance HasLabel (AtFormula nom prop rel var) nom where
    label (OpaqueAt f) = label f

instance HasLabel (PosLit nom prop rel var) nom where
    label f = doCasePL f label label label

class HasSubformula a b | a -> b where
    subformula :: Formula nom prop rel var a -> Formula nom prop rel var b

instance HasSubformula (Neg f) f where
    subformula  NegTop     = Top
    subformula (NegProp p) = Prop p
    subformula (NegNom  n) = Nom n
    subformula (NegSVar x) = SVar x

instance HasSubformula (Diam f) f where
    subformula (Diam _ f) = f

instance HasSubformula (Box f) f where
    subformula (Box _ f) = f

instance HasSubformula (At a f) f where
    subformula (At  _ f) = f
    subformula (Atv _ f) = f

instance HasSubformula (Down f) f where
    subformula (Down _ f) = f

class HasSubformulas a b1 b2 | a -> b1, a -> b2 where
    subformulas :: Formula nom prop rel var a -> (Formula nom prop rel var b1, Formula nom prop rel var b2)

instance HasSubformulas (f1 :&: f2) f1 f2 where
    subformulas (f1 :&: f2) = (f1, f2)

instance HasSubformulas (f1 :|: f2) f1 f2 where
    subformulas (f1 :|: f2) = (f1, f2)


class HasRel f where
    rel :: Formula nom prop rel var f -> rel

instance HasRel (Diam f) where
    rel (Diam r _) = r

instance HasRel (Box f) where
    rel (Box r _) = r


class Atom a b | a -> b where
    symbol :: a -> b

instance Atom (Formula nom prop rel var Top) () where
    symbol Top = ()

instance Atom (Formula nom prop rel var Prop) prop where
    symbol (Prop p) = p

instance Atom (Formula nom prop rel var Nom) nom where
    symbol (Nom n) = n

instance Atom (Formula nom prop rel var SVar) var where
    symbol (SVar x) = x

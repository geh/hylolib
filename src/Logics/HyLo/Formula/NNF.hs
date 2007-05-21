{-# OPTIONS_GHC -fglasgow-exts -fno-warn-incomplete-patterns #-}
module Logics.HyLo.Formula.NNF(NNF(..), Atom(..), HasSubformula(..), HasSubformulas(..), HasLabel(..), HasRel(..),
                               AtFormula, nnfAtFormula,
                               AtFormulaCases(..), withDefault,
                               PosLit, asPosLit,
                               CaseAnalysis(..), doCasePL,
                               Formula, Prop, Nom, SVar, Neg, (:&:), (:|:), Diam, Box, At, Down)

where

import Logics.HyLo.Signature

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

class NNF a where
    unNNF :: a -> F.Formula

data Formula :: * -> * where
    Top      ::                             Formula Top
    NegTop   ::                             Formula (Neg Top)
    Prop     :: PropSymbol               -> Formula Prop
    Nom      :: NomSymbol                -> Formula Nom
    SVar     :: StateVar                 -> Formula SVar
    NegProp  :: PropSymbol               -> Formula (Neg Prop)
    NegNom   :: NomSymbol                -> Formula (Neg Nom)
    NegSVar  :: StateVar                 -> Formula (Neg SVar)
    (:&:)    :: Formula f1 -> Formula f2 -> Formula (f1 :&: f2)
    (:|:)    :: Formula f1 -> Formula f2 -> Formula (f1 :|: f2)
    Diam     :: RelSymbol  -> Formula f  -> Formula (Diam f)
    Box      :: RelSymbol  -> Formula f  -> Formula (Box f)
    At       :: NomSymbol  -> Formula f  -> Formula (At Nom f)
    Atv      :: StateVar   -> Formula f  -> Formula (At SVar f)
    Down     :: StateVar   -> Formula f  -> Formula (Down f)

instance NNF (Formula a) where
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

instance HasSignature (Formula a) where
    getSignature = getSignature . unNNF

class CaseAnalysis a b where
    doCase :: a -> b


data AtFormulaCases r = Cases{
                          atTop     :: Formula (At Nom Top)  -> r,
                          atProp    :: Formula (At Nom Prop) -> r,
                          atNom     :: Formula (At Nom Nom)  -> r,
                          --
                          atNegTop  :: Formula (At Nom (Neg Top)) -> r,
                          atNegProp :: Formula (At Nom (Neg Prop)) -> r,
                          atNegNom  :: Formula (At Nom (Neg Nom))  -> r,
                          --
                          atConj    :: forall f1 f2 . Formula (At Nom (f1 :&: f2)) -> r,
                          atDisj    :: forall f1 f2 . Formula (At Nom (f1 :|: f2)) -> r,
                          --
                          atDiamNom :: Formula (At Nom (Diam Nom))          -> r,
                          atDiamF   :: forall f . Formula (At Nom (Diam f)) -> r,
                          atBoxF    :: forall f . Formula (At Nom (Box f))  -> r,
                          --
                          atDownF   :: forall f . Formula (At Nom (Down f))   -> r
                        }


withDefault :: (forall a . Formula a -> r) -> AtFormulaCases r
withDefault f = Cases f f f  f f f  f f  f f f  f


instance CaseAnalysis (Formula (At Nom a)) (AtFormulaCases r -> r) where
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


data AtFormula where OpaqueAt :: Formula (At Nom f) -> AtFormula

instance NNF AtFormula where
    unNNF (OpaqueAt f) = unNNF f

instance CaseAnalysis AtFormula (AtFormulaCases r -> r) where
    doCase (OpaqueAt at_f) = doCase at_f

nnfAtFormula :: F.Formula -> NomSymbol -> AtFormula
nnfAtFormula f = opaqueToAt (unsafeFromF . F.nnf $ f)



data OpaqueFormula where Opaque :: Formula f -> OpaqueFormula

opaqueToAt :: OpaqueFormula -> NomSymbol -> AtFormula
opaqueToAt opaque_f i = maybeAddPrefix opaque_f
    where maybeAddPrefix (Opaque f@(At _ _)) = OpaqueAt f
          maybeAddPrefix (Opaque f)          = opaqueToAt (Opaque $ At i f) i

unsafeFromF :: F.Formula -> OpaqueFormula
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


data PosLit = EqPL   (Formula (At Nom Nom))
            | PropPL (Formula (At Nom Prop))
            | RelPL  (Formula (At Nom (Diam Nom)))

asPosLit :: AtFormula -> Maybe PosLit
asPosLit at_f = doCase at_f  (withDefault (const Nothing)){atNom     = Just . EqPL,
                                                           atProp    = Just . PropPL,
                                                           atDiamNom = Just . RelPL}

instance NNF PosLit where
    unNNF f = doCasePL f unNNF unNNF unNNF

instance HasSignature PosLit where
    getSignature f = doCase f (getSignature :: Formula (At Nom Nom) -> Signature)
                              (getSignature :: Formula (At Nom Prop) -> Signature)
                              (getSignature :: Formula (At Nom (Diam Nom)) -> Signature)

instance CaseAnalysis PosLit ((Formula (At Nom Nom)        -> r) ->
                              (Formula (At Nom Prop)       -> r) ->
                              (Formula (At Nom (Diam Nom)) -> r) -> r) where
    doCase (EqPL   f) c1  _  _ = c1 f
    doCase (PropPL f)  _ c2  _ = c2 f
    doCase (RelPL  f)  _  _ c3 = c3 f

-- HACK!
-- Due to broken GADT + Typeclasses interaction in GHC < 6.8, we need to use doCasePL
-- instead of doCase (unless we want to obfuscate every use of doCase with explicit type signatures)
-- Once GHC 6.8 is out, replace doCasePL with doCase
doCasePL :: PosLit -> (Formula (At Nom Nom) -> r) -> (Formula (At Nom Prop) -> r) -> (Formula (At Nom (Diam Nom)) -> r) -> r
doCasePL = doCase


class HasLabel a where
    label :: a -> NomSymbol

instance HasLabel (Formula (At Nom f)) where
    label (At n _) = n

instance HasLabel AtFormula where
    label (OpaqueAt f) = label f

instance HasLabel PosLit where
    label f = doCasePL f label label label

class HasSubformula a b | a -> b where
    subformula :: Formula a -> Formula b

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
    subformulas :: Formula a -> (Formula b1, Formula b2)

instance HasSubformulas (f1 :&: f2) f1 f2 where
    subformulas (f1 :&: f2) = (f1, f2)

instance HasSubformulas (f1 :|: f2) f1 f2 where
    subformulas (f1 :|: f2) = (f1, f2)


class HasRel a where
    rel :: Formula a -> RelSymbol

instance HasRel (Diam a) where
    rel (Diam r _) = r

instance HasRel (Box a) where
    rel (Box r _) = r


class Atom a b | a -> b where
    symbol :: Formula a -> b

instance Atom Top () where
    symbol Top = ()

instance Atom Prop PropSymbol where
    symbol (Prop p) = p

instance Atom Nom NomSymbol where
    symbol (Nom n) = n

instance Atom SVar StateVar where
    symbol (SVar x) = x

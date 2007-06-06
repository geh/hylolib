{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances -fno-warn-incomplete-patterns #-}
module Logics.HyLo.Formula.NNF(
    module Logics.HyLo.Formula.NNF.TypeLevel,
    NNF(..), Atom(..), Negation(..),
    HasSubformula(..), HasSubformulas(..), HasLabel(..), ModalOp(..),
    Flatten(..), OnSubf(..),
    AtFormulaCases(..), defaultIs,
    PosLit, -- asPosLit,
    CaseAnalysis(..), doCasePL,
    Formula(..),
    opaque, nnfAtFormula)

where

import Test.QuickCheck(Arbitrary(..))

import Logics.HyLo.Signature(HasSignature(..))
import qualified Logics.HyLo.Formula as F(Formula(..), nnf, freeVars)

import Logics.HyLo.Formula.NNF.TypeLevel

class NNF a nom prop rel var | a -> nom, a -> prop, a -> rel, a -> var where
    unNNF :: a -> F.Formula nom prop rel var

data Formula nom prop rel var f where
    Top      ::                                Formula nom prop rel var Top
    Nom      :: nom                         -> Formula nom prop rel var Nom
    Prop     :: prop                        -> Formula nom prop rel var Prop
    SVar     :: var                         -> Formula nom prop rel var SVar
    NegTop   ::                                Formula nom prop rel var (Neg Top)
    NegNom   :: nom                         -> Formula nom prop rel var (Neg Nom)
    NegProp  :: prop                        -> Formula nom prop rel var (Neg Prop)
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
    Opaque   :: Formula nom prop rel var f  -> Formula nom prop rel var Opaque

instance (Eq nom, Eq prop, Eq rel, Eq var) => Eq (Formula nom prop rel var f) where
    f1 == f2 = unNNF f1 == unNNF f2

instance (Show nom, Show prop, Show rel, Show var) => Show (Formula nom prop rel var f) where
    show = show . unNNF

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
    unNNF (Opaque f)  = unNNF f

instance (Ord nom, Ord prop, Ord rel) => HasSignature (Formula nom prop rel var f) nom prop rel where
    getSignature = getSignature . unNNF

class CaseAnalysis a b | b -> a, a -> b where
    doCase :: a -> b


data AtFormulaCases f r = Cases{
    atTop     ::              f (At Nom Top)        -> r,
    atProp    ::              f (At Nom Prop)       -> r,
    atNom     ::              f (At Nom Nom)        -> r,
    --
    atNegTop  ::              f (At Nom (Neg Top))  -> r,
    atNegProp ::              f (At Nom (Neg Prop)) -> r,
    atNegNom  ::              f (At Nom (Neg Nom))  -> r,
    --
    atConj    :: forall a b . f (At Nom (a :&: b))  -> r,
    atDisj    :: forall a b . f (At Nom (a :|: b))  -> r,
    --
    atDiamNom ::              f (At Nom (Diam Nom)) -> r,
    atDiamF   :: forall a   . f (At Nom (Diam a))   -> r,
    atBoxF    :: forall a   . f (At Nom (Box a))    -> r,
    --
    atDownF   :: forall a   . f (At Nom (Down a))   -> r
}


defaultIs :: (forall a . f (At Nom a) -> r) -> AtFormulaCases f r
defaultIs f = Cases f f f  f f f  f f  f f f  f


instance CaseAnalysis (Formula nom prop rel var (At Nom f)) (AtFormulaCases (Formula nom prop rel var) r -> r) where
    doCase f@(At _ Top)                 = flip atTop     f
    doCase f@(At _ (Prop _))            = flip atProp    f
    doCase f@(At _ (Nom  _))            = flip atNom     f
    doCase f@(At _ (NegTop))            = flip atNegTop  f
    doCase f@(At _ (NegProp _))         = flip atNegProp f
    doCase f@(At _ (NegNom _))          = flip atNegNom  f
    doCase f@(At _ (_ :&: _))           = flip atConj    f
    doCase f@(At _ (_ :|: _))           = flip atDisj    f
    doCase f@(At _ (Diam _ (Nom _)))    = flip atDiamNom f
    doCase   (At i (Diam r (Opaque f))) = doCase (At i $ Diam r f)
    doCase f@(At _ (Diam _ _))          = flip atDiamF   f
    doCase f@(At _ (Box _ _))           = flip atBoxF    f
    doCase f@(At _ (Down _ _))          = flip atDownF   f
    doCase   (At _ f@(At _ _))          = doCase f
    doCase   (At i (Opaque f))          = doCase (At i f)
    doCase _                            = error "doCase: Not a valid case!"



opaque :: Formula nom prop rel var f -> Formula nom prop rel var Opaque
opaque o_f@(Opaque _) = o_f
opaque f              = Opaque f

maybeAddPrefix :: nom -> Formula nom prop rel var Opaque ->  Formula nom prop rel var (At Nom Opaque)
maybeAddPrefix _ (Opaque (At n f)) = At n (opaque f)
maybeAddPrefix i  opaque_f         = At i  opaque_f

nnfAtFormula :: (F.Formula nom prop rel var) -> nom -> Formula nom prop rel var (At Nom Opaque)
nnfAtFormula f = flip maybeAddPrefix (unsafeFromF . F.nnf $ f)


unsafeFromF :: F.Formula nom prop rel var -> Formula nom prop rel var Opaque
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

-- asPosLit :: AtFormula nom prop rel var -> Maybe (PosLit nom prop rel var)
-- asPosLit at_f = doCaseAF at_f  (defaultIs (const Nothing)){atNom     = Just . EqPL,
--                                                            atProp    = Just . PropPL,
--                                                            atDiamNom = Just . RelPL}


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

instance HasLabel (PosLit nom prop rel var) nom where
    label f = doCasePL f label label label


class Replace a b f_a f_b
   => OnSubf f a b f_a f_b where
    onSubf :: (f a -> f b) -> f f_a -> f f_b

instance Negation (Formula nom prop rel var) b (Neg b)
      => OnSubf (Formula nom prop rel var) a b (Neg a) (Neg b) where
    onSubf fun  NegTop     = neg . fun $ Top
    onSubf fun (NegNom i)  = neg . fun $ Nom  i
    onSubf fun (NegProp p) = neg . fun $ Prop p
    onSubf fun (NegSVar x) = neg . fun $ SVar x

instance OnSubf (Formula nom prop rel var) a b (Diam a) (Diam b) where
    onSubf fun (Diam r f) = Diam r (fun f)

instance OnSubf (Formula nom prop rel var) a b (Box a) (Box b) where
    onSubf fun (Box r f) = Box r (fun f)

instance OnSubf (Formula nom prop rel var) a b (At s a) (At s b) where
    onSubf fun (At  i f) = At  i (fun f)
    onSubf fun (Atv x f) = Atv x (fun f)

instance OnSubf (Formula nom prop rel var) a b (Down a) (Down b) where
    onSubf fun (Down x f) = Down x (fun f)


class HasSubformula f a b | a -> b where
    subf :: f a -> f b


instance HasSubformula (Formula nom prop rel var) (Neg f) f where
    subf NegTop     = Top
    subf (NegProp p) = Prop p
    subf (NegNom  n) = Nom n
    subf (NegSVar x) = SVar x

instance HasSubformula (Formula nom prop rel var) (Diam f) f where
    subf (Diam _ f) = f

instance HasSubformula (Formula nom prop rel var) (Box f) f where
    subf (Box _ f) = f

instance HasSubformula (Formula nom prop rel var) (At a f) f where
    subf (At  _ f) = f
    subf (Atv _ f) = f

instance HasSubformula (Formula nom prop rel var) (Down f) f where
    subf (Down _ f) = f

class HasSubformulas f a b1 b2 | a -> b1, a -> b2 where
    subfs :: f a -> (f b1, f b2)

instance HasSubformulas (Formula nom prop rel var) (f1 :&: f2) f1 f2 where
    subfs (f1 :&: f2) = (f1, f2)

instance HasSubformulas (Formula nom prop rel var) (f1 :|: f2) f1 f2 where
    subfs (f1 :|: f2) = (f1, f2)


class Flatten f flattened | f -> flattened where
    flatten :: f -> flattened

instance Flatten (Formula nom prop rel var (At Nom Nom)) (nom,nom) where
    flatten (At i (Nom j)) = (i,j)

instance Flatten (Formula nom prop rel var (At Nom (Neg Nom))) (nom, nom) where
    flatten (At i (NegNom j)) = (i,j)

instance Flatten (Formula nom prop rel var (At Nom Prop)) (nom, prop) where
    flatten (At i (Prop p)) = (i, p)

instance Flatten (Formula nom prop rel var (At Nom (Neg Prop))) (nom, prop) where
    flatten (At i (NegProp p)) = (i, p)

instance Flatten (Formula nom prop rel var (At Nom (Diam Nom))) (nom, rel, nom) where
    flatten (At i (Diam r (Nom j))) = (i, r, j)


class ModalOp a mod | a -> mod where
    relSymbol :: a -> mod

instance ModalOp (Formula nom prop rel var (Diam f)) rel where
    relSymbol (Diam r _) = r

instance ModalOp (Formula nom prop rel var (Box f)) rel  where
    relSymbol (Box r _) = r


class Atom a b | a -> b where
    symbol     :: a -> b
    fromSymbol :: b -> a

instance Atom (Formula nom prop rel var Top) () where
    symbol Top = ()
    fromSymbol = const Top

instance Atom (Formula nom prop rel var Prop) prop where
    symbol (Prop p) = p
    fromSymbol      = Prop

instance Atom (Formula nom prop rel var Nom) nom where
    symbol (Nom n) = n
    fromSymbol     = Nom

instance Atom (Formula nom prop rel var SVar) var where
    symbol (SVar x) = x
    fromSymbol      = SVar


class Negation f a b | a -> b, b -> a where
    neg :: f a -> f b

instance Negation (Formula nom prop rel var) Top (Neg Top) where
    neg Top = NegTop

instance Negation (Formula nom prop rel var) (Neg Top) Top where
    neg NegTop = Top

instance Negation (Formula nom prop rel var) Nom (Neg Nom) where
    neg (Nom i) = NegNom i

instance Negation (Formula nom prop rel var) (Neg Nom) Nom where
    neg (NegNom i) = Nom i

instance Negation (Formula nom prop rel var) Prop (Neg Prop) where
    neg (Prop p) = NegProp p

instance Negation (Formula nom prop rel var) (Neg Prop) Prop where
    neg (NegProp p) = Prop p

instance Negation (Formula nom prop rel var) SVar (Neg SVar) where
    neg (SVar x) = NegSVar x

instance Negation (Formula nom prop rel var) (Neg SVar) SVar where
    neg (NegSVar x) = SVar x

instance (Negation (Formula nom prop rel var) a a', Negation (Formula nom prop rel var) b b')
       => Negation (Formula nom prop rel var) (a :&: b) (a' :|: b') where
    neg (l :&: r) = neg l :|: neg r

instance (Negation (Formula nom prop rel var) a a', Negation (Formula nom prop rel var) b b')
       => Negation (Formula nom prop rel var) (a :|: b) (a' :&: b') where
    neg (l :|: r) = neg l :&: neg r

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (Diam a) (Box b) where
    neg (Diam r f) = Box r (neg f)

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (Box a) (Diam b) where
    neg (Box r f) = Diam r (neg f)

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (At c a) (At c b) where
    neg (At  i f) = At  i (neg f)
    neg (Atv x f) = Atv x (neg f)

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (Down a) (Down b) where
    neg (Down x f) = Down x (neg f)

---------------------------------------
-- QuickCheck stuff                   -
---------------------------------------


instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom Opaque)) where
    arbitrary   = do f <- arbitrary
                     i <- arbitrary
                     let sentence = foldr F.Down f (F.freeVars f)
                     return (nnfAtFormula sentence i)
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var Opaque) where
    arbitrary   = do at_f <- arbitrary
                     return $ subf (at_f :: Formula nom prop rel var (At Nom Opaque))
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom Nom)) where
    arbitrary = do i <- arbitrary
                   j <- arbitrary
                   return $ At i (Nom j)
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom (Neg Nom))) where
    arbitrary = do i <- arbitrary
                   j <- arbitrary
                   return $ At i (NegNom j)
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom Prop)) where
    arbitrary = do i <- arbitrary
                   p <- arbitrary
                   return $ At i (Prop p)
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom (Neg Prop))) where
    arbitrary = do i <- arbitrary
                   p <- arbitrary
                   return $ At i (NegProp p)
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom (Diam Nom))) where
    arbitrary = do i <- arbitrary
                   r <- arbitrary
                   j <- arbitrary
                   return $ At i (Diam r $ Nom j)
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom (Diam Opaque))) where
    arbitrary = do i <- arbitrary
                   r <- arbitrary
                   f <- arbitrary
                   return $ At i (Diam r f)
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var (At Nom (Box Opaque))) where
    arbitrary = do i <- arbitrary
                   r <- arbitrary
                   f <- arbitrary
                   return $ At i (Box r f)
    --
    coarbitrary = coarbitrary . unNNF

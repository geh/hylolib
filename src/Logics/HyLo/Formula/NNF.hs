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
    opaque, nnfAtFormula,
    --
    metaprop_read_Opaque,      prop_read_Opaque,
    metaprop_read_AtNomOpaque, prop_read_AtNomOpaque)

where

import Test.QuickCheck( Arbitrary(..) )
import Control.Monad  ( liftM )

import Text.Read( Read(..) )

import Logics.HyLo.Signature(HasSignature(..))
import Logics.HyLo.Signature.Simple(PropSymbol, NomSymbol, RelSymbol, StateVar)

import qualified Logics.HyLo.Formula as F(Formula(..), nnf, composeMap, mapSig, freeVars)

import Logics.HyLo.Formula.NNF.TypeLevel


class NNF a nom prop rel var | a -> nom, a -> prop, a -> rel, a -> var where
    unNNF :: a -> F.Formula nom prop rel var

data Formula nom prop rel var f where
    Top     ::                                 Formula nom prop rel var Top
    Nom     :: nom                          -> Formula nom prop rel var Nom
    Prop    :: prop                         -> Formula nom prop rel var Prop
    SVar    :: var                          -> Formula nom prop rel var SVar
    NegTop  ::                                 Formula nom prop rel var (Neg Top)
    NegNom  :: nom                          -> Formula nom prop rel var (Neg Nom)
    NegProp :: prop                         -> Formula nom prop rel var (Neg Prop)
    NegSVar :: var                          -> Formula nom prop rel var (Neg SVar)
    Disj    :: [Formula nom prop rel var f] -> Formula nom prop rel var Disj
    Conj    :: [Formula nom prop rel var f] -> Formula nom prop rel var Conj
    Diam    :: rel                          ->
               Formula nom prop rel var f   -> Formula nom prop rel var (Diam f)
    Box     :: rel                          ->
               Formula nom prop rel var f   -> Formula nom prop rel var (Box f)
    At      :: nom                          ->
               Formula nom prop rel var f   -> Formula nom prop rel var (At Nom f)
    Atv     :: var                          ->
               Formula nom prop rel var f   -> Formula nom prop rel var (At SVar f)
    Down    :: var                          ->
               Formula nom prop rel var f   -> Formula nom prop rel var (Down f)
    Opaque  :: Formula nom prop rel var f   -> Formula nom prop rel var Opaque

instance (Eq nom, Eq prop, Eq rel, Eq var) => Eq (Formula nom prop rel var f) where
    f1 == f2 = unNNF f1 == unNNF f2

instance (Ord nom, Ord prop, Ord rel, Ord var) => Ord (Formula nom prop rel var f) where
    compare f1 f2 = compare (unNNF f1) (unNNF f2)

instance (Show nom, Show prop, Show rel, Show var) => Show (Formula nom prop rel var f) where
    show = show . unNNF

data P = P deriving (Show, Read)
data N = N deriving (Show, Read)
data X = X deriving (Show, Read)
data R = R deriving (Show, Read)

showDebug :: Formula nom prop rel var f -> String
showDebug = showDebugF . unNNF

showDebugF :: F.Formula nom prop rel var -> String
showDebugF = show . F.mapSig (const N) (const P) (const R) (const X)

instance (Read nom, Read prop, Read rel, Read var) => Read (Formula nom prop rel var Opaque) where
    readPrec = unsafeFromF =<< readPrec

instance (Read nom, Read prop, Read rel, Read var) => Read (Formula nom prop rel var (At Nom Opaque)) where
    readPrec = asAtOpaque =<< readPrec
        where asAtOpaque :: Monad m => Formula nom prop rel var Opaque -> m (Formula nom prop rel var (At Nom Opaque))
              asAtOpaque (Opaque f@(At _ _)) = return $ onSubf opaque f
              asAtOpaque  _                  = fail "Not an at-formula"

instance NNF (Formula nom prop rel var f) nom prop rel var where
    unNNF  Top        = F.Top
    unNNF  NegTop     = F.Neg F.Top
    unNNF (Prop p)    = F.Prop p
    unNNF (NegProp p) = F.Neg $ F.Prop p
    unNNF (Nom n)     = F.Nom n
    unNNF (NegNom n)  = F.Neg $ F.Nom n
    unNNF (SVar v)    = F.SVar v
    unNNF (NegSVar v) = F.Neg $ F.SVar v
    unNNF (Disj [f])  = unNNF f
    unNNF (Disj fs)   = foldr1 (F.:|:) $ map unNNF fs
    unNNF (Conj [f])  = unNNF f
    unNNF (Conj fs)   = foldr1 (F.:&:) $ map unNNF fs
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
    atTop     ::            f (At Nom Top)        -> r,
    atProp    ::            f (At Nom Prop)       -> r,
    atNom     ::            f (At Nom Nom)        -> r,
    --
    atNegTop  ::            f (At Nom (Neg Top))  -> r,
    atNegProp ::            f (At Nom (Neg Prop)) -> r,
    atNegNom  ::            f (At Nom (Neg Nom))  -> r,
    --
    atConj    ::            f (At Nom Conj)       -> r,
    atDisj    ::            f (At Nom Disj)       -> r,
    --
    atDiamNom ::            f (At Nom (Diam Nom)) -> r,
    atDiamF   :: forall a . f (At Nom (Diam a))   -> r,
    atBoxF    :: forall a . f (At Nom (Box a))    -> r,
    --
    atDownF   :: forall a . f (At Nom (Down a))   -> r
}


defaultIs :: (forall a . f (At Nom a) -> r) -> AtFormulaCases f r
defaultIs f = Cases f f f  f f f  f f  f f f  f

instance Functor (AtFormulaCases f) where
    fmap f cases = Cases{atTop     = f . atTop     cases,
                         atProp    = f . atProp    cases,
                         atNom     = f . atNom     cases,
                         --
                         atNegTop  = f . atNegTop  cases,
                         atNegProp = f . atNegProp cases,
                         atNegNom  = f . atNegNom  cases,
                         --
                         atConj    = f . atConj    cases,
                         atDisj    = f . atDisj    cases,
                         --
                         atDiamNom = f . atDiamNom cases,
                         atDiamF   = f . atDiamF   cases,
                         atBoxF    = f . atBoxF    cases,
                         --
                         atDownF   = f . atDownF   cases
                        }

instance CaseAnalysis (Formula nom prop rel var (At Nom f)) (AtFormulaCases (Formula nom prop rel var) r -> r) where
    doCase f@(At _ Top)                 = flip atTop     f
    doCase f@(At _ (Prop _))            = flip atProp    f
    doCase f@(At _ (Nom  _))            = flip atNom     f
    doCase f@(At _ (NegTop))            = flip atNegTop  f
    doCase f@(At _ (NegProp _))         = flip atNegProp f
    doCase f@(At _ (NegNom _))          = flip atNegNom  f
    doCase f@(At _ (Conj _))            = flip atConj    f
    doCase f@(At _ (Disj _))            = flip atDisj    f
    doCase f@(At _ (Diam _ (Nom _)))    = flip atDiamNom f
    doCase   (At i (Diam r (Opaque f))) = doCase (At i $ Diam r f)
    doCase f@(At _ (Diam _ _))          = flip atDiamF   f
    doCase f@(At _ (Box _ _))           = flip atBoxF    f
    doCase f@(At _ (Down _ _))          = flip atDownF   f
    doCase   (At _ f@(At _ _))          = doCase f
    doCase   (At i (Opaque f))          = doCase (At i f)
    doCase f                            = error $ "doCase: Not a valid case: " ++ showDebug f



opaque :: Formula nom prop rel var f -> Formula nom prop rel var Opaque
opaque o_f@(Opaque _) = o_f
opaque f              = Opaque f

maybeAddPrefix :: nom -> Formula nom prop rel var Opaque ->  Formula nom prop rel var (At Nom Opaque)
maybeAddPrefix _ (Opaque (At n f)) = At n (opaque f)
maybeAddPrefix i  opaque_f         = At i  opaque_f

nnfAtFormula :: (F.Formula nom prop rel var) -> nom -> Formula nom prop rel var (At Nom Opaque)
nnfAtFormula f = flip maybeAddPrefix (get . unsafeFromF . F.nnf $ f)
    where get = maybe (error $ "nnfAtFormula: Unexpected formula: " ++ showDebugF f) id


unsafeFromF :: Monad m => F.Formula nom prop rel var -> m (Formula nom prop rel var Opaque)
unsafeFromF          F.Top       = return $ Opaque Top
unsafeFromF   (F.Neg F.Top)      = return $ Opaque NegTop
unsafeFromF          F.Bot       = return $ Opaque NegTop
unsafeFromF   (F.Neg F.Bot)      = return $ Opaque Top
unsafeFromF          (F.Prop p)  = return $ Opaque (Prop p)
unsafeFromF   (F.Neg (F.Prop p)) = return $ Opaque (NegProp p)
unsafeFromF          (F.Nom n)   = return $ Opaque (Nom n)
unsafeFromF   (F.Neg (F.Nom n))  = return $ Opaque (NegNom n)
unsafeFromF          (F.SVar v)  = return $ Opaque (SVar v)
unsafeFromF   (F.Neg (F.SVar v)) = return $ Opaque (NegSVar v)
unsafeFromF f@(_ F.:&: _)        = (Opaque . Conj)  `liftM` (mapM unsafeFromF $ listifyC f)
unsafeFromF f@(_ F.:|: _)        = (Opaque . Disj)  `liftM` (mapM unsafeFromF $ listifyD f)
unsafeFromF   (F.Diam r f)       = let diam = \(Opaque f') -> Opaque (Diam r f')
                                   in  diam `liftM` (unsafeFromF f)
unsafeFromF   (F.Box  r f)       = let box  = \(Opaque f') -> Opaque (Box r f')
                                   in  box `liftM` (unsafeFromF f)
unsafeFromF   (F.At n f)         = let at  = \(Opaque f') -> Opaque (At   n f')
                                   in  at `liftM` (unsafeFromF f)
unsafeFromF   (F.Atv v f)        = let atv = \(Opaque f') -> Opaque (Atv  v f')
                                   in  atv `liftM` (unsafeFromF f)
unsafeFromF   (F.Down v f)       = let down = \(Opaque f') -> Opaque (Down v f')
                                   in  down `liftM` (unsafeFromF f)
unsafeFromF f                    = fail $ "unsafeFromF: Unexpected formula: " ++ showDebugF f

listifyD :: F.Formula nom prop rel var -> [F.Formula nom prop rel var]
listifyD (f1 F.:|: f2) = listifyD f1 ++ listifyD f2
listifyD f             = [f]

listifyC :: F.Formula nom prop rel var -> [F.Formula nom prop rel var]
listifyC (f1 F.:&: f2) = listifyC f1 ++ listifyC f2
listifyC f             = [f]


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

instance HasLabel (Formula nom prop rel var (At Nom f)) (Formula nom prop rel var Nom) where
    label (At n _) = Nom n

instance HasLabel (PosLit nom prop rel var) (Formula nom prop rel var Nom) where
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

class HasSubformulas f a where
    subfs :: f a -> [f Opaque]

instance HasSubformulas (Formula nom prop rel var) Conj where
    subfs (Conj fs) = map opaque fs

instance HasSubformulas (Formula nom prop rel var) Disj where
    subfs (Disj fs) = map opaque fs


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

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (Diam a) (Box b) where
    neg (Diam r f) = Box r (neg f)

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (Box a) (Diam b) where
    neg (Box r f) = Diam r (neg f)

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (At c a) (At c b) where
    neg (At  i f) = At  i (neg f)
    neg (Atv x f) = Atv x (neg f)

instance Negation (Formula nom prop rel var) a b => Negation (Formula nom prop rel var) (Down a) (Down b) where
    neg (Down x f) = Down x (neg f)

instance Negation (Formula nom prop rel var) Opaque Opaque where
    neg (Opaque   Top)        = Opaque NegTop
    neg (Opaque  (Nom  i))    = Opaque $ NegNom i
    neg (Opaque  (Prop p))    = Opaque $ NegProp p
    neg (Opaque  (SVar x))    = Opaque $ NegSVar x
    neg (Opaque   NegTop)     = Opaque $ Top
    neg (Opaque  (NegNom  i)) = Opaque $ Nom i
    neg (Opaque  (NegProp p)) = Opaque $ Prop p
    neg (Opaque  (NegSVar x)) = Opaque $ SVar x
    neg (Opaque  (Disj fs))   = Opaque . Conj $ map (neg . opaque) fs
    neg (Opaque  (Conj fs))   = Opaque . Disj $ map (neg . opaque) fs
    neg (Opaque  (Diam r f))  = Opaque $ Box  r (neg . opaque $ f)
    neg (Opaque  (Box  r f))  = Opaque $ Diam r (neg . opaque $ f)
    neg (Opaque  (At   i f))  = Opaque $ At   i (neg . opaque $ f)
    neg (Opaque  (Atv  x f))  = Opaque $ Atv  x (neg . opaque $ f)
    neg (Opaque  (Down x f))  = Opaque $ Down x (neg . opaque $ f)
    neg (Opaque f@Opaque{})   = neg f

---------------------------------------
-- QuickCheck stuff                   -
---------------------------------------

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var Opaque) where
    arbitrary   = do f <- arbitrary
                     let sentence = foldr F.Down f (F.freeVars f)
                     return (subf $ nnfAtFormula (removeUniversals sentence) undefined)
    --
    coarbitrary = coarbitrary . unNNF

removeUniversals :: F.Formula nom prop rel var -> F.Formula nom prop rel var
removeUniversals (F.A f) = removeUniversals f
removeUniversals (F.E f) = removeUniversals f
removeUniversals f       = F.composeMap id removeUniversals f

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var Top) where
    arbitrary   = return Top
    coarbitrary = const $ coarbitrary ()

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var Prop) where
    arbitrary = liftM Prop arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var Nom) where
    arbitrary = liftM Nom arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var SVar) where
    arbitrary = liftM SVar arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var (Neg Prop)) where
    arbitrary = liftM NegProp arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var (Neg Nom)) where
    arbitrary = liftM NegNom arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var (Neg SVar)) where
    arbitrary = liftM NegSVar arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Arbitrary (Formula nom prop rel var f))
      => Arbitrary (Formula nom prop rel var (At Nom f)) where
    arbitrary   = do f <- arbitrary
                     i <- arbitrary
                     return $ At i f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Arbitrary (Formula nom prop rel var f))
      => Arbitrary (Formula nom prop rel var (Diam f)) where
    arbitrary   = do f <- arbitrary
                     r <- arbitrary
                     return $ Diam r f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Arbitrary (Formula nom prop rel var f))
      => Arbitrary (Formula nom prop rel var (Box f)) where
    arbitrary   = do f <- arbitrary
                     r <- arbitrary
                     return $ Box r f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var Disj) where
    arbitrary   = do fs <- arbitrary
                     return $ Disj (fs :: [Formula nom prop rel var Opaque])
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var, Eq var)
      => Arbitrary (Formula nom prop rel var Conj) where
    arbitrary   = do fs <- arbitrary
                     return $ Conj (fs :: [Formula nom prop rel var Opaque])
    --
    coarbitrary = coarbitrary . unNNF


metaprop_read_NNF :: (Show      (Formula nom prop rel var f),
                      Read      (Formula nom prop rel var f),
                      Eq        (Formula nom prop rel var f),
                      Arbitrary (Formula nom prop rel var f))
                      => Formula nom prop rel var f -> Bool
metaprop_read_NNF f = f == (read . show $ f)

metaprop_read_Opaque :: (Show      (Formula nom prop rel var Opaque),
                         Read      (Formula nom prop rel var Opaque),
                         Eq        (Formula nom prop rel var Opaque),
                         Arbitrary (Formula nom prop rel var Opaque))
                      => Formula nom prop rel var Opaque -> Bool
metaprop_read_Opaque = metaprop_read_NNF

metaprop_read_AtNomOpaque :: (Show      (Formula nom prop rel var (At Nom Opaque)),
                              Read      (Formula nom prop rel var (At Nom Opaque)),
                              Eq        (Formula nom prop rel var (At Nom Opaque)),
                              Arbitrary (Formula nom prop rel var (At Nom Opaque)))
                           => Formula nom prop rel var (At Nom Opaque) -> Bool
metaprop_read_AtNomOpaque = metaprop_read_NNF

type TestFormula f = Formula NomSymbol PropSymbol RelSymbol StateVar f

prop_read_Opaque :: TestFormula Opaque -> Bool
prop_read_Opaque = metaprop_read_Opaque

prop_read_AtNomOpaque :: TestFormula (At Nom Opaque) -> Bool
prop_read_AtNomOpaque = metaprop_read_AtNomOpaque

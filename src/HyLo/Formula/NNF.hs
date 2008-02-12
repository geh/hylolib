{-# OPTIONS_GHC -fglasgow-exts
                -fallow-undecidable-instances
                -fno-warn-incomplete-patterns #-}
module HyLo.Formula.NNF(
    module HyLo.Formula.NNF.TypeLevel,
    --
    NNF(..), Atom(..), Negation(..),
    HasSubformula(..), HasSubformulas(..),
    HasLabel(..), ModalOp(..), boundVar,
    Flatten(..), OnSubf(..),
    InstanceFreeVar(..), mapSig, replaceNom,
    AtFormulaCases(..), defaultIs,
    CaseAnalysis(..),
    Formula(..),
    opaque, nnfAtFormula,
    --
    metap_read_Opaque, metap_read_AtNomOpaque,
    unit_tests )

where

import Test.QuickCheck ( Arbitrary(..) )
import HyLo.Test       ( UnitTest, runTest )
import Control.Monad   ( liftM )

import Text.Show.Functions ()

import Text.Read ( Read(..) )

import HyLo.Signature ( HasSignature(..), HasVariables(..) )
import HyLo.Signature.Simple ( PropSymbol, NomSymbol, RelSymbol, StateVar )

import qualified HyLo.Formula as F

import HyLo.Formula.NNF.TypeLevel


class NNF a n p r v | a -> n, a -> p, a -> r, a -> v where
    unNNF :: a -> F.Formula n p r v

data Formula n p r v f where
    Top     :: Formula n p r v Top
    NegTop  :: Formula n p r v (Neg Top)
    --
    Nom     :: n -> Formula n p r v Nom
    Prop    :: p -> Formula n p r v Prop
    SVar    :: v -> Formula n p r v SVar
    NegNom  :: n -> Formula n p r v (Neg Nom)
    NegProp :: p -> Formula n p r v (Neg Prop)
    NegSVar :: v -> Formula n p r v (Neg SVar)
    --
    Disj    :: [Formula n p r v f] -> Formula n p r v Disj
    Conj    :: [Formula n p r v f] -> Formula n p r v Conj
    --
    Diam    :: r -> Formula n p r v f -> Formula n p r v (Diam f)
    Box     :: r -> Formula n p r v f -> Formula n p r v (Box f)
    --
    At      :: n -> Formula n p r v f -> Formula n p r v (At Nom f)
    Atv     :: v -> Formula n p r v f -> Formula n p r v (At SVar f)
    --
    Down    :: v -> Formula n p r v f -> Formula n p r v (Down f)
    --
    Opaque  :: Formula n p r v f -> Formula n p r v Opaque

instance (Eq n, Eq p, Eq r, Eq v) => Eq (Formula n p r v f) where
    f1 == f2 = unNNF f1 == unNNF f2

instance (Ord n, Ord p, Ord r, Ord v) => Ord (Formula n p r v f) where
    compare f1 f2 = compare (unNNF f1) (unNNF f2)

instance (Show n, Show p, Show r, Show v) => Show (Formula n p r v f) where
    show = show . unNNF

data P = P deriving (Show, Read)
data N = N deriving (Show, Read)
data X = X deriving (Show, Read)
data R = R deriving (Show, Read)

showDebug :: Formula n p r v f -> String
showDebug = showDebugF . unNNF

showDebugF :: F.Formula n p r v -> String
showDebugF = show . F.mapSig (const N) (const P) (const R) (const X)

instance (Read n, Read p, Read r, Read v) => Read (Formula n p r v Opaque) where
    readPrec = unsafeFromF =<< readPrec

instance (Read n, Read p, Read r, Read v)
      => Read (Formula n p r v (At Nom Opaque)) where
    readPrec = asAtOpaque =<< readPrec
        where asAtOpaque :: Monad m
                         => Formula n p r v Opaque
                         -> m (Formula n p r v (At Nom Opaque))
              asAtOpaque (Opaque f@(At _ _)) = return $ onSubf opaque f
              asAtOpaque  _                  = fail "Not an at-formula"


instance (Read n, Read p, Read r, Read v)
      => Read (Formula n p r v (At Nom Nom)) where
    readPrec = asAtNom =<< readPrec
        where asAtNom :: Monad m
                      => Formula n p r v Opaque
                      -> m (Formula n p r v (At Nom Nom))
              asAtNom (Opaque f@(At _ Nom{})) = return f
              asAtNom _                       = fail "Not an equality"

instance (Read n, Read p, Read r, Read v)
      => Read (Formula n p r v (At Nom Prop)) where
    readPrec = asAtNom =<< readPrec
        where asAtNom :: Monad m
                      => Formula n p r v Opaque
                      -> m (Formula n p r v (At Nom Prop))
              asAtNom (Opaque f@(At _ Prop{})) = return f
              asAtNom _                        = fail "Not an at-prop"

instance (Read n, Read p, Read r, Read v)
      => Read (Formula n p r v (At Nom (Diam Nom))) where
    readPrec = asAtNom =<< readPrec
        where asAtNom :: Monad m
                      => Formula n p r v Opaque
                      -> m (Formula n p r v (At Nom (Diam Nom)))
              asAtNom (Opaque f@(At _ (Diam _ Nom{}))) = return f
              asAtNom _                                = fail "Not a relation"


instance NNF (Formula n p r v f) n p r v where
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

instance (Ord n, Ord p, Ord r) => HasSignature (Formula n p r v f) n p r where
    getSignature = getSignature . unNNF

instance Ord v => HasVariables (Formula n p r v f) v where
    getVariables = getVariables . unNNF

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

instance CaseAnalysis (Formula n p r v (At Nom f))
                      (AtFormulaCases (Formula n p r v) a -> a) where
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
    doCase f                            = error $ "doCase: Invalid case: " ++
                                                   showDebug f


opaque :: Formula n p r v f -> Formula n p r v Opaque
opaque o_f@(Opaque _) = o_f
opaque f              = Opaque f

maybeAddPrefix :: n
               -> Formula n p r v Opaque
               -> Formula n p r v (At Nom Opaque)
maybeAddPrefix _ (Opaque (At n f)) = At n (opaque f)
maybeAddPrefix i  opaque_f         = At i  opaque_f

nnfAtFormula :: n
             -> F.Formula n p r v
             -> Formula n p r v (At Nom Opaque)
nnfAtFormula n = maybeAddPrefix n . get . unsafeFromF . F.nnf
    where get = maybe (error $ "nnfAtFormula: Unexpected formula") id


unsafeFromF :: Monad m => F.Formula n p r v -> m (Formula n p r v Opaque)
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
unsafeFromF f@(_ F.:&: _)        = (Opaque . Conj) `liftM`
                                   (mapM unsafeFromF $ listifyC f)
unsafeFromF f@(_ F.:|: _)        = (Opaque . Disj) `liftM`
                                   (mapM unsafeFromF $ listifyD f)
unsafeFromF   (F.Diam r f)       = do op <- unsafeFromF f
                                      case op of
                                        Opaque f' -> return $ Opaque (Diam r f')
unsafeFromF   (F.Box  r f)       = do op <- unsafeFromF f
                                      case op of
                                        Opaque f' -> return $ Opaque (Box r f')
unsafeFromF   (F.At n f)         = do op <- unsafeFromF f
                                      case op of
                                        Opaque f' -> return $ Opaque (At n f')
unsafeFromF   (F.Atv v f)        = do op <- unsafeFromF f
                                      case op of
                                        Opaque f' -> return $ Opaque (Atv v f')
unsafeFromF   (F.Down v f)       = do op <- unsafeFromF f
                                      case op of
                                        Opaque f' -> return $ Opaque (Down v f')
unsafeFromF f                    = fail $ "unsafeFromF: Unexpected formula: " ++
                                          showDebugF f

listifyD :: F.Formula n p r v -> [F.Formula n p r v]
listifyD (f1 F.:|: f2) = listifyD f1 ++ listifyD f2
listifyD f             = [f]

listifyC :: F.Formula n p r v -> [F.Formula n p r v]
listifyC (f1 F.:&: f2) = listifyC f1 ++ listifyC f2
listifyC f             = [f]


class HasLabel a nom | a -> nom where
    label :: a -> nom

instance HasLabel (Formula n p r v (At Nom f)) (Formula n p r v Nom) where
    label (At n _) = Nom n


boundVar :: Formula n p r v (Down f) -> v
boundVar (Down x _) = x

class Replace a b f_a f_b => OnSubf f a b f_a f_b where
    onSubf :: (f a -> f b) -> f f_a -> f f_b

instance Negation (Formula n p r v) b (Neg b)
      => OnSubf (Formula n p r v) a b (Neg a) (Neg b) where
    onSubf fun  NegTop     = neg . fun $ Top
    onSubf fun (NegNom i)  = neg . fun $ Nom  i
    onSubf fun (NegProp p) = neg . fun $ Prop p
    onSubf fun (NegSVar x) = neg . fun $ SVar x

instance OnSubf (Formula n p r v) a b (Diam a) (Diam b) where
    onSubf fun (Diam r f) = Diam r (fun f)

instance OnSubf (Formula n p r v) a b (Box a) (Box b) where
    onSubf fun (Box r f) = Box r (fun f)

instance OnSubf (Formula n p r v) a b (At s a) (At s b) where
    onSubf fun (At  i f) = At  i (fun f)
    onSubf fun (Atv x f) = Atv x (fun f)

instance OnSubf (Formula n p r v) a b (Down a) (Down b) where
    onSubf fun (Down x f) = Down x (fun f)


class HasSubformula f a b | a -> b where
    subf :: f a -> f b


instance HasSubformula (Formula n p r v) (Neg f) f where
    subf NegTop     = Top
    subf (NegProp p) = Prop p
    subf (NegNom  n) = Nom n
    subf (NegSVar x) = SVar x

instance HasSubformula (Formula n p r v) (Diam f) f where
    subf (Diam _ f) = f

instance HasSubformula (Formula n p r v) (Box f) f where
    subf (Box _ f) = f

instance HasSubformula (Formula n p r v) (At a f) f where
    subf (At  _ f) = f
    subf (Atv _ f) = f

instance HasSubformula (Formula n p r v) (Down f) f where
    subf (Down _ f) = f

class HasSubformulas f a where
    subfs :: f a -> [f Opaque]

instance HasSubformulas (Formula n p r v) Conj where
    subfs (Conj fs) = map opaque fs

instance HasSubformulas (Formula n p r v) Disj where
    subfs (Disj fs) = map opaque fs


class Flatten f flattened | f -> flattened where
    flatten :: f -> flattened

instance Flatten (Formula n p r v (At Nom Nom)) (n, n) where
    flatten (At i (Nom j)) = (i,j)

instance Flatten (Formula n p r v (At Nom (Neg Nom))) (n, n) where
    flatten (At i (NegNom j)) = (i,j)

instance Flatten (Formula n p r v (At Nom Prop)) (n, p) where
    flatten (At i (Prop p)) = (i, p)

instance Flatten (Formula n p r v (At Nom (Neg Prop))) (n, p) where
    flatten (At i (NegProp p)) = (i, p)

instance Flatten (Formula n p r v (At Nom (Diam Nom))) (n, r, n) where
    flatten (At i (Diam r (Nom j))) = (i, r, j)


class ModalOp a mod | a -> mod where
    relSym :: a -> mod

instance ModalOp (Formula n p r v (Diam f)) r where
    relSym (Diam r _) = r

instance ModalOp (Formula n p r v (Box f)) r  where
    relSym (Box r _) = r


class Atom a b | a -> b where
    symbol     :: a -> b
    fromSymbol :: b -> a

instance Atom (Formula n p r v Top) () where
    symbol Top = ()
    fromSymbol = const Top

instance Atom (Formula n p r v Prop) p where
    symbol (Prop p) = p
    fromSymbol      = Prop

instance Atom (Formula n p r v Nom) n where
    symbol (Nom n) = n
    fromSymbol     = Nom

instance Atom (Formula n p r v SVar) v where
    symbol (SVar x) = x
    fromSymbol      = SVar


class Negation f a b | a -> b, b -> a where
    neg :: f a -> f b

instance Negation (Formula n p r v) Top (Neg Top) where
    neg Top = NegTop

instance Negation (Formula n p r v) (Neg Top) Top where
    neg NegTop = Top

instance Negation (Formula n p r v) Nom (Neg Nom) where
    neg (Nom i) = NegNom i

instance Negation (Formula n p r v) (Neg Nom) Nom where
    neg (NegNom i) = Nom i

instance Negation (Formula n p r v) Prop (Neg Prop) where
    neg (Prop p) = NegProp p

instance Negation (Formula n p r v) (Neg Prop) Prop where
    neg (NegProp p) = Prop p

instance Negation (Formula n p r v) SVar (Neg SVar) where
    neg (SVar x) = NegSVar x

instance Negation (Formula n p r v) (Neg SVar) SVar where
    neg (NegSVar x) = SVar x

instance Negation (Formula n p r v) a b
      => Negation (Formula n p r v) (Diam a) (Box b) where
    neg (Diam r f) = Box r (neg f)

instance Negation (Formula n p r v) a b
      => Negation (Formula n p r v) (Box a) (Diam b) where
    neg (Box r f) = Diam r (neg f)

instance Negation (Formula n p r v) a b
      => Negation (Formula n p r v) (At c a) (At c b) where
    neg (At  i f) = At  i (neg f)
    neg (Atv x f) = Atv x (neg f)

instance Negation (Formula n p r v) a b
      => Negation (Formula n p r v) (Down a) (Down b) where
    neg (Down x f) = Down x (neg f)

instance Negation (Formula n p r v) Opaque Opaque where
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


mapSig :: (n -> n')
       -> (p -> p')
       -> (r -> r')
       -> (v -> v')
       -> Formula n  p  r  v  f
       -> Formula n' p' r' v' f
mapSig _  _  _  _  Top         = Top
mapSig _  _  _  _  NegTop      = NegTop
--
mapSig fn _  _  _  (Nom  i)    = Nom  (fn i)
mapSig _  fp _  _  (Prop p)    = Prop (fp p)
mapSig _  _  _  fv (SVar x)    = SVar (fv x)
--
mapSig fn _  _  _  (NegNom  i) = NegNom  (fn i)
mapSig _  fp _  _  (NegProp p) = NegProp (fp p)
mapSig _  _  _  fv (NegSVar x) = NegSVar (fv x)
--
mapSig fn fp fr fv (Disj fs)   = Disj (map (mapSig fn fp fr fv) fs)
mapSig fn fp fr fv (Conj fs)   = Conj (map (mapSig fn fp fr fv) fs)
--
mapSig fn fp fr fv (Diam r f)  = Diam (fr r) (mapSig fn fp fr fv f)
mapSig fn fp fr fv (Box  r f)  = Box  (fr r) (mapSig fn fp fr fv f)
--
mapSig fn fp fr fv (At  i f)   = At  (fn i) (mapSig fn fp fr fv f)
mapSig fn fp fr fv (Atv x f)   = Atv (fv x) (mapSig fn fp fr fv f)
--
mapSig fn fp fr fv (Down x f)  = Down (fv x) (mapSig fn fp fr fv f)
--
mapSig fn fp fr fv (Opaque f)  = Opaque (mapSig fn fp fr fv f)

replaceNom :: Eq n => n -> n -> Formula n p r v f -> Formula n p r v f
replaceNom i i' f@(Nom j)    = if i == j then Nom i' else f
replaceNom i i' f@(NegNom j) = if i == j then NegNom i' else f
replaceNom i i' (At  j f)    = if i == j
                                 then At i' (replaceNom i i' f)
                                 else At j  (replaceNom i i' f)
replaceNom i i' (Atv x f)    = Atv x (replaceNom i i' f)
replaceNom i i' (Disj fs)    = Disj [replaceNom i i' f | f <- fs]
replaceNom i i' (Conj fs)    = Conj [replaceNom i i' f | f <- fs]
replaceNom i i' (Diam r f)   = Diam r (replaceNom i i' f)
replaceNom i i' (Box  r f)   = Box r (replaceNom i i' f)
replaceNom i i' (Down x f)   = Down x (replaceNom i i' f)
replaceNom i i' (Opaque f)   = Opaque (replaceNom i i' f)
replaceNom _ _   f           = f


class InstanceFreeVar f v n a b | a -> b, f -> v, f -> n where
    instanceFreeVar :: v -> n -> f a -> f b

instance InstanceFreeVar (Formula n p r v) v n Top Top where
    instanceFreeVar _ _ f = f

instance InstanceFreeVar (Formula n p r v) v n Nom Nom where
    instanceFreeVar _ _ f = f

instance InstanceFreeVar (Formula n p r v) v n Prop Prop where
    instanceFreeVar _ _ f = f

instance Eq v => InstanceFreeVar (Formula n p r v) v n SVar Opaque where
    instanceFreeVar x i f@(SVar y) = if x == y then Opaque (Nom i) else Opaque f

instance (Eq v,
          InstanceFreeVar (Formula n p r v) v n neg_neg_a b,
          Negation (Formula n p r v) (Neg a) neg_neg_a,
          Negation (Formula n p r v)  b      neg_b)
      => InstanceFreeVar (Formula n p r v) v n (Neg a) neg_b where
    instanceFreeVar x i f = neg (instanceFreeVar x i (neg f))

instance (Eq v, InstanceFreeVar (Formula n p r v) v n f g)
       => InstanceFreeVar (Formula n p r v) v n (At SVar f) Opaque where
    instanceFreeVar x i (Atv y f)
                      | x == y    = Opaque $ At  i (instanceFreeVar x i f)
                      | otherwise = Opaque $ Atv y (instanceFreeVar x i f)

instance InstanceFreeVar (Formula n p r v) v n f g
      => InstanceFreeVar (Formula n p r v) v n (At Nom f) (At Nom g) where
    instanceFreeVar x i (At j f) = At j (instanceFreeVar x i f)

instance (Eq v, InstanceFreeVar (Formula n p r v) v n f g)
       => InstanceFreeVar (Formula n p r v) v n (Down f) Opaque where
    instanceFreeVar x i (Down y f)
                       | x == y    = Opaque $ Down y f
                       | otherwise = Opaque $ Down y (instanceFreeVar x i f)

instance InstanceFreeVar (Formula n p r v) v n f g
      => InstanceFreeVar (Formula n p r v) v n (Diam f) (Diam g) where
    instanceFreeVar x i (Diam r f) = Diam r (instanceFreeVar x i f)


instance InstanceFreeVar (Formula n p r v) v n f g
      => InstanceFreeVar (Formula n p r v) v n (Box f) (Box g) where
    instanceFreeVar x i (Box r f) = Box r (instanceFreeVar x i f)

instance Eq v => InstanceFreeVar (Formula n p r v) v n Disj Disj where
    instanceFreeVar x i (Disj fs) = Disj $ map (instanceFreeVar x i . Opaque) fs

instance Eq v => InstanceFreeVar (Formula n p r v) v n Conj Conj where
    instanceFreeVar x i (Conj fs) = Conj $ map (instanceFreeVar x i . Opaque) fs


instance Eq v => InstanceFreeVar (Formula n p r v) v n Opaque Opaque where
    instanceFreeVar x i (Opaque f@Top)       = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@Nom{})     = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@Prop{})    = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@SVar{})    = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@NegTop{})  = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@NegNom{})  = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@NegProp{}) = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@NegSVar{}) = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@Disj{})    = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque f@Conj{})    = Opaque (instanceFreeVar x i f)
    instanceFreeVar x i (Opaque (Diam r f))  = Opaque (instanceFreeVar x i
                                                            (Diam r $ Opaque f))
    instanceFreeVar x i (Opaque (Box  r f))  = Opaque (instanceFreeVar x i
                                                            (Box  r $ Opaque f))
    instanceFreeVar x i (Opaque (At  j f))   = Opaque (instanceFreeVar x i
                                                            (At   j $ Opaque f))
    instanceFreeVar x i (Opaque (Atv y f))   = Opaque (instanceFreeVar x i
                                                            (Atv  y $ Opaque f))
    instanceFreeVar x i (Opaque (Down y f))  = Opaque (instanceFreeVar x i
                                                            (Down y $ Opaque f))
    instanceFreeVar x i (Opaque f@Opaque{})  = Opaque (instanceFreeVar x i f)


---------------------------------------
-- QuickCheck stuff                  --
---------------------------------------

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v, Eq v)
      => Arbitrary (Formula n p r v Opaque) where
    arbitrary   = do f <- arbitrary
                     let sentence = foldr F.Down f (F.freeVars f)
                     return (subf $ nnfAtFormula undefined
                                                 (removeUniversals sentence))
    --
    coarbitrary = coarbitrary . unNNF

removeUniversals :: F.Formula n p r v -> F.Formula n p r v
removeUniversals (F.A f) = removeUniversals f
removeUniversals (F.E f) = removeUniversals f
removeUniversals (F.D f) = removeUniversals f
removeUniversals (F.B f) = removeUniversals f
removeUniversals f       = F.composeMap id removeUniversals f

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v)
      => Arbitrary (Formula n p r v Top) where
    arbitrary   = return Top
    coarbitrary = const $ coarbitrary ()

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v)
      => Arbitrary (Formula n p r v Prop) where
    arbitrary = liftM Prop arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v)
      => Arbitrary (Formula n p r v Nom) where
    arbitrary = liftM Nom arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v)
      => Arbitrary (Formula n p r v SVar) where
    arbitrary = liftM SVar arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v)
      => Arbitrary (Formula n p r v (Neg Prop)) where
    arbitrary = liftM NegProp arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v)
      => Arbitrary (Formula n p r v (Neg Nom)) where
    arbitrary = liftM NegNom arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v)
      => Arbitrary (Formula n p r v (Neg SVar)) where
    arbitrary = liftM NegSVar arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v,
          Arbitrary (Formula n p r v f))
      => Arbitrary (Formula n p r v (At Nom f)) where
    arbitrary   = do f <- arbitrary
                     i <- arbitrary
                     return $ At i f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v,
          Arbitrary (Formula n p r v f))
      => Arbitrary (Formula n p r v (Down f)) where
    arbitrary   = do f <- arbitrary
                     x <- arbitrary
                     return $ Down x f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v,
          Arbitrary (Formula n p r v f))
      => Arbitrary (Formula n p r v (Diam f)) where
    arbitrary   = do f <- arbitrary
                     r <- arbitrary
                     return $ Diam r f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v,
          Arbitrary (Formula n p r v f))
      => Arbitrary (Formula n p r v (Box f)) where
    arbitrary   = do f <- arbitrary
                     r <- arbitrary
                     return $ Box r f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v, Eq v)
      => Arbitrary (Formula n p r v Disj) where
    arbitrary   = do (f,fs) <- arbitrary
                     return $ Disj (f:fs :: [Formula n p r v Opaque])
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary v, Eq v)
      => Arbitrary (Formula n p r v Conj) where
    arbitrary   = do (f,fs) <- arbitrary
                     return $ Conj (f:fs :: [Formula n p r v Opaque])
    --
    coarbitrary = coarbitrary . unNNF


metap_read_NNF :: (Show      (Formula n p r v f),
                   Read      (Formula n p r v f),
                   Eq        (Formula n p r v f),
                   Arbitrary (Formula n p r v f))
                => Formula n p r v f -> Bool
metap_read_NNF f = f == (read . show $ f)

metap_read_Opaque :: (Show      (Formula n p r v Opaque),
                      Read      (Formula n p r v Opaque),
                      Eq        (Formula n p r v Opaque),
                      Arbitrary (Formula n p r v Opaque))
                   => Formula n p r v Opaque -> Bool
metap_read_Opaque = metap_read_NNF

metap_read_AtNomOpaque :: (Show      (Formula n p r v (At Nom Opaque)),
                           Read      (Formula n p r v (At Nom Opaque)),
                           Eq        (Formula n p r v (At Nom Opaque)),
                           Arbitrary (Formula n p r v (At Nom Opaque)))
                        => Formula n p r v (At Nom Opaque) -> Bool
metap_read_AtNomOpaque = metap_read_NNF

type TestFormula f = Formula NomSymbol PropSymbol RelSymbol StateVar f

prop_read_Opaque :: TestFormula Opaque -> Bool
prop_read_Opaque = metap_read_Opaque

prop_read_AtNomOpaque :: TestFormula (At Nom Opaque) -> Bool
prop_read_AtNomOpaque = metap_read_AtNomOpaque

prop_mapSig :: (NomSymbol -> NomSymbol)
            -> (PropSymbol -> PropSymbol)
            -> (RelSymbol -> RelSymbol)
            -> (StateVar -> StateVar)
            -> TestFormula (At Nom Opaque)
            -> Bool
prop_mapSig fn fp fr fv f = (unNNF . mapSig fn fp fr fv $ f) ==
                            (F.mapSig fn fp fr fv . unNNF $ f)

prop_replaceNom :: NomSymbol -> NomSymbol -> TestFormula (At Nom Opaque) -> Bool
prop_replaceNom i j f = replaceNom i j f == mapSig (repl i j) id id id f
    where repl a b c = if c == a then b else c

unit_tests :: UnitTest
unit_tests = [
    ("read/show - F Opaque",          runTest prop_read_Opaque),
    ("read/show - F (At Nom Opaque)", runTest prop_read_AtNomOpaque),
    ("mapSig works",                  runTest prop_mapSig),
    ("replaceNom/mapSig",             runTest prop_replaceNom)
  ]

{-# OPTIONS_GHC -fno-warn-incomplete-patterns #-}
module HyLo.Formula.NNF(
    module HyLo.Formula.NNF.TypeLevel,
    --
    NNF(..), Atom(..), Negation(..),
    HasSubformula(..), HasSubformulas(..),
    HasLabel(..), ModalOp(..), boundVar,
    Flatten(..), OnSubf(..),
    mapSig, replaceNom, instanceFreeVar,
    showDebug,
    Formula(..),
    opaque, nnfAtFormula,
    --
    metap_read_Opaque, metap_read_AtNomOpaque,
    unit_tests )

where

import Test.QuickCheck
import HyLo.Test       ( UnitTest, runTest )
import Control.Monad   ( liftM )

import Text.Show.Functions ()

import Text.Read ( Read(..) )

import HyLo.Signature        ( HasSignature(..) )
import HyLo.Signature.Simple ( PropSymbol, NomSymbol, RelSymbol )

import qualified HyLo.Formula as F

import HyLo.Formula.NNF.TypeLevel


class NNF a n p r | a -> n, a -> p, a -> r where
    unNNF :: a -> F.Formula n p r

data Formula n p r f where
    Top     :: Formula n p r Top
    NegTop  :: Formula n p r (Neg Top)
    --
    Nom     :: n -> Formula n p r Nom
    Prop    :: p -> Formula n p r Prop
    --
    NegNom  :: n -> Formula n p r (Neg Nom)
    NegProp :: p -> Formula n p r (Neg Prop)
    --
    Disj    :: [Formula n p r f] -> Formula n p r Disj
    Conj    :: [Formula n p r f] -> Formula n p r Conj
    --
    Diam    :: r -> Formula n p r f -> Formula n p r (Diam f)
    Box     :: r -> Formula n p r f -> Formula n p r (Box f)
    --
    At      :: n -> Formula n p r f -> Formula n p r (At f)
    --
    Down    :: n -> Formula n p r f -> Formula n p r (Down f)
    --
    Opaque  :: Formula n p r f -> Formula n p r Opaque
    -- --------------
    -- IMPORTANT: As an invariant, Opaque (Opaque _) is an invalid term
    -- --------------

instance (Eq n, Eq p, Eq r) => Eq (Formula n p r f) where
    f1 == f2 = unNNF f1 == unNNF f2

instance (Ord n, Ord p, Ord r) => Ord (Formula n p r f) where
    compare f1 f2 = compare (unNNF f1) (unNNF f2)

instance (Show n, Show p, Show r) => Show (Formula n p r f) where
    show = show . unNNF

instance Specializable (Formula n p r) where
  specialize f@(At _  Top)                = AtTop     f
  specialize f@(At _ (Prop _))            = AtProp    f
  specialize f@(At _ (Nom _))             = AtNom     f
  --
  specialize f@(At _  NegTop)             = AtNegTop  f
  specialize f@(At _ (NegProp _))         = AtNegProp f
  specialize f@(At _ (NegNom _))          = AtNegNom  f
  --
  specialize f@(At _ (Disj _))            = AtDisj    f
  specialize f@(At _ (Conj _))            = AtConj    f
  --
  specialize f@(At _ (Diam _ (Nom _)))    = AtDiamNom f
  specialize   (At i (Diam r (Opaque f))) = specialize (At i (Diam r f))
  specialize   (At i (Diam r f))          = AtDiamF    (At i (Diam r (Opaque f)))
  specialize   (At i (Box r f))           = AtBoxF     (At i (Box r (opaque f)))
  --
  specialize   (At i (Down x f))          = AtDownF    (At i (Down x (opaque f)))
  --
  specialize   (At i (Opaque f))          = specialize (At i f)
  specialize   (At _ f@(At _ _))          = specialize f
  specialize f                            = error $ "NNF.specialize: " ++ showDebug f


data P = P deriving (Show, Read)
data N = N deriving (Show, Read)
data R = R deriving (Show, Read)

showDebug :: Formula n p r f -> String
showDebug = showDebugF . unNNF

showDebugF :: F.Formula n p r -> String
showDebugF = show . F.mapSig (const N) (const P) (const R)

instance (Read n, Read p, Read r) => Read (Formula n p r Opaque) where
    readPrec = unsafeFromF =<< readPrec

instance (Read n, Read p, Read r) => Read (Formula n p r (At Opaque)) where
    readPrec = asAtOpaque =<< readPrec
        where asAtOpaque :: Monad m
                         => Formula n p r Opaque
                         -> m (Formula n p r (At Opaque))
              asAtOpaque (Opaque f@(At _ _)) = return $ onSubf opaque f
              asAtOpaque  _                  = fail "Not an at-formula"


instance (Read n, Read p, Read r) => Read (Formula n p r (At Nom)) where
    readPrec = asAtNom =<< readPrec
        where asAtNom :: Monad m
                      => Formula n p r Opaque
                      -> m (Formula n p r (At Nom))
              asAtNom (Opaque f@(At _ Nom{})) = return f
              asAtNom _                       = fail "Not an equality"

instance (Read n, Read p, Read r) => Read (Formula n p r (At Prop)) where
    readPrec = asAtNom =<< readPrec
        where asAtNom :: Monad m
                      => Formula n p r Opaque
                      -> m (Formula n p r (At Prop))
              asAtNom (Opaque f@(At _ Prop{})) = return f
              asAtNom _                        = fail "Not an at-prop"

instance (Read n, Read p, Read r) => Read (Formula n p r (At (Diam Nom))) where
    readPrec = asAtNom =<< readPrec
        where asAtNom :: Monad m
                      => Formula n p r Opaque
                      -> m (Formula n p r (At (Diam Nom)))
              asAtNom (Opaque f@(At _ (Diam _ Nom{}))) = return f
              asAtNom _                                = fail "Not a relation"


instance NNF (Formula n p r f) n p r where
    unNNF  Top        = F.Top
    unNNF  NegTop     = F.Neg F.Top
    unNNF (Prop p)    = F.Prop p
    unNNF (NegProp p) = F.Neg $ F.Prop p
    unNNF (Nom n)     = F.Nom n
    unNNF (NegNom n)  = F.Neg $ F.Nom n
    unNNF (Disj [f])  = unNNF f
    unNNF (Disj fs)   = foldr1 (F.:|:) $ map unNNF fs
    unNNF (Conj [f])  = unNNF f
    unNNF (Conj fs)   = foldr1 (F.:&:) $ map unNNF fs
    unNNF (Diam r f)  = F.Diam r (unNNF f)
    unNNF (Box  r f)  = F.Box  r (unNNF f)
    unNNF (At n f)    = F.At n (unNNF f)
    unNNF (Down x f)  = F.Down x (unNNF f)
    unNNF (Opaque f)  = unNNF f

instance (Ord n, Ord p, Ord r) => HasSignature (Formula n p r f) n p r where
    getSignature = getSignature . unNNF

opaque :: Formula n p r f -> Formula n p r Opaque
opaque o_f@(Opaque _) = o_f
opaque f              = Opaque f

maybeAddPrefix :: n -> Formula n p r Opaque -> Formula n p r (At Opaque)
maybeAddPrefix _ (Opaque (At n f)) = At n (opaque f)
maybeAddPrefix i  opaque_f         = At i  opaque_f

nnfAtFormula :: n -> F.Formula n p r -> Formula n p r (At Opaque)
nnfAtFormula n = maybeAddPrefix n . get . unsafeFromF . F.nnf
    where get = maybe (error $ "nnfAtFormula: Unexpected formula") id


unsafeFromF :: Monad m => F.Formula n p r -> m (Formula n p r Opaque)
unsafeFromF          F.Top       = return $ Opaque Top
unsafeFromF   (F.Neg F.Top)      = return $ Opaque NegTop
unsafeFromF          F.Bot       = return $ Opaque NegTop
unsafeFromF   (F.Neg F.Bot)      = return $ Opaque Top
unsafeFromF          (F.Prop p)  = return $ Opaque (Prop p)
unsafeFromF   (F.Neg (F.Prop p)) = return $ Opaque (NegProp p)
unsafeFromF          (F.Nom n)   = return $ Opaque (Nom n)
unsafeFromF   (F.Neg (F.Nom n))  = return $ Opaque (NegNom n)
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
unsafeFromF   (F.Down x f)       = do op <- unsafeFromF f
                                      case op of
                                        Opaque f' -> return $ Opaque (Down x f')
unsafeFromF f                    = fail $ "unsafeFromF: Unexpected formula: " ++
                                          showDebugF f

listifyD :: F.Formula n p r -> [F.Formula n p r]
listifyD (f1 F.:|: f2) = listifyD f1 ++ listifyD f2
listifyD f             = [f]

listifyC :: F.Formula n p r -> [F.Formula n p r]
listifyC (f1 F.:&: f2) = listifyC f1 ++ listifyC f2
listifyC f             = [f]


class HasLabel a nom | a -> nom where
    label :: a -> nom

instance HasLabel (Formula n p r (At f)) (Formula n p r Nom) where
    label (At n _) = Nom n


boundVar :: Formula n p r (Down f) -> n
boundVar (Down x _) = x

class Replace a b f_a f_b => OnSubf f a b f_a f_b where
    onSubf :: (f a -> f b) -> f f_a -> f f_b

instance Negation (Formula n p r) b (Neg b)
      => OnSubf (Formula n p r) a b (Neg a) (Neg b) where
    onSubf fun  NegTop     = neg . fun $ Top
    onSubf fun (NegNom i)  = neg . fun $ Nom  i
    onSubf fun (NegProp p) = neg . fun $ Prop p

instance OnSubf (Formula n p r) a b (Diam a) (Diam b) where
    onSubf fun (Diam r f) = Diam r (fun f)

instance OnSubf (Formula n p r) a b (Box a) (Box b) where
    onSubf fun (Box r f) = Box r (fun f)

instance OnSubf (Formula n p r) a b (At a) (At b) where
    onSubf fun (At  i f) = At  i (fun f)

instance OnSubf (Formula n p r) a b (Down a) (Down b) where
    onSubf fun (Down x f) = Down x (fun f)


class HasSubformula f a b | a -> b where
    subf :: f a -> f b


instance HasSubformula (Formula n p r) (Neg f) f where
    subf NegTop     = Top
    subf (NegProp p) = Prop p
    subf (NegNom  n) = Nom n

instance HasSubformula (Formula n p r) (Diam f) f where
    subf (Diam _ f) = f

instance HasSubformula (Formula n p r) (Box f) f where
    subf (Box _ f) = f

instance HasSubformula (Formula n p r) (At f) f where
    subf (At  _ f) = f

instance HasSubformula (Formula n p r) (Down f) f where
    subf (Down _ f) = f

class HasSubformulas f a where
    subfs :: f a -> [f Opaque]

instance HasSubformulas (Formula n p r) Conj where
    subfs (Conj fs) = map opaque fs

instance HasSubformulas (Formula n p r) Disj where
    subfs (Disj fs) = map opaque fs


class Flatten f flattened | f -> flattened where
    flatten :: f -> flattened

instance Flatten (Formula n p r (At Nom)) (n, n) where
    flatten (At i (Nom j)) = (i,j)

instance Flatten (Formula n p r (At (Neg Nom))) (n, n) where
    flatten (At i (NegNom j)) = (i,j)

instance Flatten (Formula n p r (At Prop)) (n, p) where
    flatten (At i (Prop p)) = (i, p)

instance Flatten (Formula n p r (At (Neg Prop))) (n, p) where
    flatten (At i (NegProp p)) = (i, p)

instance Flatten (Formula n p r (At (Diam Nom))) (n, r, n) where
    flatten (At i (Diam r (Nom j))) = (i, r, j)


class ModalOp a mod | a -> mod where
    relSym :: a -> mod

instance ModalOp (Formula n p r (Diam f)) r where
    relSym (Diam r _) = r

instance ModalOp (Formula n p r (Box f)) r  where
    relSym (Box r _) = r


class Atom a b | a -> b where
    symbol     :: a -> b
    fromSymbol :: b -> a

instance Atom (Formula n p r Top) () where
    symbol Top = ()
    fromSymbol = const Top

instance Atom (Formula n p r Prop) p where
    symbol (Prop p) = p
    fromSymbol      = Prop

instance Atom (Formula n p r Nom) n where
    symbol (Nom n) = n
    fromSymbol     = Nom


class Negation f a b | a -> b, b -> a where
    neg :: f a -> f b

instance Negation (Formula n p r) Top (Neg Top) where
    neg Top = NegTop

instance Negation (Formula n p r) (Neg Top) Top where
    neg NegTop = Top

instance Negation (Formula n p r) Nom (Neg Nom) where
    neg (Nom i) = NegNom i

instance Negation (Formula n p r) (Neg Nom) Nom where
    neg (NegNom i) = Nom i

instance Negation (Formula n p r) Prop (Neg Prop) where
    neg (Prop p) = NegProp p

instance Negation (Formula n p r) (Neg Prop) Prop where
    neg (NegProp p) = Prop p

instance Negation (Formula n p r) a b
      => Negation (Formula n p r) (Diam a) (Box b) where
    neg (Diam r f) = Box r (neg f)

instance Negation (Formula n p r) a b
      => Negation (Formula n p r) (Box a) (Diam b) where
    neg (Box r f) = Diam r (neg f)

instance Negation (Formula n p r) a b => Negation (Formula n p r) (At a) (At b) 
  where
    neg (At  i f) = At  i (neg f)

instance Negation (Formula n p r) a b
      => Negation (Formula n p r) (Down a) (Down b) where
    neg (Down x f) = Down x (neg f)

instance Negation (Formula n p r) Opaque Opaque where
    neg (Opaque   Top)        = Opaque NegTop
    neg (Opaque  (Nom  i))    = Opaque $ NegNom i
    neg (Opaque  (Prop p))    = Opaque $ NegProp p
    neg (Opaque   NegTop)     = Opaque $ Top
    neg (Opaque  (NegNom  i)) = Opaque $ Nom i
    neg (Opaque  (NegProp p)) = Opaque $ Prop p
    neg (Opaque  (Disj fs))   = Opaque . Conj $ map (neg . opaque) fs
    neg (Opaque  (Conj fs))   = Opaque . Disj $ map (neg . opaque) fs
    neg (Opaque  (Diam r f))  = Opaque $ Box  r (neg . opaque $ f)
    neg (Opaque  (Box  r f))  = Opaque $ Diam r (neg . opaque $ f)
    neg (Opaque  (At   i f))  = Opaque $ At   i (neg . opaque $ f)
    neg (Opaque  (Down x f))  = Opaque $ Down x (neg . opaque $ f)
    neg (Opaque  Opaque{})    = error "neg: opaque-opaque!"


mapSig :: (n -> n')
       -> (p -> p')
       -> (r -> r')
       -> Formula n  p  r  f
       -> Formula n' p' r' f
mapSig _  _  _  Top         = Top
mapSig _  _  _  NegTop      = NegTop
--
mapSig fn _  _  (Nom  i)    = Nom  (fn i)
mapSig _  fp _  (Prop p)    = Prop (fp p)
--
mapSig fn _  _  (NegNom  i) = NegNom  (fn i)
mapSig _  fp _  (NegProp p) = NegProp (fp p)
--
mapSig fn fp fr (Disj fs)   = Disj (map (mapSig fn fp fr) fs)
mapSig fn fp fr (Conj fs)   = Conj (map (mapSig fn fp fr) fs)
--
mapSig fn fp fr (Diam r f)  = Diam (fr r) (mapSig fn fp fr f)
mapSig fn fp fr (Box  r f)  = Box  (fr r) (mapSig fn fp fr f)
--
mapSig fn fp fr (At i f)    = At  (fn i) (mapSig fn fp fr f)
--
mapSig fn fp fr (Down x f)  = Down (fn x) (mapSig fn fp fr f)
--
mapSig fn fp fr (Opaque f)  = Opaque (mapSig fn fp fr f)

replaceNom :: Eq n => n -> n -> Formula n p r f -> Formula n p r f
replaceNom i i' f@(Nom j)    = if i == j then Nom i' else f
replaceNom i i' f@(NegNom j) = if i == j then NegNom i' else f
replaceNom i i' (At  j f)    = if i == j
                                 then At i' (replaceNom i i' f)
                                 else At j  (replaceNom i i' f)
replaceNom i i' (Disj fs)    = Disj [replaceNom i i' f | f <- fs]
replaceNom i i' (Conj fs)    = Conj [replaceNom i i' f | f <- fs]
replaceNom i i' (Diam r f)   = Diam r (replaceNom i i' f)
replaceNom i i' (Box  r f)   = Box r (replaceNom i i' f)
replaceNom i i' (Down x f)   = if x == i
                                 then Down i' (replaceNom i i' f)
                                 else Down x  (replaceNom i i' f)
replaceNom i i' (Opaque f)   = Opaque (replaceNom i i' f)
replaceNom _ _   f           = f

instanceFreeVar :: Eq n => n -> n -> Formula n p r f -> Formula n p r f
instanceFreeVar i i' f@(Nom j)    = if i == j then Nom i' else f
instanceFreeVar i i' f@(NegNom j) = if i == j then NegNom i' else f
instanceFreeVar i i' (At  j f)    = if i == j
                                      then At i' (instanceFreeVar i i' f)
                                      else At j  (instanceFreeVar i i' f)
instanceFreeVar i i' (Disj fs)    = Disj [instanceFreeVar i i' f | f <- fs]
instanceFreeVar i i' (Conj fs)    = Conj [instanceFreeVar i i' f | f <- fs]
instanceFreeVar i i' (Diam r f)   = Diam r (instanceFreeVar i i' f)
instanceFreeVar i i' (Box  r f)   = Box r (instanceFreeVar i i' f)
instanceFreeVar i i' f@(Down x g) = if x == i
                                      then f
                                      else Down x (instanceFreeVar i i' g)
instanceFreeVar i i' (Opaque f)   = Opaque (instanceFreeVar i i' f)
instanceFreeVar _ _   f           = f


---------------------------------------
-- QuickCheck stuff                  --
---------------------------------------

instance (Arbitrary n, Arbitrary p, Arbitrary r, Eq n)
      => Arbitrary (Formula n p r Opaque) where
    arbitrary   = do f <- arbitrary
                     let sentence = foldr F.Down f (F.freeVars f)
                     return (subf $ nnfAtFormula undefined
                                                 (removeUniversals sentence))
    --
    coarbitrary = coarbitrary . unNNF

removeUniversals :: F.Formula n p r -> F.Formula n p r
removeUniversals (F.A f) = removeUniversals f
removeUniversals (F.E f) = removeUniversals f
removeUniversals (F.D f) = removeUniversals f
removeUniversals (F.B f) = removeUniversals f
removeUniversals f       = F.composeMap id removeUniversals f

instance (Arbitrary n,Arbitrary p,Arbitrary r) => Arbitrary (Formula n p r Top) 
  where
    arbitrary   = return Top
    coarbitrary = const $ coarbitrary ()

instance (Arbitrary n,Arbitrary p,Arbitrary r) => Arbitrary (Formula n p r Prop)  where
    arbitrary = liftM Prop arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n,Arbitrary p,Arbitrary r) => Arbitrary (Formula n p r Nom) 
  where
    arbitrary = liftM Nom arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r)
      => Arbitrary (Formula n p r (Neg Prop)) where
    arbitrary = liftM NegProp arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r)
      => Arbitrary (Formula n p r (Neg Nom)) where
    arbitrary = liftM NegNom arbitrary
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary (Formula n p r f))
      => Arbitrary (Formula n p r (At f)) where
    arbitrary   = do f <- arbitrary
                     i <- arbitrary
                     return $ At i f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary (Formula n p r f))
      => Arbitrary (Formula n p r (Down f)) where
    arbitrary   = do f <- arbitrary
                     x <- arbitrary
                     return $ Down x f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary (Formula n p r f))
      => Arbitrary (Formula n p r (Diam f)) where
    arbitrary   = do f <- arbitrary
                     r <- arbitrary
                     return $ Diam r f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Arbitrary (Formula n p r f))
      => Arbitrary (Formula n p r (Box f)) where
    arbitrary   = do f <- arbitrary
                     r <- arbitrary
                     return $ Box r f
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Eq n)
      => Arbitrary (Formula n p r Disj) where
    arbitrary   = do (f,fs) <- arbitrary
                     return $ Disj (f:fs :: [Formula n p r Opaque])
    --
    coarbitrary = coarbitrary . unNNF

instance (Arbitrary n, Arbitrary p, Arbitrary r, Eq n)
      => Arbitrary (Formula n p r Conj) where
    arbitrary   = do (f,fs) <- arbitrary
                     return $ Conj (f:fs :: [Formula n p r Opaque])
    --
    coarbitrary = coarbitrary . unNNF


metap_read_NNF :: (Show      (Formula n p r f),
                   Read      (Formula n p r f),
                   Eq        (Formula n p r f),
                   Arbitrary (Formula n p r f))
                => Formula n p r f -> Bool
metap_read_NNF f = f == (read . show $ f)

metap_read_Opaque :: (Show      (Formula n p r Opaque),
                      Read      (Formula n p r Opaque),
                      Eq        (Formula n p r Opaque),
                      Arbitrary (Formula n p r Opaque))
                   => Formula n p r Opaque -> Bool
metap_read_Opaque = metap_read_NNF

metap_read_AtNomOpaque :: (Show      (Formula n p r (At Opaque)),
                           Read      (Formula n p r (At Opaque)),
                           Eq        (Formula n p r (At Opaque)),
                           Arbitrary (Formula n p r (At Opaque)))
                        => Formula n p r (At Opaque) -> Bool
metap_read_AtNomOpaque = metap_read_NNF

type TestFormula f = Formula NomSymbol PropSymbol RelSymbol f

prop_read_Opaque :: TestFormula Opaque -> Bool
prop_read_Opaque = metap_read_Opaque

prop_read_AtNomOpaque :: TestFormula (At Opaque) -> Bool
prop_read_AtNomOpaque = metap_read_AtNomOpaque

prop_mapSig :: (NomSymbol -> NomSymbol)
            -> (PropSymbol -> PropSymbol)
            -> (RelSymbol -> RelSymbol)
            -> TestFormula (At Opaque)
            -> Bool
prop_mapSig fn fp fr f = (unNNF . mapSig fn fp fr $ f) ==
                            (F.mapSig fn fp fr . unNNF $ f)

prop_replaceNom :: NomSymbol -> NomSymbol -> TestFormula Opaque -> Bool
prop_replaceNom i j f = replaceNom i j f == mapSig (repl i j) id id f
    where repl a b c = if c == a then b else c

prop_instFreeVarSameBnds :: NomSymbol -> NomSymbol -> TestFormula Opaque -> Bool
prop_instFreeVarSameBnds  x i f = boundVars f == boundVars f'
    where f' = instanceFreeVar x i f
          boundVars = F.boundVars . unNNF

prop_instFreeVarRepl :: NomSymbol -> NomSymbol -> TestFormula Opaque -> Property
prop_instFreeVarRepl x i f = (null . F.boundVars $ unNNF f) ==>
                              instanceFreeVar x i f == replaceNom x i f

prop_spec_rel_opaque :: TestFormula (At (Diam Nom)) -> Bool
prop_spec_rel_opaque f = case specialize (onSubf (onSubf opaque) f) of
                             AtDiamNom f' -> f == f'
                             _            -> False

unit_tests :: UnitTest
unit_tests = [
    ("read/show - F Opaque",       runTest prop_read_Opaque),
    ("read/show - F (At Opaque)",  runTest prop_read_AtNomOpaque),
    ("mapSig works",               runTest prop_mapSig),
    ("replaceNom/mapSig",          runTest prop_replaceNom),
    ("instanceFreeVar/bound vars", runTest prop_instFreeVarSameBnds),
    ("instanceFreeVar/replaceNom", runTest prop_instFreeVarRepl),
    ("specialize - Rel Opaque",    runTest prop_spec_rel_opaque)
  ]

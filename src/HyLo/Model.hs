{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLo.Model ( Model, worlds, succs, valP, valN,
                    model, equiv,
                    Valuation, newVal, (!!), (??),
                    ModelsRel(..),
                    --
                    unit_tests
)

where

import Prelude hiding ( (!!) )

import Test.QuickCheck ( Arbitrary(..), Gen, Property, elements, forAll )
import HyLo.Test       ( UnitTest, runTest )
import Control.Monad   ( liftM, liftM2 )

import Data.Maybe ( fromMaybe )

import Data.Foldable ( Foldable, toList )

import Data.Map ( Map )
import qualified Data.Map as Map

import Data.Map.Arbitrary()

import Data.Set ( Set )
import qualified Data.Set as Set

import Text.Read ( Read(..) )
import Text.ParserCombinators.ReadPrec ( lift )
import Text.ParserCombinators.ReadP ( string )

import HyLo.Signature ( Signature, HasSignature(..),
                        nomSymbols, propSymbols, relSymbols )

import HyLo.Signature.Simple ( NomSymbol, PropSymbol, RelSymbol, StateVar )

import HyLo.Formula ( Formula(..) )
import qualified HyLo.Formula as F

import HyLo.Formula.NNF ( At, Nom )
import qualified HyLo.Formula.NNF as NNF

data Model w n p r = Model{worlds :: Set w,
                           succs  :: r -> w -> Set w,
                           valP   :: p -> Set w,
                           valN   :: n -> w,
                           sig     :: Signature n p r}

instance HasSignature (Model w n p r) n p r where
    getSignature = sig


{- equiv defines an equivalence realtion among models. it is weaker than
   equality: two equivalent models can give rise to non-equivalent ones
   when the signature is expanded -}
equiv :: (Eq w, Eq n, Eq p, Eq r) => Model w n p r -> Model w n p r -> Bool
m1 `equiv` m2 = worlds m1 == worlds m2
            &&     sig m1 == sig m2
            && and [   valN m1 i == valN m2 i    | i <- toList (nomSymbols  s)]
            && and [   valP m1 p == valP m2 p    | p <- toList (propSymbols s)]
            && and [succs m1 r w == succs m2 r w | r <- toList (relSymbols  s),
                                                   w <- toList (worlds m1)]
    where s = sig m1

instance (Show w, Show n, Show p, Show r) => Show (Model w n p r) where
    showsPrec _ m = showString "Model{\n" .
                    showString " worlds = " . shows (worlds m) . showSep .
                    showString " succs  = " . shows mkRels     . showSep .
                    showString " valP   = " . shows mkProps    . showSep .
                    showString " valN   = " . shows mkNoms     . showSep .
                    showString " sig    = " . shows (sig m)    . showChar '}'
        where mkRels  = [   (w, r, w') | r  <- toList (relSymbols $ sig m),
                                         w  <- toList (worlds m),
                                         w' <- toList (succs m r w)]
              mkProps = [(p, valP m p) | p  <- toList (propSymbols $ sig m)]
              mkNoms  = [(i, valN m i) | i  <- toList (nomSymbols  $ sig m)]
              --
              showSep = showString ",\n"


instance (Read w, Read n, Read p, Read r, Ord w, Ord n, Ord p, Ord r)
      => Read (Model w n p r) where
    readPrec = do s "Model{\n"
                  s " worlds = "; ws <- readPrec; fsep
                  s " succs  = "; rs <- readPrec; fsep
                  s " valP   = "; ps <- readPrec; fsep
                  s " valN   = "; ns <- readPrec; fsep
                  s " sig    = "; si <- readPrec; s "}"
                  return $ model ws
                                 (rs :: [(w,r,w)])
                                 (Map.fromList ps :: Map p (Set w))
                                 (Map.fromList ns :: Map n w, Set.findMin ws)
                                 si
        where s = lift . string
              fsep = s ",\n"

model :: (RelRepr rs r w, ValRepr ps p w, ValNomRepr ns n w)
      => Set w -> rs -> ps -> ns -> Signature n p r -> Model w n p r
model ws rs ps ns s = Model ws (asSuccs rs) (asVal ps) (asValN ns) s

data Valuation v w = Valuation (Map v w) w deriving ( Show )

newVal :: a -> Valuation var a
newVal = Valuation Map.empty

(!!) :: Ord v => Valuation v w-> v -> w
(Valuation v def) !! x = Map.findWithDefault def x v

(??) :: Ord v => Valuation v w -> (v, w) -> Valuation v w
(Valuation v def) ?? (x,a) = Valuation (Map.insert x a v) def


class ModelsRel m f n p r v | m -> n, m -> p, m -> r, m -> v,
                              f -> n, f -> p, f -> r, f -> v where
    (|=) :: m -> f -> Bool

(|/=) :: ModelsRel m f n p r v => m -> f -> Bool
m |/= f = not (m |= f)

instance (Ord w, Ord n, Ord p, Ord r, Ord v)
      => ModelsRel (Model w n p r, Valuation v w, w)
                   (F.Formula n p r v)
                   n p r v where
    (m,_,w) |= _ | not (w `Set.member` worlds m) = False
    --
    (_,_,_) |= Top          = True
    (_,_,_) |= Bot          = False
    --
    (m,_,w) |= (Prop p)     = w `Set.member` (valP m p)
    (m,_,w) |= (Nom  n)     = w == (valN m n)
    (_,g,w) |= (SVar x)     = w == g !! x
    --
    (m,g,w) |= (Neg f)      = (m,g,w) |/= f
    --
    (m,g,w) |= (f1  :&: f2) = (m,g,w) |= f1  &&  (m,g,w) |= f2
    (m,g,w) |= (f1  :|: f2) = (m,g,w) |= f1  ||  (m,g,w) |= f2
    --
    (m,g,w) |= (f1 :-->:f2) = (m,g,w) |= (Neg f1 :|: f2)
    (m,g,w) |= (f1:<-->:f2) = (m,g,w) |= f1 == (m,g,w) |= f2
    --
    (m,g,w) |= (Diam r f)   = or  [(m,g,w') |= f | w' <- toList (succs m r w)]
    (m,g,w) |= (Box  r f)   = and [(m,g,w') |= f | w' <- toList (succs m r w)]
    --
    (m,g,_) |= (At  n f)    = (m,g,valN m n) |= f
    (m,g,_) |= (Atv x f)    = (m,g,g !! x)   |= f
    --
    (m,g,_) |= (E f)        = or  [(m,g,w') |= f | w' <- toList (worlds m)]
    (m,g,_) |= (A f)        = and [(m,g,w') |= f | w' <- toList (worlds m)]
    --
    (m,g,w) |= (Down x f)   = (m,g ?? (x,w),w) |= f

instance (Ord w, Ord n, Ord p, Ord r, Ord v)
      => ModelsRel (Model w n p r, Valuation v w, w)
                   (NNF.Formula n p r v f)
                   n p r v where
    (m,g,w) |= f = (m,g,w) |= NNF.unNNF f

instance (Ord w, Ord n, Ord p, Ord r, Ord v)
      => ModelsRel (Model w n p r, Valuation v w)
                   (NNF.Formula n p r v (At Nom f))
                   n p r v where
    (m,g) |= f = (m,g,valN m i) |= NNF.subf f
          where i = NNF.symbol . NNF.label $ f


class RelRepr a r w | a -> r, a -> w where
    asSuccs :: a -> (r -> w -> Set w)

instance RelRepr (r -> w -> Set w) r w where
    asSuccs = id

instance Ord w => RelRepr (r -> w -> [w]) r w where
    asSuccs s = \r w -> Set.fromList (s r w)

instance (Ord r, Ord w) => RelRepr (Map r (Map w (Set w))) r w where
    asSuccs rs = \r w -> fromMaybe Set.empty $
                           do ws <- Map.lookup r rs
                              Map.lookup w ws

instance (Ord r, Ord w, Foldable t) => RelRepr (Map r (t (w,w))) r w where
    asSuccs = asSuccs . fmap mapRep

instance (Ord r, Ord w) => RelRepr [(w,r,w)] r w where
    asSuccs = asSuccs . fmap mapRep . mapRep . map f
        where f (w,r,w') = (r,(w,w'))

instance (Ord r, Ord w) => RelRepr (Set (w,r,w)) r w where
    asSuccs = asSuccs . toList



class ValRepr a p w | a -> p, a -> w where
    asVal :: a -> (p -> Set w)

instance ValRepr (p -> Set w) p w where
    asVal = id

instance Ord w => ValRepr (p -> [w]) p w where
    asVal v = Set.fromList . v

instance (Ord w, Ord p) => ValRepr (Map p (Set w)) p w where
    asVal v = \p -> fromMaybe Set.empty $ Map.lookup p v

instance (Ord w, Ord p) => ValRepr (Map p [w]) p w where
    asVal = asVal . fmap Set.fromList

instance (Ord w, Ord p, Foldable t) => ValRepr (t (p,w)) p w where
    asVal = asVal . mapRep


class ValNomRepr a n w | a -> n, a -> w where
    asValN :: a -> (n -> w)

instance ValNomRepr (n -> w) n w where
    asValN = id

instance Ord n => ValNomRepr (Map n w, n -> w) n w where
    asValN (m, def) = \n -> fromMaybe (def n) (Map.lookup n m)

instance Ord n => ValNomRepr (Map n w, w) n w where
    asValN (m, def) = asValN (m, const def :: n -> w)


mapRep :: (Ord k, Ord v, Foldable t) => t (k,v) -> Map k (Set v)
mapRep = fmap setify . Map.fromListWith (.) . map f . toList
    where f (a,b)  = (a, (b:))
          setify x = Set.fromList (x [])

-- -----------------------------
-- QuickCheck stuff
-- -----------------------------

instance (Ord w, Ord n, Ord p, Ord r,
          Arbitrary w, Arbitrary n, Arbitrary p, Arbitrary r)
      => Arbitrary (Model w n p r) where
    arbitrary = do (w,ws)       <- arbitrary -- carrier set must be non-empty
                   (rs,ps,ns,s) <- arbitrary
                   return $ Model (w `Set.insert` ws) rs ps ns s
    --
    coarbitrary (Model w r p n s) = coarbitrary w .
                                    coarbitrary r .
                                    coarbitrary p .
                                    coarbitrary n .
                                    coarbitrary s

instance (Arbitrary v, Arbitrary w, Ord v) => Arbitrary (Valuation v w) where
    arbitrary = liftM2 Valuation arbitrary arbitrary
    coarbitrary (Valuation m w) = coarbitrary m . coarbitrary w

valuationFor :: (Arbitrary v, Ord v, Arbitrary w)
             => Model w n p r -> Gen (Valuation v w)
valuationFor m = do def <- arbitrary
                    vs  <- arbitrary
                    vws <- mapM (\k -> (,) k `liftM` worldOf m) vs
                    return $ Valuation (Map.fromList vws) def

worldOf :: Model w n p r -> Gen w
worldOf m = elements (Set.toList $ worlds m)

type TestModel   = Model Int NomSymbol PropSymbol RelSymbol
type TestFormula = F.Formula NomSymbol PropSymbol RelSymbol StateVar

prop_equiv_ref :: TestModel -> Bool
prop_equiv_ref m = m `equiv` m

prop_read_equiv :: TestModel -> Bool
prop_read_equiv m = (read . show $ m) `equiv` m

prop_lem :: TestModel -> TestFormula -> Property
prop_lem m f = forAll (valuationFor m) $ \g ->
                 forAll (worldOf m) $ \w -> (m,g,w) |= f || (m,g,w) |= Neg f

prop_neg :: TestModel ->  TestFormula -> Property
prop_neg m f = forAll (valuationFor m) $ \g ->
                 forAll (worldOf m) $ \w -> (m,g,w) |/= f || (m,g,w) |/= Neg f

unit_tests :: UnitTest
unit_tests = [
    ("equiv is reflexive",     runTest prop_equiv_ref),
    ("read/show modulo equiv", runTest prop_read_equiv),
    ("law of excluded middle", runTest prop_lem),
    ("closed under negation",  runTest prop_neg)
  ]
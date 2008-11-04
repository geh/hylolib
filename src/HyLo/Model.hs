{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLo.Model ( Model, worlds, succs, valP, valN,
                    model, equiv, expand, setSignature,
                    removeWorld, removeWorlds,
                    namesOf, propsOf,
                    Valuation, newVal, (!!), (??),
                    ModelsRel(..), (|/=),
                    --
                    modelFor, valuationFor, worldOf, iff,
                    unit_tests
)

where

import Prelude hiding ( (!!) )

import Test.QuickCheck     ( Arbitrary(..), Gen, Property,
                             elements, forAll, (==>) )
import HyLo.Test           ( UnitTest, runTest )
import Control.Monad       ( liftM, liftM2, filterM )
import Control.Applicative ( (<$>) )

import Data.Maybe ( fromMaybe, catMaybes )

import Data.Foldable ( Foldable, toList )

import Data.Map ( Map )
import qualified Data.Map as Map
import Data.Map.Arbitrary()

import Data.Set ( Set )
import qualified Data.Set as Set

import Text.Read ( Read(..) )
import Text.ParserCombinators.ReadPrec ( lift )
import Text.ParserCombinators.ReadP ( string )

import HyLo.Signature ( Signature,
                        HasSignature(..), HasVariables, IsRelSym(invRel),
                        nomSymbols, propSymbols, relSymbols, merge )

import HyLo.Signature.Simple ( NomSymbol, PropSymbol, RelSymbol, StateVar, inv )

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

expand :: (Ord n, Ord p, Ord r)
       => Signature n p r
       -> Model w n p r
       -> Model w n p r
expand s m = m{sig = sig m `merge` s}

setSignature :: (Ord n, Ord p, Ord r)
             => Signature n p r
             -> Model w n p r
             -> Model w n p r
setSignature s m = m{sig = s}

removeWorld :: Ord w => w -> Model w n p r -> Model w n p r
removeWorld = removeWorlds . Set.singleton

removeWorlds :: Ord w => Set w -> Model w n p r -> Model w n p r
removeWorlds ws m = m'
    where m' = m{worlds = worlds m `Set.difference` ws,
                 succs  = \r w -> if w `Set.member` ws
                                    then Set.empty
                                    else succs m r w `Set.difference` ws,
                 valP   = \p -> valP m p `Set.difference` ws,
                 valN   = \n -> let w = valN m n
                                in if w `Set.member` ws
                                     then maybe (error "valN remove empty")
                                                fst
                                                (Set.minView $ worlds m')
                                     else w,
                 sig    = sig m}


data Valuation v w = Valuation (Map v w) w deriving ( Read, Show )

newVal :: a -> Valuation var a
newVal = Valuation Map.empty

(!!) :: Ord v => Valuation v w-> v -> w
(Valuation v def) !! x = Map.findWithDefault def x v

(??) :: Ord v => Valuation v w -> (v, w) -> Valuation v w
(Valuation v def) ?? (x,a) = Valuation (Map.insert x a v) def

infix 9 |=, |/=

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
    (m,g,w) |= (D f)        = or  [(m,g,w') |= f | w' <- toList (Set.delete w $ worlds m)]
    (m,g,w) |= (B f)        = and [(m,g,w') |= f | w' <- toList (Set.delete w $ worlds m)]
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

namesOf :: Eq w => w -> Model w n p r -> [n]
namesOf w m = [n | n <- toList . nomSymbols . getSignature $ m, valN m n == w]

propsOf :: Ord w => w -> Model w n p r -> [p]
propsOf w m = [p | p <- toList . propSymbols . getSignature $ m,
                   w `Set.member` valP m p]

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

infix 1 `iff`
iff :: Bool -> Bool -> Bool
iff = (==)

modelFor :: (Ord n, IsRelSym r, Ord p, HasSignature x n p r)
         => x
         -> Gen (Model Int n p r)
modelFor x =
    do (w,ws) <- arbitrary -- carrier set must be non empty
       let dom     =  w:ws
           sublist = filterM (const arbitrary)
           s       = getSignature x
           ap p r  = mapM p (Set.toList . r $ s)
       rs <- ap (\r -> sublist [(v,r,v') | v <- dom, v' <- dom]) relSymbols
       let rsI = map (map (\(v,r,v') -> do r' <- invRel r; return (v',r',v))) rs
       ps <- ap (\p -> map (\a -> (p,a)) <$> sublist dom)  propSymbols
       ns <- ap (\i -> (,) i <$> elements dom) nomSymbols
       --
       return $ model (Set.fromList dom)
                      (concat rs ++ catMaybes (concat rsI))
                      (concat ps)
                      (Map.fromList ns, w)
                      s

instance (Arbitrary v, Arbitrary w, Ord v) => Arbitrary (Valuation v w) where
    arbitrary = liftM2 Valuation arbitrary arbitrary
    coarbitrary (Valuation m w) = coarbitrary m . coarbitrary w

valuationFor :: (HasVariables a v, Arbitrary v, Ord v, Arbitrary w)
             => Model w n p r
             -> a
             -> Gen (Valuation v w)
valuationFor m _ = do def <- worldOf m
                      vs  <- arbitrary
                      vws <- mapM (\k -> (,) k `liftM` worldOf m) vs
                      return $ Valuation (Map.fromList vws) def

worldOf :: Model w n p r -> Gen w
worldOf m = elements (Set.toList $ worlds m)

type TestModel     = Model Int NomSymbol PropSymbol RelSymbol
type TestFormula   = F.Formula NomSymbol PropSymbol RelSymbol StateVar
type TestSignature = Signature NomSymbol PropSymbol RelSymbol

prop_equiv_ref :: TestModel -> Bool
prop_equiv_ref m = m `equiv` m

prop_read_equiv :: TestModel -> Bool
prop_read_equiv m = (read . show $ m) `equiv` m

prop_lem ::  TestFormula -> Property
prop_lem f = forAll (modelFor f) $ \m ->
                 forAll (valuationFor m f) $ \g ->
                     forAll (worldOf m) $ \w -> (m,g,w) |= f || (m,g,w) |= Neg f

prop_neg :: TestModel ->  TestFormula -> Property
prop_neg m f = forAll (valuationFor m f) $ \g ->
                 forAll (worldOf m) $ \w -> (m,g,w) |/= f || (m,g,w) |/= Neg f

prop_nnfPreservesSat :: TestFormula -> Property
prop_nnfPreservesSat f =
  forAll (modelFor f) $ \m ->
    forAll (valuationFor m f) $ \g ->
      forAll (worldOf m) $ \w ->
        (m,g,w) |= f == (m,g,w) |= F.nnf f

prop_expandDoesNotChangePrev :: TestFormula -> TestSignature -> Property
prop_expandDoesNotChangePrev f s =
    forAll (modelFor f) $ \m ->
        forAll (valuationFor m f) $ \g ->
            forAll (worldOf m) $ \w ->
                (m, g, w) |= f == (expand s m, g, w) |= f

prop_removeWorlds :: TestModel -> Property
prop_removeWorlds m =
  Set.size (worlds m) > 1 ==> forAll (worldOf m) $ \w ->
    let m' = removeWorld w m in
     and [s == sig m',
          not $ w `Set.member` worlds m',
          all (not . (w `Set.member`) . valP m') (toList . propSymbols $ s),
          all (not . (w ==) . valN m') (toList . nomSymbols $ s),
          all (not . (w `Set.member`) . uncurry (succs m'))
              [(r,w') | r <- toList (relSymbols s), w' <- toList (worlds m')]
         ]
    where s = sig m

prop_axK :: RelSymbol -> TestFormula -> TestFormula -> Property
prop_axK r p q = mp_valid $ (Box r $ p :-->: q) :-->: (Box r p) :-->: (Box r q)

prop_axKAt :: NomSymbol -> TestFormula -> TestFormula -> Property
prop_axKAt i p q = mp_valid $ (At i $ p :-->: q) :-->: (At i p) :-->: (At i q)

prop_axKAtv :: StateVar -> TestFormula -> TestFormula -> Property
prop_axKAtv x p q = mp_valid $ (Atv x $ p :-->: q) :-->:
                               (Atv x p) :-->: (Atv x q)

prop_axKDown :: StateVar -> TestFormula -> TestFormula -> Property
prop_axKDown x p q = mp_valid $ (Down x $ p :-->: q) :-->:
                                (Down x p) :-->: (Down x q)


prop_axKA:: TestFormula -> TestFormula -> Property
prop_axKA p q = mp_valid $ (A $ p :-->: q) :-->: (A p) :-->: (A q)

prop_axKB:: TestFormula -> TestFormula -> Property
prop_axKB p q = mp_valid $ (B $ p :-->: q) :-->: (B p) :-->: (B q)

prop_axDualBoxDiam :: RelSymbol -> TestFormula -> Property
prop_axDualBoxDiam r p = mp_valid $ (Box r p) :<-->: (Neg $ Diam r (Neg p))


prop_axSelfDualAt :: NomSymbol -> TestFormula -> Property
prop_axSelfDualAt i p = mp_valid $ (At i p) :<-->: (Neg $ At i (Neg p))

prop_axSelfDualAtv :: StateVar -> TestFormula -> Property
prop_axSelfDualAtv x p = mp_valid $ (Atv x p) :<-->: (Neg $ Atv x (Neg p))

prop_axSelfDualDown :: StateVar -> TestFormula -> Property
prop_axSelfDualDown x p = mp_valid $ (Down x p) :<-->: (Neg $ Down x (Neg p))

prop_axDualAE :: TestFormula -> Property
prop_axDualAE p = mp_valid $ (A p) :<-->: (Neg $ E (Neg p))

prop_axDualBD :: TestFormula -> Property
prop_axDualBD p = mp_valid $ (B p) :<-->: (Neg $ D (Neg p))

prop_axPast :: RelSymbol -> TestFormula -> Property
prop_axPast r p = mp_valid $ (p :-->: (Box r $ Diam (inv r) p))

mp_valid :: TestFormula -> Property
mp_valid f = forAll (modelFor f) $ \m ->
               forAll (valuationFor m f) $ \g ->
                 forAll (worldOf m) $ \w ->
                   (m,g,w) |= f


unit_tests :: UnitTest
unit_tests = [
    ("equiv is reflexive",     runTest prop_equiv_ref),
    ("read/show modulo equiv", runTest prop_read_equiv),
    ("law of excluded middle", runTest prop_lem),
    ("closed under negation",  runTest prop_neg),
    ("nnf preserves sat",      runTest prop_nnfPreservesSat),
    ("expand preserves prev",  runTest prop_expandDoesNotChangePrev),
    ("removeWorlds works",     runTest prop_removeWorlds),
    ("axiom K",                runTest prop_axK),
    ("axiom K@",               runTest prop_axKAt),
    ("axiom K@x",              runTest prop_axKAtv),
    ("axiom KDown",            runTest prop_axKDown),
    ("axiom KA",               runTest prop_axKA),
    ("axiom KB",               runTest prop_axKB),
    ("axiom dual [] - <>",     runTest prop_axDualBoxDiam),
    ("axiom self-dual-@",      runTest prop_axSelfDualAt),
    ("axiom self-dual-@x",     runTest prop_axSelfDualAtv),
    ("axiom self-dual-down",   runTest prop_axSelfDualDown),
    ("axiom dual A - E",       runTest prop_axDualAE),
    ("axiom dual B - D",       runTest prop_axDualBD),
    ("axiom past",             runTest prop_axPast)
  ]

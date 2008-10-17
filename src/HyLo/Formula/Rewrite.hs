module HyLo.Formula.Rewrite ( Rewr(..), rewrite, rewriteAll,
                              --
                              unit_tests )

where

import HyLo.Formula hiding ( unit_tests )

import Text.Read ( Read(..) )
import qualified Text.ParserCombinators.ReadPrec as RP
import Text.ParserCombinators.ReadP    ( string )

import Control.Monad.State

import Data.Generics.UniplateStr ( rewriteM )

import HyLo.Test
import HyLo.Signature.Simple ( PropSymbol )
import Test.QuickCheck

data Rewr prop = Orig prop | Rewr Int
               deriving (Eq, Ord)

instance Show prop => Show (Rewr prop) where
    showsPrec n (Orig prop) = showChar 'O' . showsPrec n prop
    showsPrec _ (Rewr i)    = showString "RW_" . shows i

instance Read prop => Read (Rewr prop) where
    readPrec = RP.choice [do 'O' <- RP.get; Orig `liftM` readPrec,
                          do RP.lift (string "RW_"); Rewr `liftM` readPrec]

type Rewriter p a = State [Rewr p] a
type RewrFormula n p r v = Formula n (Rewr p) r v

toRewrFormula :: Formula n p r v -> RewrFormula n p r v
toRewrFormula = mapSig id Orig id id

rewrite :: Formula n p r v -> Formula n (Rewr p) r v
rewrite f = evalState (doRewrite $ toRewrFormula $ nnf f) new_props
  where new_props = map Rewr [0..]

rewriteAll :: [Formula n p r v] -> [Formula n (Rewr p) r v]
rewriteAll f = evalState (mapM (doRewrite . toRewrFormula . nnf) f) new_props
  where new_props = map Rewr [0..]


-- the formula must be in NNF!
doRewrite :: RewrFormula n p r v -> Rewriter p (RewrFormula n p r v)
doRewrite = rewriteM rewr
    where rewr (Box  r (f :&: g)) = yield (Box  r f :&: Box  r g)
          rewr (Diam r (f :|: g)) = yield (Diam r f :|: Diam r g)
          --
          rewr (Box  r at_f@At{}) = yield (at_f :|: Box  r Bot)
          rewr (Diam r at_f@At{}) = yield (at_f :&: Diam r Top)
          --
          rewr (Box  r (at_f@At{} :|: g)) = yield (at_f :|: Box  r g)
          rewr (Box  r (g :|: at_f@At{})) = yield (at_f :|: Box  r g)
          --
          rewr (Diam r (at_f@At{} :&: g)) = yield (at_f :&: Diam r g)
          rewr (Diam r (g :&: at_f@At{})) = yield (at_f :&: Diam r g)
          --
          rewr ((f :&: g) :|: h) = do p <- fresh_prop
                                      yield ( (h :|:      p) :&:
                                              (f :|: (Neg p)) :&:
                                              (g :|: (Neg p)) ) 
          rewr (h :|: (f :&: g)) = do p <- fresh_prop
                                      yield ( (h :|:      p) :&:
                                              (f :|: (Neg p)) :&:
                                              (g :|: (Neg p)) ) 
          --
          rewr (Diam r (disj@(_ :|: _) :&: h)) = do p <- fresh_prop
                                                    yield (
                                                       (Diam r p)            :&:
                                                       (Box r $ h :|: Neg p) :&:
                                                       (Box r $ disj :|: h) )
          rewr (Diam r (h :&: disj@(_ :|: _))) = do p <- fresh_prop
                                                    yield (
                                                       (Diam r p)            :&:
                                                       (Box r $ h :|: Neg p) :&:
                                                       (Box r $ disj :|: h) )
          --
          rewr (At i (f :|: g))  = yield (At i f :&: At i g)
          rewr (At i (f :&: g))  = yield (At i f :|: At i g)
          rewr _                 = return Nothing
          --
          yield      = return . Just
          fresh_prop = do (p:ps) <- get; put ps; return (Prop p)

-- QuickCheck stuff

instance Arbitrary prop => Arbitrary (Rewr prop) where
    arbitrary = oneof [Orig `liftM` arbitrary,
                       Rewr `liftM` arbitrary]
    --
    coarbitrary (Orig prop) = variant 0 . coarbitrary prop
    coarbitrary (Rewr i)    = variant 1 . coarbitrary i

prop_read_Rewr :: Rewr PropSymbol -> Bool
prop_read_Rewr p = p == (read . show $ p)

prop_read_RewrRewr :: Rewr (Rewr PropSymbol) -> Bool
prop_read_RewrRewr p = p == (read . show $ p)

unit_tests :: UnitTest
unit_tests = [("read/show Rewr",      runTest prop_read_Rewr),
              ("read/show Rewr Rewr", runTest prop_read_RewrRewr)]

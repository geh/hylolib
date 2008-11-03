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
type RewriteRule n p r v = RewrFormula n p r v
                        -> Rewriter p (Maybe (RewrFormula n p r v))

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
doRewrite = rewriteM $ inOrder [flatten,
                                bubble,
                                distributeMods,
                                removeAtsFromMods,
                                removeDisCon, removeDiaConDis]

freshProp :: Rewriter p (RewrFormula n p r v)
freshProp = do (p:ps) <- get; put ps; return (Prop p)

flatten, distributeMods, bubble, removeAtsFromMods :: RewriteRule n p r v
removeDisCon, removeDiaConDis :: RewriteRule n p r v


flatten ((f :&: g) :&: h)  = yield (f :&: (g :&: h))
flatten ((f :|: g) :|: h)  = yield (f :|: (g :|: h))
flatten _                  = no_match


distributeMods (At   i (f :|: g)) = yield $ (At i f) :|: (At i g)
distributeMods (At   i (f :&: g)) = yield $ (At i f) :&: (At i g)
distributeMods (Box  r (f :&: g)) = yield (Box  r f :&: Box  r g)
distributeMods (Diam r (f :|: g)) = yield (Diam r f :|: Diam r g)
distributeMods _                  = no_match

bubble (f :&:  at_f@At{})        | not (isAtF f) = yield (at_f :&: f)
bubble (f :|:  at_f@At{})        | not (isAtF f) = yield (at_f :|: f)
bubble (f :&: (at_f@At{} :&: g)) | not (isAtF f) = yield (at_f :&: (f :&: g))
bubble (f :|: (at_f@At{} :|: g)) | not (isAtF f) = yield (at_f :|: (f :|: g))
bubble (Diam r d@(f:&:_))        | may_bub_dis f = do b <- bubble_dis d
                                                      return $ (Diam r) `fmap` b
    where bubble_dis (g :&: h)| isDis h   = yield (h :|: g)
                              | otherwise = do h' <- bubble_dis h
                                               return $ (g :&:) `fmap` h'
          bubble_dis _                     = no_match
          --
          isDis (_ :|: _) = True
          isDis _         = False
          --
          may_bub_dis At{}      = False
          may_bub_dis (_ :|: _) = False
          may_bub_dis _         = True

bubble _ = no_match

removeAtsFromMods (At   _  at_f@At{})        = yield at_f
removeAtsFromMods (Box  r  at_f@At{})        = yield (at_f :|: Box  r Bot)
removeAtsFromMods (Diam r  at_f@At{})        = yield (at_f :&: Diam r Top)
removeAtsFromMods (Box  r (at_f@At{} :|: g)) = yield (at_f :|: Box  r g)
removeAtsFromMods (Diam r (at_f@At{} :&: g)) = yield (at_f :&: Diam r g)
removeAtsFromMods _                          = no_match

removeDisCon (h :|: (f :&: g))   = do p <- freshProp
                                      yield ( (h :|:      p) :&:
                                              (f :|: (Neg p)) :&:
                                              (g :|: (Neg p)) ) 
removeDisCon (c@(_ :&: _) :|: h) = removeDisCon (h :|: c)
removeDisCon _                   = no_match

removeDiaConDis (Diam r (dis@(_ :|: _) :&: h)) = do p <- freshProp
                                                    yield (
                                                       (Diam r p)            :&:
                                                       (Box r $ h :|: Neg p) :&:
                                                       (Box r $ dis :|: h) )
removeDiaConDis (Diam r (h :&: d@(_ :|: _))) = removeDiaConDis (Diam r (d:&:h))
removeDiaConDis _                              = no_match

isAtF :: Formula n p r v -> Bool
isAtF At{} = True
isAtF _    = False

yield :: RewriteRule n p r v
yield = return . Just

no_match :: Rewriter p (Maybe (RewrFormula n p r v))
no_match = return Nothing

inOrder :: [RewriteRule n p r v] -> RewriteRule n p r v
inOrder rules = \a -> fmap msum . sequence $ map ($ a) rules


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

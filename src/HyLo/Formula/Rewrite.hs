module HyLo.Formula.Rewrite ( Rewr(..), rewrite, rewriteAll,
                              --
                              unit_tests )

where

import HyLo.Formula hiding ( unit_tests )

import Text.Read ( Read(..) )
import qualified Text.ParserCombinators.ReadPrec as RP
import Text.ParserCombinators.ReadP    ( string )

import Control.Monad.State
import Control.Monad.Identity

import qualified Data.Generics.UniplateStr as Uniplate

import HyLo.Test
import HyLo.Signature.Simple ( PropSymbol )
import HyLo.Model hiding ( unit_tests )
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
doRewrite = Uniplate.rewriteM $ inOrderM [flatten,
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
    where bubble_dis (g :&: h)| isDis h   = yield (h :&: g)
                              | otherwise = do h' <- bubble_dis h
                                               return $ (g :&:) `fmap` h'
          bubble_dis _                    = no_match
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

removeDisCon ((f :&: g) :|: h)   = do p <- freshProp
                                      yield (      (h  :|: p) :&:
                                              ((Neg p) :|: f) :&:
                                              ((Neg p) :|: g) )
removeDisCon (h :|: c@(_ :&: _)) = removeDisCon (c :|: h)
removeDisCon _                   = no_match

removeDiaConDis (Diam r (dis@(_ :|: _) :&: h)) = do p <- freshProp
                                                    yield (
                                                     (Diam r p)              :&:
                                                     (Box r $ h   :|: Neg p) :&:
                                                     (Box r $ dis :|: Neg p) )
removeDiaConDis (Diam r (h :&: d@(_ :|: _))) = removeDiaConDis (Diam r (d:&:h))
removeDiaConDis _                              = no_match

isAtF :: Formula n p r v -> Bool
isAtF At{} = True
isAtF _    = False

yield :: RewriteRule n p r v
yield = return . Just

no_match :: Rewriter p (Maybe (RewrFormula n p r v))
no_match = return Nothing

inOrderM :: Monad m => [Formula n p r v -> m (Maybe (Formula n p r v))]
                   -> (Formula n p r v -> m (Maybe (Formula n p r v)))
inOrderM rules = \a -> liftM msum . sequence $ map ($ a) rules

inOrder :: [Formula n p r v -> Maybe (Formula n p r v)]
        -> (Formula n p r v -> Maybe (Formula n p r v))
inOrder rules = runIdentity . inOrderM rules'
    where rules' = map (return .) rules

simplify :: (Ord n, Ord p, Ord r, Ord v) => Formula n p r v -> Formula n p r v
simplify = Uniplate.rewrite $ inOrder [simpl, orient]
    where simpl (Neg Top)             = Just Bot
          simpl (Neg Bot)             = Just Top
          --
          simpl (At   _ Top)          = Just Top
          simpl (At   _ Bot)          = Just Bot
          simpl (Box  _ Top)          = Just Top
          simpl (Diam _ Bot)          = Just Bot
          --
          simpl (Bot :&: f)           = Just Bot
          simpl (Top :&: f)           = Just f
          simpl (f :&: Neg g)| f == g = Just Bot
          simpl (Neg f :&: g)| f == g = Just Bot
          simpl (f :&: g)    | f == g = Just f
          --
          simpl (Top :|: f)           = Just Top
          simpl (Bot :|: f)           = Just f
          simpl (f :|: g)    | f == g = Just f
          simpl (f :|: Neg g)| f == g = Just Top
          --
          simpl (f :<-->: g) | f == g = Just Top
          simpl (Top :<-->: f)        = Just f
          simpl (Bot :<-->: f)        = Just (Neg f)
          --
          simpl (Top :-->: f)         = Just f
          simpl (Bot :-->: _)         = Just Top
          simpl (f :-->: Top)         = Just Top
          simpl (f :-->: Bot)         = Just (Neg f)
          simpl (f :-->: g)  | f == g = Just Top
          --
          simpl _           = Nothing
          --
          orient (f  :&:   g) | f > g = Just (g  :&: f)
          orient (f  :|:   g) | f > g = Just (g  :|: f)
          orient (f :<-->: g) | f > g = Just (g :<-->: f)
          orient _                  = Nothing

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

prop_simplifyIsSound :: TestFormula -> Property
prop_simplifyIsSound f = forAll (modelFor f) $ \m ->
                           forAll (valuationFor m f) $ \g ->
                             forAll (worldOf m) $ \w ->
                                (m,g,w) |= f `iff` (m,g,w) |= f'
    where f' = simplify f

-- these properties are assumed to hold by the rewritings
precond_topBotSmall :: TestFormula -> Property
precond_topBotSmall f = not (f `elem` [Top,Bot]) ==> (f > Top && f > Bot)

unit_tests :: UnitTest
unit_tests = [("read/show Rewr",         runTest prop_read_Rewr),
              ("read/show Rewr Rewr",    runTest prop_read_RewrRewr),
              ("simplify is sound",      runTest prop_simplifyIsSound),
              ("precond: top-bot small", runTest precond_topBotSmall)]

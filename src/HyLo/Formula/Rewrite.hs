module HyLo.Formula.Rewrite ( Rewr(..),
                              pnf, simplify,
                              HyLo.Formula.Rewrite.unit_tests )

where

import HyLo.Formula

import Data.List
import Data.Maybe
import Control.Monad.State

import Text.Read ( Read(..) )
import qualified Text.ParserCombinators.ReadPrec as RP
import Text.ParserCombinators.ReadP    ( string )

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

type RewrFormula n p r v = Formula n (Rewr p) r v

type Rewriter p = State [Rewr p]

runRewriter :: Rewriter p a -> a
runRewriter r = evalState r new_props
  where new_props = map Rewr [0..]

pnf :: [Formula n p r v] -> [Formula n (Rewr p) r v]
pnf = runRewriter . fmap concat . mapM (toPNF . toRewrFormula . listerize . nnf)

freshProp :: Rewriter p (RewrFormula n p r v)
freshProp = do (p:ps) <- get
               put ps
               return (Prop p)

-- A formula phi is in PNF (pulenta normal form) if it satisfies:
--   - no global-formula is under the scope of a modality
--     ("modality" here includes global operators, down, etc)
--   - phi is a conjunction of clauses,
--   - if <X>psi    is a subformula of phi, psi is a neg-clause
--   - if [X]psi    is a subformula of phi, psi is a clause
--   - if @s psi    is a subformula of phi, psi is a literal
--   - if dwn x psi is a subformula of phi, psi is a clause
--
--     where + a global formula is one of the form Glphi where Gl is one of:
--               * @i (but @x is not a global op!)
--               * [U], aka A, the universal modality
--               * <U>, aka E, the existential modality
--               * [D], aka D, the difference modality
--               * <B>, aka B, the dual (existential) difference modality
--           + a     clause is a disjunction of literals,
--           + a neg-clause is a conjuntion of literals
--           + a literal is either:
--               * an atom
--               * a negated atom
--               * an @-formula
--               * a []-formula
--               * a <>-formula
--
-- Observation: PNF implies NNF

toRewrFormula :: Formula n p r v -> RewrFormula n p r v
toRewrFormula = mapSig id Orig id id

listerize :: Formula n p r v -> Formula n p r v
listerize (f :|: g) = orify  . concatMap (orList  . listerize) $ [f,g]
listerize (f :&: g) = andify . concatMap (andList . listerize) $ [f,g]
listerize f         = composeMap id listerize f

-- If f is in NNF and has its conjunctions and disjunctions "listerized", then:
--   - ^(toPNF f) is in PNF
--   - ^(toPNF f) and f are equisatisfiable
--   - all isClause (toPNF f)
toPNF :: RewrFormula n p r v -> Rewriter p [RewrFormula n p r v]
toPNF f
  | isDisj f                  = removeDisCon =<< mapM toPNF (orList f)
  | isConj f                  = concat `fmap` mapM toPNF (andList f)
  | Just (m,f') <- modality f = addModalOp m =<< toPNF f'
  | isAtomic f                = return [f] -- atomic or neg-atomic formula
  | otherwise                 = error $ "toPNF - unhandled case..." ++ shape f

shape :: Formula n p r v -> String
shape = show . mapSig (const ()) (const ()) (const ()) (const ())

-- Expects a list [l1, l2,... lk] (k > 0), representing a disjunction of
-- the conjunctions of li, where each li is a list of clauses. Observe that
-- singleton lis must be literals, and every li is non-null.
-- Returns an equisatisfiable list of clauses
removeDisCon :: [[RewrFormula n p r v]] -> Rewriter p [RewrFormula n p r v]
removeDisCon fs = mk_result `fmap` mapM (\_ -> freshProp) conjs
    where (lits, conjs)= partition isLit fs
            where isLit [f] = not (isDisj f)
                  isLit _   = False
          mk_result fresh_props = big_dis:lil_diss
            where big_dis  = orify $ concat (fresh_props:lits)
                  lil_diss = [(Neg p :|: f) | (p,conj) <- zip fresh_props conjs,
                                               f <- conj]

-- Expects a modality m and a list of clauses (taken as a conjunction).
-- Returns an equisatisfiable list of clauses where:
--   - m has been pushed inwards as much as possible
--   - global formulas were poped outside the m-formulas
addModalOp :: Modality n (Rewr p) r v
           -> [RewrFormula n p r v]
           -> Rewriter p [RewrFormula n p r v]
addModalOp m fs = case (isABox m, isADia m) of
                      (True,  False) -> return $ map (addBoxToCl m) fs
                      (False, True)  -> addDiaRemoveDis m fs
                      (True,  True)  -> return $ map (addDiaToCl m) fs
                      _              -> error "addModalOp: unknown modal op"


-- Expects a modality m (a box, not self-dual) and a _clause_ c.
-- Returns a clause equivalent to prefixing m to c, without global formulas
-- under the scope of m
addBoxToCl :: Modality n (Rewr p) r v
           -> RewrFormula n p r v
           -> RewrFormula n p r v
addBoxToCl m = orify . addBoxToF . partition isGlobalF . orList
    where addBoxToF (globals, locals) = (apply m $ orify locals) : globals

-- Expects a diamond m and a _clause_ c
-- Returns a clause equivalent to profixing m to c, without global formulas
-- under the scope of m
--
-- Observe that this function is only used on a self-dual m
addDiaToCl :: Modality n (Rewr p) r v
           -> RewrFormula n p r v
           -> RewrFormula n p r v
addDiaToCl m = orify . addDiaToF . partition isGlobalF . orList
    where addDiaToF (globals, locals) = globals ++ map (apply m) locals

-- Expects a modality m and a list of clauses l
-- Returns a list of clauses that is equisatisfiable with m^l,
-- m is only in front of a neg-clause, no global formula is under the
-- scope of m
addDiaRemoveDis :: Modality n (Rewr p) r v
                -> [RewrFormula n p r v]
                -> Rewriter p [RewrFormula n p r v]
addDiaRemoveDis m l = mk_res `fmap` mapM (\_ -> freshProp) disjs
    where (disjs, non_disjs) = partition isDisj l
          (globs, lits)      = partition isGlobalF non_disjs
          mk_res fresh_props = concat [
                                 [apply m $ andify (fresh_props ++ lits)],
                                 [addBoxToCl (dual m) (Neg p :|: f) |
                                                (p,f) <- zip fresh_props disjs],
                                  globs
                               ]

orList :: Formula n p r v -> [Formula n p r v]
orList = unfoldr next . Just
    where next (Just (a :|: b)) = Just (a, Just b)
          next (Just f)         = Just (f, Nothing)
          next Nothing          = Nothing

orify :: [Formula n p r v] -> Formula n p r v
orify [] = Bot
orify fs = foldr1 (:|:) fs

andList :: Formula n p r v -> [Formula n p r v]
andList = unfoldr next . Just
    where next (Just (a :&: b)) = Just (a, Just b)
          next (Just f)         = Just (f, Nothing)
          next Nothing          = Nothing

andify :: [Formula n p r v] -> Formula n p r v
andify [] = Top
andify fs = foldr1 (:&:) fs


isConj :: Formula n p r v -> Bool
isConj (_ :&: _) = True
isConj _         = False

isDisj :: Formula n p r v -> Bool
isDisj (_ :|: _) = True
isDisj _         = False

isAtomic :: Formula n p r v -> Bool
isAtomic  Top     = True
isAtomic  Bot     = True
isAtomic (Nom  _) = True
isAtomic (Prop _) = True
isAtomic (SVar _) = True
isAtomic (Neg f)  = isAtomic f
isAtomic _        = False

isGlobalF :: Formula n p r v -> Bool
isGlobalF  = maybe False (isGlobal . fst) . modality

data Modality n p r v = M_Box r | M_Dia  r
                      | M_A      | M_E
                      | M_D      | M_B
                           | M_At   n
                           | M_Atv  v
                           | M_Down v

isABox :: Modality n p r v -> Bool
isABox M_Box {} = True
isABox M_At  {} = True
isABox M_Atv {} = True
isABox M_Down{} = True
isABox M_A      = True
isABox M_D      = True
isABox _        = False

isADia :: Modality n p r v -> Bool
isADia M_At  {} = True
isADia M_Atv {} = True
isADia M_Down{} = True
isADia m        = not $ isABox m

isGlobal :: Modality n p r v -> Bool
isGlobal M_Box {} = False
isGlobal M_Dia {} = False
isGlobal M_Down{} = False
isGlobal _        = True

apply :: Modality n p r v -> Formula n p r v -> Formula n p r v
apply (M_Box  r) = Box  r
apply (M_Dia  r) = Diam r
apply (M_At   i) = At   i
apply (M_Atv  x) = Atv  x
apply (M_Down x) = Down x
apply  M_A       = A
apply  M_E       = E
apply  M_D       = D
apply  M_B       = B

dual :: Modality n p r v -> Modality n p r v
dual (M_Box  r) = M_Dia  r
dual (M_Dia  r) = M_Box  r
dual m@M_At  {} = m
dual m@M_Atv {} = m
dual m@M_Down{} = m
dual  M_A       = M_E
dual  M_E       = M_A
dual  M_D       = M_B
dual  M_B       = M_D

modality :: Formula n p r v -> Maybe (Modality n p r v, Formula n p r v)
modality (Diam r f) = Just (M_Dia  r, f)
modality (Box  r f) = Just (M_Box  r, f)
modality (At   i f) = Just (M_At   i, f)
modality (Atv  x f) = Just (M_Atv  x, f)
modality (Down x f) = Just (M_Down x, f)
modality (A f)      = Just (M_A     , f)
modality (E f)      = Just (M_E     , f)
modality (D f)      = Just (M_D     , f)
modality (B f)      = Just (M_B     , f)
modality _          = Nothing

simplify :: (Ord n, Ord p, Ord r, Ord v) => Formula n p r v -> Formula n p r v
simplify = Uniplate.rewrite simpl
    where simpl (Neg Top)             = Just Bot
          simpl (Neg Bot)             = Just Top
          --
          simpl (At   _ Top)          = Just Top
          simpl (At   _ Bot)          = Just Bot
          simpl (Box  _ Top)          = Just Top
          simpl (Diam _ Bot)          = Just Bot
          --
          simpl (Bot :&: _)           = Just Bot
          simpl (Top :&: f)           = Just f
          simpl (f :&: Neg g)| f == g = Just Bot
          simpl (Neg f :&: g)| f == g = Just Bot
          simpl (f :&: g)    | f == g = Just f
          --
          simpl (Top :|: _)           = Just Top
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
          simpl (_ :-->: Top)         = Just Top
          simpl (f :-->: Bot)         = Just (Neg f)
          simpl (f :-->: g)  | f == g = Just Top
          --
          simpl f           = orient f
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

{-# OPTIONS_GHC -fglasgow-exts #-}
module Logics.HyLo.Formula(Formula(..), nnf, composeFold, composeMap, mapSig, freeVars,
                           --
                           prop_readShow, metaprop_readShow_Formula)

where

import Test.QuickCheck(Arbitrary(..), oneof, sized, variant)
import Control.Monad(liftM, liftM2, guard)

import Text.ParserCombinators.ReadP(ReadP, readS_to_P, readP_to_S,
                                    choice, (<++), between, string, skipSpaces, chainr1)

import qualified Data.List as List(union, delete)

import Logics.HyLo.Signature(HasSignature(..), emptySignature, merge,
                             addNomToSignature, addPropToSignature, addRelToSignature)

import Logics.HyLo.Signature.Simple(NomSymbol, PropSymbol, RelSymbol, StateVar)

data Formula nom prop rel var =
               Top
             | Bot
             | Prop prop
             | Nom  nom
             | SVar var
             --
             | Neg  (Formula nom prop rel var)
             --
             | (Formula nom prop rel var)  :&:   (Formula nom prop rel var)
             | (Formula nom prop rel var)  :|:   (Formula nom prop rel var)
             | (Formula nom prop rel var) :-->:  (Formula nom prop rel var)
             | (Formula nom prop rel var) :<-->: (Formula nom prop rel var)
             --
             | Diam rel (Formula nom prop rel var)
             | Box  rel (Formula nom prop rel var)
             --
             | At  nom  (Formula nom prop rel var)
             | Atv var  (Formula nom prop rel var)
             --
             | A (Formula nom prop rel var)
             | E (Formula nom prop rel var)
             --
             | Down var (Formula nom prop rel var)
             deriving(Eq, Ord)

infixl 9 :&:, :|:
infix 8 :<-->:
infixr 8 :-->:

instance (Ord nom, Ord prop, Ord rel) => HasSignature (Formula nom prop rel var) nom prop rel where
    getSignature  Top           = emptySignature
    getSignature  Bot           = emptySignature
    --
    getSignature (Prop p)       = addPropToSignature emptySignature p
    getSignature (Nom  n)       = addNomToSignature  emptySignature n
    getSignature (SVar _)       = emptySignature
    --
    getSignature (Neg f)        = getSignature f
    --
    getSignature (f1 :&: f2)    = merge (getSignature f1) (getSignature f2)
    getSignature (f1 :|: f2)    = merge (getSignature f1) (getSignature f2)
    getSignature (f1 :-->: f2)  = merge (getSignature f1) (getSignature f2)
    getSignature (f1 :<-->: f2) = merge (getSignature f1) (getSignature f2)
    --
    getSignature (Diam r f)     = addRelToSignature (getSignature f) r
    getSignature (Box r f)      = addRelToSignature (getSignature f) r
    --
    getSignature (At  n f)      = addNomToSignature (getSignature f) n
    getSignature (Atv _ f)      = getSignature f
    --
    getSignature (A f)          = getSignature f
    getSignature (E f)          = getSignature f
    --
    getSignature (Down _ f)     = getSignature f


nnf :: Formula nom prop rel var -> Formula nom prop rel var
nnf f@Top                = f
nnf f@Bot                = f
nnf f@(Neg Top)          = f
nnf f@(Neg Bot)          = f
nnf f@Prop{}             = f
nnf f@Nom{}              = f
nnf f@SVar{}             = f
nnf f@(Neg Prop{})       = f
nnf f@(Neg Nom{})        = f
nnf f@(Neg SVar{})       = f
--
nnf   (Neg (Neg f))      = nnf f
nnf      (f1 :&: f2)     = nnf      f1  :&: nnf      f2
nnf (Neg (f1 :&: f2))    = nnf (Neg f1) :|: nnf (Neg f2)
nnf      (f1 :|: f2)     = nnf      f1  :|: nnf      f2
nnf (Neg (f1 :|: f2))    = nnf (Neg f1) :&: nnf (Neg f2)
nnf      (f1 :-->: f2)   = nnf (Neg f1) :|: nnf      f2
nnf (Neg (f1 :-->: f2))  = nnf      f1  :&: nnf (Neg f2)
nnf      (f1 :<-->: f2)  = nnf      (f1 :-->: f2)  :&: nnf      (f2 :-->: f1)
nnf (Neg (f1 :<-->: f2)) = nnf (Neg (f1 :-->: f2)) :|: nnf (Neg (f2 :-->: f1))
nnf      (Diam r f)      = Diam r $ nnf f
nnf (Neg (Diam r f))     = Box  r $ nnf (Neg f)
nnf      (Box r f)       = Box  r $ nnf f
nnf (Neg (Box r f))      = Diam r $ nnf (Neg f)
nnf      (At n f)        = At n $ nnf f
nnf (Neg (At n f))       = At n $ nnf (Neg f)
nnf      (Atv v f)       = Atv v $ nnf f
nnf (Neg (Atv v f))      = Atv v $ nnf (Neg f)
nnf      (A f)           = A (nnf f)
nnf (Neg (A f))          = E $ nnf (Neg f)
nnf      (E f)           = E (nnf f)
nnf (Neg (E f))          = A $ nnf (Neg f)
nnf      (Down v f)      = Down v $ nnf f
nnf (Neg (Down v f))     = Down v $ nnf (Neg f)

instance (Show nom, Show prop, Show rel, Show var) => Show (Formula nom prop rel var) where
    showsPrec _ Top          = showString "true"
    showsPrec _ Bot          = showString "false"
    showsPrec _ (Prop prop)  = shows prop
    showsPrec _ (Nom  nom)   = shows nom
    showsPrec _ (SVar var)   = shows var
    --
    showsPrec _ (Neg f)      = showChar '-' . showsPrec 1 f
    --
    showsPrec p (l :&: r)    = showParen (p > 0 && p /= 2) $ showsPrec 2 l . showString " ^ "   . showsPrec 2 r
    showsPrec p (l :|: r)    = showParen (p > 0 && p /= 3) $ showsPrec 3 l . showString " v "   . showsPrec 3 r
    showsPrec p (l :-->: r)  = showParen (p > 0 && p /= 4) $ showsPrec 5 l . showString " -> "  . showsPrec 4 r
    showsPrec p (l :<-->: r) = showParen (p > 0 && p /= 6) $ showsPrec 6 l . showString " <-> " . showsPrec 6 r
    --
    showsPrec _ (Diam r f)   = showChar '<' . shows r . showChar '>' . showsPrec 1 f
    showsPrec _ (Box  r f)   = showChar '[' . shows r . showChar ']' . showsPrec 1 f
    --
    showsPrec _ (At  i f)    = shows i . showChar ':' . showsPrec 1 f
    showsPrec _ (Atv x f)    = shows x . showChar ':' . showsPrec 1 f
    --
    showsPrec _ (A f)        = showChar 'A' . showsPrec 1 f
    showsPrec _ (E f)        = showChar 'E' . showsPrec 1 f
    --
    showsPrec _ (Down x f)   = showString "down " . shows x . showString " . " . showsPrec 1 f


instance (Read nom, Read prop, Read rel, Read var) => Read (Formula nom prop rel var) where
    readsPrec = readP_to_S . readP

readP :: (Read nom, Read prop, Read rel, Read var) => Int -> ReadP (Formula nom prop rel var)
readP prec = choice [dimp prec, impl prec, disj prec, conj prec,
                     diam prec, box  prec,
                     at   prec, atv  prec,
                     univ prec, exis prec,
                     down prec,
                     neg  prec,
                     atom prec]
             <++ between (token "(") (token ")") (readP 0)
    where conj  p = guard (p == 0) >> infixP 2 "^"    (:&:)
          disj  p = guard (p == 0) >> infixP 3 "v"    (:|:)
          impl  p = guard (p == 0) >> infixP 5 "->"  (:-->:)
          dimp  p = guard (p == 0) >> infixP 6 "<->" (:<-->:)
          diam  _ = do token "<"; r <- readS_to_P reads; skipSpaces; token ">"; Diam r `liftM` readP 1
          box   _ = do token "["; r <- readS_to_P reads; skipSpaces; token "]"; Box  r `liftM` readP 1
          at    _ = do i <- nom; token ":"; At  i `liftM` readP 1
          atv   _ = do x <- var; token ":"; Atv x `liftM` readP 1
          univ  _ = do token "A"; A `liftM` readP 1
          exis  _ = do token "E"; E `liftM` readP 1
          down  _ = do token "down"; x <- var; token "."; Down x `liftM` readP 1
          neg   _ = do token "-"; Neg `liftM` readP 1
          atom  _ = choice [do token "true" ; return Top,
                            do token "false"; return Bot,
                            Prop `liftM` prop,
                            Nom  `liftM` nom,
                            SVar `liftM` var]
          prop     = do p <- readS_to_P reads; skipSpaces; return p
          nom      = do i <- readS_to_P reads; skipSpaces; return i
          var      = do x <- readS_to_P reads; skipSpaces; return x
          --
          token  s      = string s >> skipSpaces
          infixP p s op = do f1 <- readP p
                             token s
                             rest <- chainr1 (readP p) (token s >> return op)
                             return $ f1 `op` rest

composeFold :: b -> (b -> b -> b) -> (Formula nom prop rel var -> b) -> (Formula nom prop rel var) -> b
composeFold zero combine g = \e -> case e of
    Neg f      -> g f
    l   :&:  r -> g l `combine` g r
    l   :|:  r -> g l `combine` g r
    l  :-->: r -> g l `combine` g r
    l :<-->: r -> g l `combine` g r
    Diam _ f   -> g f
    Box  _ f   -> g f
    At   _ f   -> g f
    Atv  _ f   -> g f
    A f        -> g f
    E f        -> g f
    Down _ f   -> g f
    _          -> zero

composeMap :: (Formula nom prop rel var -> Formula nom prop rel var) ->
              (Formula nom prop rel var -> Formula nom prop rel var) ->
              (Formula nom prop rel var -> Formula nom prop rel var)
composeMap baseCase g = \e -> case e of
    Neg f      -> Neg (g f)
    l   :&:  r -> g l   :&:  g r
    l   :|:  r -> g l   :|:  g r
    l  :-->: r -> g l  :-->: g r
    l :<-->: r -> g l :<-->: g r
    Diam r f   -> Diam r (g f)
    Box  r f   -> Box  r (g f)
    At   i f   -> At  i (g f)
    Atv  x f   -> Atv x (g f)
    A f        -> A (g f)
    E f        -> E (g f)
    Down x f   -> Down x (g f)
    f          -> baseCase f

mapSig :: (nom  -> nom')
       -> (prop -> prop')
       -> (rel -> rel')
       -> (var -> var')
       -> Formula nom  prop  rel  var
       -> Formula nom' prop' rel' var'
mapSig _  _  _  _   Top         = Top
mapSig _  _  _  _   Bot         = Bot
mapSig _  mp _  _  (Prop p)     = Prop $ mp p
mapSig mn _  _  _  (Nom  i)     = Nom  $ mn i
mapSig _  _  _  mv (SVar x)     = SVar $ mv x
mapSig mn mp mr mv (Neg f)      = Neg  $ mapSig mn mp mr mv f
mapSig mn mp mr mv (f :&: g)    = mapSig mn mp mr mv f :&: mapSig mn mp mr mv g
mapSig mn mp mr mv (f :|: g)    = mapSig mn mp mr mv f :|: mapSig mn mp mr mv g
mapSig mn mp mr mv (f :-->: g)  = mapSig mn mp mr mv f :-->: mapSig mn mp mr mv g
mapSig mn mp mr mv (f :<-->: g) = mapSig mn mp mr mv f :<-->: mapSig mn mp mr mv g
mapSig mn mp mr mv (Diam r f)   = Diam (mr r) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (Box  r f)   = Box  (mr r) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (At   i f)   = At   (mn i) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (Atv  x f)   = Atv  (mv x) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (A f)        = A $ mapSig mn mp mr mv f
mapSig mn mp mr mv (E f)        = E $ mapSig mn mp mr mv f
mapSig mn mp mr mv (Down  x f)  = Down (mv x) $ mapSig mn mp mr mv f


freeVars :: Eq var => Formula nom prop rel var -> [var]
freeVars (SVar x)   = [x]
freeVars (Atv  x f) = [x] `List.union` freeVars f
freeVars (Down x f) = List.delete x (freeVars f)
freeVars f          = composeFold [] List.union freeVars f

---------------------------------------
-- QuickCheck stuff                   -
---------------------------------------

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var) => Arbitrary (Formula nom prop rel var) where
    arbitrary   =  sized form
        where form    0 = oneof simple
              form    n = oneof (simple ++ complex n)
              simple    = [return Top,
                           return Bot,
                           liftM  Prop     arbitrary,
                           liftM  Nom      arbitrary,
                           liftM  SVar     arbitrary]
              complex n = [liftM  Neg      (form $ n-1),
                           liftM2 (:&:)    (form $ n `div` 2) (form $ n `div` 2 + n `mod` 2),
                           liftM2 (:|:)    (form $ n `div` 2) (form $ n `div` 2 + n `mod` 2),
                           liftM2 (:-->:)  (form $ n `div` 2) (form $ n `div` 2 + n `mod` 2),
                           liftM2 (:<-->:) (form $ n `div` 2) (form $ n `div` 2 + n `mod` 2),
                           liftM2 Diam     arbitrary          (form $ n - 1),
                           liftM2 Box      arbitrary          (form $ n - 1),
                           liftM2 At       arbitrary          (form $ n - 1),
                           liftM2 Atv      arbitrary          (form $ n - 1),
                           liftM  A        (form $ n -1),
                           liftM  E        (form $ n -1),
                           liftM2 Down     arbitrary          (form $ n - 1)]

    coarbitrary Top          = variant 0
    coarbitrary Bot          = variant 1
    coarbitrary (Prop p)     = variant 2  . coarbitrary p
    coarbitrary (Nom  n)     = variant 3  . coarbitrary n
    coarbitrary (SVar x)     = variant 4  . coarbitrary x
    coarbitrary (Neg  f)     = variant 5  . coarbitrary f
    coarbitrary (l   :&:  r) = variant 6  . coarbitrary l . coarbitrary r
    coarbitrary (l   :|:  r) = variant 7  . coarbitrary l . coarbitrary r
    coarbitrary (l  :-->: r) = variant 8  . coarbitrary l . coarbitrary r
    coarbitrary (l :<-->: r) = variant 9  . coarbitrary l . coarbitrary r
    coarbitrary (Diam r f)   = variant 10 . coarbitrary r . coarbitrary f
    coarbitrary (Box  r f)   = variant 11 . coarbitrary r . coarbitrary f
    coarbitrary (At   i f)   = variant 12 . coarbitrary i . coarbitrary f
    coarbitrary (Atv  x f)   = variant 13 . coarbitrary x . coarbitrary f
    coarbitrary (A f)        = variant 14 . coarbitrary f
    coarbitrary (E f)        = variant 15 . coarbitrary f
    coarbitrary (Down x f)   = variant 16 . coarbitrary x . coarbitrary f

metaprop_readShow_Formula :: (Read nom,  Show nom,  Eq nom,
                              Read prop, Show prop, Eq prop,
                              Read rel,  Show rel,  Eq rel,
                              Read var,  Show var,  Eq var)
                          => Formula nom prop rel var -> Bool
metaprop_readShow_Formula f = (\fun -> (fun f) == (fun . read . show $ f)) show

prop_readShow :: Formula NomSymbol PropSymbol RelSymbol StateVar -> Bool
prop_readShow = metaprop_readShow_Formula
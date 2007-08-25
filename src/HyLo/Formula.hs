{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLo.Formula(Formula(..), nnf, composeFold, composeMap, mapSig, freeVars,
                    --
                    prop_read, metaprop_read_Formula)

where

import Test.QuickCheck( Arbitrary(..), oneof, sized, variant )
import Control.Monad  ( liftM2 )
import Control.Applicative ( (<$>) )

import Text.Read ( Read(..) )

import Text.ParserCombinators.ReadP ( string, skipSpaces, )
import Text.ParserCombinators.ReadPrec ( ReadPrec, (<++), choice,
                                         lift, prec, pfail, reset )

import qualified Data.List as List(union, delete)

import HyLo.Signature ( HasSignature(..), emptySignature, merge,
                        addNomToSignature,
                        addPropToSignature,
                        addRelToSignature )

import HyLo.Signature.Simple ( NomSymbol, PropSymbol, RelSymbol, StateVar )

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
infix  8 :<-->:
infixr 8 :-->:

instance (Ord nom, Ord prop, Ord rel)
      => HasSignature (Formula nom prop rel var) nom prop rel where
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

instance (Show nom, Show prop, Show rel, Show var)
      => Show (Formula nom prop rel var) where
    showsPrec _ Top          = showString "true"
    showsPrec _ Bot          = showString "false"
    showsPrec _ (Prop prop)  = shows prop
    showsPrec _ (Nom  nom)   = shows nom
    showsPrec _ (SVar var)   = shows var
    --
    showsPrec _ (Neg f)      = showChar '-' . showsPrec 1 f
    --
    showsPrec p (l :&: r)    = showParen (p > 0 && p /= 2) $
                                  showsPrec 2 l     .
                                  showString " ^ "  .
                                  showsPrec 2 r
    showsPrec p (l :|: r)    = showParen (p > 0 && p /= 3) $
                                 showsPrec 3 l      .
                                 showString " v "   .
                                 showsPrec 3 r
    showsPrec p (l :-->: r)  = showParen (p > 0 && p /= 4) $
                                 showsPrec 5 l      .
                                 showString " -> "  .
                                 showsPrec 4 r
    showsPrec p (l :<-->: r) = showParen (p > 0 && p /= 6) $
                                 showsPrec 6 l      .
                                 showString " <-> " .
                                 showsPrec 6 r
    --
    showsPrec _ (Diam r f)   = showChar '<' . shows r . showChar '>' .
                                 showsPrec 1 f
    showsPrec _ (Box  r f)   = showChar '[' . shows r . showChar ']' .
                                 showsPrec 1 f
    --
    showsPrec _ (At  i f)    = shows i . showChar ':' . showsPrec 1 f
    showsPrec _ (Atv x f)    = shows x . showChar ':' . showsPrec 1 f
    --
    showsPrec _ (A f)        = showChar 'A' . showsPrec 1 f
    showsPrec _ (E f)        = showChar 'E' . showsPrec 1 f
    --
    showsPrec _ (Down x f)   = showString "down " . shows x . showString " . " .
                                 showsPrec 1 f


instance (Read nom, Read prop, Read rel, Read var)
      => Read (Formula nom prop rel var) where
    readPrec = choice [do t <- left; infixOps t,
                       do t <- paren readPrec; infixOps t]


left :: (Read nom, Read prop, Read rel, Read var)
     => ReadPrec (Formula nom prop rel var)
left = choice [
           do token "true" ; return Top,
           do token "false"; return Bot,
           Prop <$> prop,
           Nom  <$> nom,
           SVar <$> var,
           prec 9 $ do token "-"; Neg <$> readPrec,
           prec 9 $ do i <- nom; token ":"; At  i <$> readPrec,
           prec 9 $ do x <- var; token ":"; Atv x <$> readPrec,
           prec 9 $ do token "<"; r <- readPrec; token ">"; Diam r <$> readPrec,
           prec 9 $ do token "["; r <- readPrec; token "]"; Box  r <$> readPrec,
           prec 9 $ do token "A"; A <$> readPrec,
           prec 9 $ do token "E"; E <$> readPrec,
           prec 9 $ do token "down"; x <- var; token "."; Down x <$> readPrec
          ]
    where prop = do p <- readPrec; blanks; return p
          nom  = do i <- readPrec; blanks; return i
          var  = do x <- readPrec; blanks; return x

infixOps :: (Read nom, Read prop, Read rel, Read var)
         => Formula nom prop rel var
         -> ReadPrec (Formula nom prop rel var)
infixOps f = first [onPrec 4 $
                      do token "^"  ; f' <- readPrec; infixOps (f  :&: f'),
                    onPrec 3 $
                      do token "v"  ; f' <- readPrec; infixOps (f  :|: f'),
                    onPrec 2 $
                      do token "->" ; f' <- readPrec; infixOps (f :-->:f'),
                    onPrec 1 $
                      do token "<->"; f' <- readPrec; infixOps (f:<-->:f'),
                    return f
                   ]

onPrec :: Int -> ReadPrec t -> ReadPrec t
onPrec p a  = do r <- first [prec 0 $ Just <$> a,
                             prec (p - 1) $ return Nothing,
                             prec p $ Just <$> a]
                 maybe pfail return r

first :: [ReadPrec t] -> ReadPrec t
first = foldr1 (<++)

token :: String -> ReadPrec ()
token s = blanks >> lift (string s) >> blanks

blanks :: ReadPrec ()
blanks = lift skipSpaces

paren :: ReadPrec a -> ReadPrec a
paren a = do token "("; r <- reset a; token ")"; return r


composeFold :: b
               -> (b -> b -> b)
               -> (Formula nom prop rel var -> b)
               -> (Formula nom prop rel var)
               -> b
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

composeMap :: (Formula nom prop rel var -> Formula nom prop rel var)
           -> (Formula nom prop rel var -> Formula nom prop rel var)
           -> (Formula nom prop rel var -> Formula nom prop rel var)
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
mapSig _  _  _  _   Top       = Top
mapSig _  _  _  _   Bot       = Bot
mapSig _  mp _  _  (Prop p)   = Prop $ mp p
mapSig mn _  _  _  (Nom  i)   = Nom  $ mn i
mapSig _  _  _  mv (SVar x)   = SVar $ mv x
mapSig mn mp mr mv (Neg f)    = Neg  $ mapSig mn mp mr mv f
mapSig mn mp mr mv (f :&: g)  = mapSig mn mp mr mv f  :&: mapSig mn mp mr mv g
mapSig mn mp mr mv (f :|: g)  = mapSig mn mp mr mv f  :|: mapSig mn mp mr mv g
mapSig mn mp mr mv (f:-->:g)  = mapSig mn mp mr mv f :-->:mapSig mn mp mr mv g
mapSig mn mp mr mv (f:<-->:g) = mapSig mn mp mr mv f:<-->:mapSig mn mp mr mv g
mapSig mn mp mr mv (Diam r f) = Diam (mr r) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (Box  r f) = Box  (mr r) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (At   i f) = At   (mn i) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (Atv  x f) = Atv  (mv x) $ mapSig mn mp mr mv f
mapSig mn mp mr mv (A f)      = A $ mapSig mn mp mr mv f
mapSig mn mp mr mv (E f)      = E $ mapSig mn mp mr mv f
mapSig mn mp mr mv (Down  x f)= Down (mv x) $ mapSig mn mp mr mv f


freeVars :: Eq var => Formula nom prop rel var -> [var]
freeVars (SVar x)   = [x]
freeVars (Atv  x f) = [x] `List.union` freeVars f
freeVars (Down x f) = List.delete x (freeVars f)
freeVars f          = composeFold [] List.union freeVars f

---------------------------------------
-- QuickCheck stuff                   -
---------------------------------------

instance (Arbitrary nom, Arbitrary prop, Arbitrary rel, Arbitrary var)
      => Arbitrary (Formula nom prop rel var) where
    arbitrary   =  sized form
        where form    0 = oneof simple
              form    n = oneof (simple ++ complex n)
              simple    = [return Top,
                           return Bot,
                           Prop <$> arbitrary,
                           Nom  <$> arbitrary,
                           SVar <$> arbitrary]
              complex n = [Neg  <$> (form $ n-1),
                           --
                           liftM2 (:&:)    (form $ n `div` 2)
                                           (form $ n `div` 2 + n `mod` 2),
                           --
                           liftM2 (:|:)    (form $ n `div` 2)
                                           (form $ n `div` 2 + n `mod` 2),
                           --
                           liftM2 (:-->:)  (form $ n `div` 2)
                                           (form $ n `div` 2 + n `mod` 2),
                           --
                           liftM2 (:<-->:) (form $ n `div` 2)
                                           (form $ n `div` 2 + n `mod` 2),
                           --
                           liftM2 Diam     arbitrary (form $ n - 1),
                           liftM2 Box      arbitrary (form $ n - 1),
                           liftM2 At       arbitrary (form $ n - 1),
                           liftM2 Atv      arbitrary (form $ n - 1),
                           liftM2 Down     arbitrary (form $ n - 1),
                           --
                           A <$> (form $ n -1),
                           E <$> (form $ n -1)]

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

metaprop_read_Formula :: (Show nom,  Read nom,  Eq nom,
                          Show prop, Read prop, Eq prop,
                          Show rel,  Read rel,  Eq rel,
                          Show var,  Read var,  Eq var)
                      => Formula nom prop rel var -> Bool
metaprop_read_Formula f = (\fun -> (fun f) == (fun . read . show $ f)) show

prop_read :: Formula NomSymbol PropSymbol RelSymbol StateVar -> Bool
prop_read = metaprop_read_Formula
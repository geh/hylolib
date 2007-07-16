{-# OPTIONS_GHC -fglasgow-exts #-}
module Logics.HyLo.Signature.Simple(SimpleSignature,
                                    RelSymbol(..), PropSymbol(..), NomSymbol(..), StateVar(..),
                                    --
                                    prop_readShow_PropSymbol,
                                    prop_readShow_NomSymbol,
                                    prop_readShow_StateVar,
                                    prop_readShow_RelSymbol)

where

import Test.QuickCheck(Arbitrary(..), oneof, variant)
import Control.Monad(liftM)

import Logics.HyLo.Signature(Signature)


newtype PropSymbol = PropSymbol Int deriving(Eq, Ord, Arbitrary)

instance Show PropSymbol where
    showsPrec _ (PropSymbol i) = ('P':) . shows i

instance Read PropSymbol where
    readsPrec _ = readParen False $ \s -> [(PropSymbol p,t) | ('P':s') <- [s], (p,t) <- reads s']


newtype NomSymbol  = NomSymbol  Int deriving(Eq, Ord, Arbitrary)

instance Show NomSymbol where
    showsPrec _ (NomSymbol i) = ('N':) . shows i

instance Read NomSymbol where
    readsPrec _ = readParen False $ \s -> [(NomSymbol i,t) | ('N':s') <- [s], (i,t) <- reads s']


newtype StateVar   = StateVar   Int deriving(Eq, Ord, Arbitrary)

instance Show StateVar where
    showsPrec _ (StateVar i) = ('X':) . shows i

instance Read StateVar where
    readsPrec _ = readParen False $ \s -> [(StateVar x,t) | ('X':s') <- [s], (x,t) <- reads s']


data RelSymbol =    RelSymbol Int
               | InvRelSymbol Int
               deriving(Eq, Ord)

instance Show RelSymbol where
    showsPrec _ (   RelSymbol i) = ('R':)     . shows i
    showsPrec _ (InvRelSymbol i) = ('-':) . ('R':) . shows i

instance Read RelSymbol where
    readsPrec _ = readParen False $
                    \s -> [(   RelSymbol r, t) | (    'R':s') <- [s], (r,t) <- reads s'] ++
                          [(InvRelSymbol r, t) | ('-':'R':s') <- [s], (r,t) <- reads s']



type SimpleSignature = Signature NomSymbol PropSymbol RelSymbol

instance Arbitrary RelSymbol where
    arbitrary = oneof [RelSymbol`liftM` arbitrary, InvRelSymbol `liftM` arbitrary]
    --
    coarbitrary (RelSymbol    r) = variant 0 . coarbitrary r
    coarbitrary (InvRelSymbol r) = variant 1 . coarbitrary r


prop_readShow_PropSymbol :: PropSymbol -> Bool
prop_readShow_PropSymbol p = p == (read . show $ p)

prop_readShow_NomSymbol  :: NomSymbol -> Bool
prop_readShow_NomSymbol  i = i == (read . show $ i)

prop_readShow_StateVar  :: StateVar -> Bool
prop_readShow_StateVar   x = x == (read . show $ x)

prop_readShow_RelSymbol  :: RelSymbol -> Bool
prop_readShow_RelSymbol  r = r == (read . show $ r)

{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLo.Signature( Signature, emptySignature, buildSignature,
                       addNomToSignature,
                       addPropToSignature,
                       addRelToSignature, merge,
                       relSymbols, propSymbols, nomSymbols,
                       isSubsignatureOf,
                       HasSignature(..), HasVariables(..),
                       IsRelSym(..), hasInv )

where

import Data.Maybe ( isJust )

import Data.Monoid ( Monoid(..) )

import Data.Set ( Set )
import qualified Data.Set as Set

import Test.QuickCheck ( Arbitrary(..) )
import Control.Monad ( liftM3 )

import Data.Set.Arbitrary()

data Signature n p r = Sig{nomSymbols  :: Set n,
                           propSymbols :: Set p,
                           relSymbols  :: Set r}
                       deriving (Eq, Read, Show)

emptySignature :: Signature n p r
emptySignature = Sig Set.empty Set.empty Set.empty

buildSignature :: Set n -> Set p -> Set r -> Signature n p r
buildSignature = Sig

addNomToSignature :: Ord n => Signature n p r -> n -> Signature n p r
addNomToSignature (Sig ns ps rs) n = Sig (Set.insert n ns) ps rs

addPropToSignature :: Ord p => Signature n p r -> p -> Signature n p r
addPropToSignature (Sig ns ps rs) p = Sig ns (Set.insert p ps) rs

addRelToSignature :: Ord r => Signature n p r -> r -> Signature n p r
addRelToSignature (Sig ns ps rs) r = Sig ns ps (Set.insert r rs)

merge :: (Ord n, Ord p, Ord r)
      => Signature n p r
      -> Signature n p r
      -> Signature n p r
merge (Sig nl pl rl) (Sig nr pr rr) = Sig (nl `Set.union` nr)
                                          (pl `Set.union` pr)
                                          (rl `Set.union` rr)

isSubsignatureOf :: (Ord n, Ord p, Ord r)
                 => Signature n p r
                 -> Signature n p r
                 -> Bool
(Sig nl pl rl) `isSubsignatureOf` (Sig nr pr rr) = and [nl `Set.isSubsetOf` nr,
                                                        pl `Set.isSubsetOf` pr,
                                                        rl `Set.isSubsetOf` rr]

class HasSignature a n p r | a -> n, a -> p, a -> r where
    getSignature :: a -> Signature n p r

instance HasSignature (Signature n p r) n p r where
    getSignature = id

instance (Ord n, Ord p, Ord r) => Monoid (Signature n p r) where
    mempty  = emptySignature
    mappend = merge

class HasVariables a v | a -> v where
    getVariables :: a -> Set v

class Ord r => IsRelSym r where
    invRel :: r -> Maybe r

hasInv :: IsRelSym r => r -> Bool
hasInv = isJust . invRel

-- ----------------------
-- QuickCheck stuff
-- ----------------------

instance (Arbitrary n, Ord n, Arbitrary p, Ord p, Arbitrary r, Ord r)
      => Arbitrary (Signature n p r) where
    arbitrary = liftM3 buildSignature arbitrary arbitrary arbitrary
    --
    coarbitrary (Sig n p r) = coarbitrary n . coarbitrary p . coarbitrary r
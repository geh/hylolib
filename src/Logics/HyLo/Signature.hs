module Logics.HyLo.Signature(RelSymbol(..), PropSymbol(..), NomSymbol(..), StateVar(..),
                             Signature, emptySignature, buildSignature, addToSignature, merge,
                             relSymbols, propSymbols, nomSymbols, isSubsignatureOf,
                             HasSignature(..))

where

import Data.Set(Set)
import qualified Data.Set as Set(empty, insert, toAscList, fromAscList, union, mapMonotonic, isSubsetOf)

data RelSymbol = RelSymbol    String
               | InvRelSymbol String
               deriving(Eq, Ord, Show)

newtype PropSymbol = PropSymbol String deriving(Eq, Ord, Show)
newtype NomSymbol  = NomSymbol  String deriving(Eq, Ord, Show)
newtype StateVar   = StateVar   String deriving(Eq, Ord, Show)

class SignatureElement a where
    asSigElem :: a -> SigElem
    elemName  :: a -> String

instance SignatureElement RelSymbol where
    asSigElem = R
    elemName (RelSymbol    s) = s
    elemName (InvRelSymbol s) = s

instance SignatureElement PropSymbol where
    asSigElem = P
    elemName (PropSymbol s) = s

instance SignatureElement NomSymbol where
    asSigElem = N
    elemName (NomSymbol s) = s

data SigElem = R RelSymbol
             | P PropSymbol
             | N NomSymbol
             deriving(Eq, Ord, Show)

newtype Signature = Sig{unSig :: Set SigElem}

emptySignature :: Signature
emptySignature = Sig Set.empty

buildSignature :: Set RelSymbol -> Set PropSymbol -> Set NomSymbol -> Signature
buildSignature rs ps ns = Sig $ Set.mapMonotonic asSigElem rs `Set.union`
                                Set.mapMonotonic asSigElem ps `Set.union`
                                Set.mapMonotonic asSigElem ns

addToSignature :: SignatureElement a => Signature -> a -> Signature
addToSignature s e = Sig $ Set.insert (asSigElem e) (unSig s)

relSymbols :: Signature -> Set RelSymbol
relSymbols sig = Set.fromAscList [s | R s <- Set.toAscList (unSig sig)]

propSymbols :: Signature -> Set PropSymbol
propSymbols sig = Set.fromAscList [s | P s <- Set.toAscList (unSig sig)]

nomSymbols :: Signature -> Set NomSymbol
nomSymbols sig = Set.fromAscList [s | N s <- Set.toAscList (unSig sig)]

merge :: Signature -> Signature -> Signature
merge (Sig s1) (Sig s2) = Sig (s1 `Set.union` s2)

isSubsignatureOf :: Signature -> Signature -> Bool
s1 `isSubsignatureOf` s2 = unSig s1 `Set.isSubsetOf` unSig s2

class HasSignature a where
    getSignature :: a -> Signature
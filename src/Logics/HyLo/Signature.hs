module Logics.HyLo.Signature(RelSymbol(..), PropSymbol(..), NomSymbol(..), StateVar(..),
                             Signature, emptySignature, addToSignature,
                             relSymbols, propSymbols, nomSymbols, stateVars)

where

import Data.Set(Set)
import qualified Data.Set as Set(empty, insert, toAscList, fromAscList)

newtype RelSymbol  = RelSymbol  String deriving(Eq, Ord, Show)
newtype PropSymbol = PropSymbol String deriving(Eq, Ord, Show)
newtype NomSymbol  = NomSymbol  String deriving(Eq, Ord, Show)
newtype StateVar   = StateVar   String deriving(Eq, Ord, Show)

class SignatureElement a where
    asSigElem :: a -> SigElem
    elemName  :: a -> String

instance SignatureElement RelSymbol where
    asSigElem = R
    elemName (RelSymbol s) = s

instance SignatureElement PropSymbol where
    asSigElem = P
    elemName (PropSymbol s) = s

instance SignatureElement NomSymbol where
    asSigElem = N
    elemName (NomSymbol s) = s

instance SignatureElement StateVar where
    asSigElem = V
    elemName (StateVar s) = s


data SigElem = R RelSymbol
             | P PropSymbol
             | N NomSymbol
             | V StateVar
             deriving(Eq, Ord, Show)

newtype Signature = Sig{unSig :: Set SigElem}

emptySignature :: Signature
emptySignature = Sig Set.empty

addToSignature :: SignatureElement a => Signature -> a -> Signature
addToSignature s e = Sig $ Set.insert (asSigElem e) (unSig s)

relSymbols :: Signature -> Set RelSymbol
relSymbols sig = Set.fromAscList [s | R s <- Set.toAscList (unSig sig)]

propSymbols :: Signature -> Set PropSymbol
propSymbols sig = Set.fromAscList [s | P s <- Set.toAscList (unSig sig)]

nomSymbols :: Signature -> Set NomSymbol
nomSymbols sig = Set.fromAscList [s | N s <- Set.toAscList (unSig sig)]

stateVars :: Signature -> Set StateVar
stateVars sig = Set.fromAscList [s | V s <- Set.toAscList (unSig sig)]

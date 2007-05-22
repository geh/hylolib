module Logics.HyLo.Signature.Simple(SimpleSignature, 
                                    RelSymbol(..), PropSymbol(..), NomSymbol(..), StateVar(..))

where

import Logics.HyLo.Signature(Signature)

newtype PropSymbol = PropSymbol String deriving(Eq, Ord, Show)
newtype NomSymbol  = NomSymbol  String deriving(Eq, Ord, Show)
newtype StateVar   = StateVar   String deriving(Eq, Ord, Show)

data RelSymbol = RelSymbol    String
               | InvRelSymbol String
               deriving(Eq, Ord, Show)

type SimpleSignature = Signature NomSymbol PropSymbol RelSymbol
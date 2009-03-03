{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLo.Signature.String( StringSignature,
                              PropSymbol(..),
                              NomSymbol(..),
                              RelSymbol(..), inv)

where

import HyLo.Signature ( Signature, IsRelSym(..) )


newtype PropSymbol = PropSymbol String deriving(Eq, Ord, Show)

--instance Show PropSymbol where
--    showsPrec _ (PropSymbol i) = i

--instance Read PropSymbol where
--    readPrec = do 'P' <- get; PropSymbol `liftM` readPrec

newtype NomSymbol = NomSymbol String deriving(Eq, Ord)

instance Show NomSymbol where
    show (NomSymbol i) = i


--instance Read NomSymbol where
--    readPrec = (do 'N' <- get; N `liftM` readPrec)
--           <++ (do 'X' <- get; X `liftM` readPrec)

data RelSymbol =    RelSymbol String
               | InvRelSymbol String
               deriving(Eq, Ord, Show)

--instance Show RelSymbol where
--    showsPrec _ (   RelSymbol i) =  i
--    showsPrec _ (InvRelSymbol i) =  i

--instance Read RelSymbol where
--    readPrec = (do             'R' <- get;    RelSymbol `liftM` readPrec)
--           <++ (do '-' <- get; 'R' <- get; InvRelSymbol `liftM` readPrec)

inv :: RelSymbol -> RelSymbol
inv (   RelSymbol r) = InvRelSymbol r
inv (InvRelSymbol r) = RelSymbol r

instance IsRelSym RelSymbol where
    invRel = Just . inv

type StringSignature = Signature NomSymbol PropSymbol RelSymbol


{-# OPTIONS_GHC -fglasgow-exts #-}
module Logics.HyLo.Formula(Formula(..), nnf)

where

import Logics.HyLo.Signature

data Formula = Top
             | Bot
             | Prop PropSymbol
             | Nom  NomSymbol
             | SVar StateVar
             --
             | Neg  Formula
             --
             | Formula  :&:   Formula
             | Formula  :|:   Formula
             | Formula :-->:  Formula
             | Formula :<-->: Formula
             --
             | Diam RelSymbol Formula
             | Box  RelSymbol Formula
             --
             | At  NomSymbol Formula
             | Atv StateVar  Formula
             --
             | A Formula
             | E Formula
             --
             | Down StateVar Formula
             deriving(Eq, Ord, Show)

instance HasSignature Formula where
    getSignature  Top           = emptySignature
    getSignature  Bot           = emptySignature
    --
    getSignature (Prop p)       = addToSignature emptySignature p
    getSignature (Nom  n)       = addToSignature emptySignature n
    getSignature (SVar _)       = emptySignature
    --
    getSignature (Neg f)        = getSignature f
    --
    getSignature (f1 :&: f2)    = merge (getSignature f1) (getSignature f2)
    getSignature (f1 :|: f2)    = merge (getSignature f1) (getSignature f2)
    getSignature (f1 :-->: f2)  = merge (getSignature f1) (getSignature f2)
    getSignature (f1 :<-->: f2) = merge (getSignature f1) (getSignature f2)
    --
    getSignature (Diam r f)     = addToSignature (getSignature f) r
    getSignature (Box r f)      = addToSignature (getSignature f) r
    --
    getSignature (At  n f)      = addToSignature (getSignature f) n
    getSignature (Atv _ f)      = getSignature f
    --
    getSignature (A f)          = getSignature f
    getSignature (E f)          = getSignature f
    --
    getSignature (Down _ f)     = getSignature f


nnf :: Formula -> Formula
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
{-# OPTIONS_GHC -fglasgow-exts #-}
module Logics.HyLo.Formula(Formula(..), nnf)

where

import Logics.HyLo.Signature(HasSignature(..), emptySignature, merge,
                             addNomToSignature, addPropToSignature, addRelToSignature)

data Formula nom prop rel var = Top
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
             deriving(Eq, Ord, Show)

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
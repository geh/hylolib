{-# OPTIONS_GHC -fglasgow-exts #-}
module Logics.HyLo.Formula.NNF.TypeLevel

where

data Top

data Prop
data Nom
data SVar

data Neg f

data Disj
data Conj

data Diam f
data Box f
data At a f
data Down f

data Opaque

class IsSubformula  f_a a | f_a -> a

instance IsSubformula (Neg  f) f
instance IsSubformula (Diam f) f
instance IsSubformula (Box  f) f
instance IsSubformula (At a f) f
instance IsSubformula (Down f) f

class (IsSubformula f_a a, IsSubformula f_b b)
   => Replace a b f_a f_b | f_a a   b -> f_b,
                              a b f_b -> f_a,
                            f_a a f_b ->   b,
                            f_a b f_b ->   a

instance Replace a b (Neg  a) (Neg  b)
instance Replace a b (Diam a) (Diam b)
instance Replace a b (Box  a) (Box  b)
instance Replace a b (At s a) (At s b)
instance Replace a b (Down a) (Down b)

{-# OPTIONS_GHC -fglasgow-exts #-}
module Logics.HyLo.Formula.NNF.TypeLevel

where

data Top

data Prop
data Nom
data SVar

data Neg f
data (:&:) l r
data (:|:) l r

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


class AreSubformulas f_a_b a b | f_a_b -> a, f_a_b -> b

instance AreSubformulas (f :&: f') f f'
instance AreSubformulas (f :|: f') f f'

class (AreSubformulas f_a_b a b, AreSubformulas f_c_d c d)
   => Replace2 a b c d f_a_b f_c_d | f_a_b   a       b   c      d -> f_c_d,
                                     f_a_b   a       b   c  f_c_d -> d,
                                     f_a_b   a       b f_c_d    d -> c,
                                     f_a_b   a   f_c_d   c      d -> b,
                                     f_a_b f_c_d     b   c      d -> a,
                                     f_c_d   a       b   c      d  -> f_a_b,
                                     f_c_d   a       b   c  f_a_b -> d,
                                     f_c_d   a       b f_a_b    d -> c,
                                     f_c_d   a   f_a_b   c      d -> b,
                                     f_c_d f_a_b     b   c      d -> a


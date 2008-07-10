{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLo.Formula.NNF.TypeLevel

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


data Spec a = AtTop     (a (At Nom Top))
            | AtProp    (a (At Nom Prop))
            | AtNom     (a (At Nom Nom))
            --
            | AtNegTop  (a (At Nom (Neg Top)))
            | AtNegProp (a (At Nom (Neg Prop)))
            | AtNegNom  (a (At Nom (Neg Nom)))
            --
            | AtConj    (a (At Nom Conj))
            | AtDisj    (a (At Nom Disj))
            --
            | AtDiamNom (a (At Nom (Diam Nom)))
            | AtDiamF   (a (At Nom (Diam Opaque)))
            | AtBoxF    (a (At Nom (Box Opaque)))
            --
            | AtDownF   (a (At Nom (Down Opaque)))

class Specializable a where
  specialize:: a (At Nom t) -> Spec a

-- Dani: por que no anda??
instance Show (Spec a) where
    show AtTop{}     = "AtTop"
    show AtProp{}    = "AtProp"
    show AtNom{}     = "AtNom"
    --
    show AtNegTop{}  = "AtNegTop"
    show AtNegProp{} = "AtNegProp"
    show AtNegNom{}  = "AtNegNom"
    --
    show AtConj{}    = "AtConj"
    show AtDisj{}    = "AtDisj"
    --
    show AtDiamNom{} = "AtDiamNom"
    show AtDiamF{}   = "AtDiamF"
    show AtBoxF{}    = "AtBoxF"
    --
    show AtDownF{}   = "AtDownF"

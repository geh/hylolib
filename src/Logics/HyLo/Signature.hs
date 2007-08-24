{-# OPTIONS_GHC -fglasgow-exts #-}
module Logics.HyLo.Signature(Signature, emptySignature, buildSignature,
                             addNomToSignature,
                             addPropToSignature,
                             addRelToSignature, merge,
                             relSymbols, propSymbols, nomSymbols,
                             isSubsignatureOf,
                             HasSignature(..))

where

import Data.Set(Set)
import qualified Data.Set as Set(empty, insert, union, isSubsetOf)


data Signature nom prop rel = Sig{nomSymbols  :: Set nom,
                                  propSymbols :: Set prop,
                                  relSymbols  :: Set rel}

emptySignature :: Signature nom prop rel
emptySignature = Sig Set.empty Set.empty Set.empty

buildSignature :: Set nom -> Set prop -> Set rel -> Signature nom prop rel
buildSignature = Sig

addNomToSignature :: Ord nom
                  => Signature nom prop rel
                  -> nom
                  -> Signature nom prop rel
addNomToSignature (Sig ns ps rs) n = Sig (Set.insert n ns) ps rs

addPropToSignature :: Ord prop
                   => Signature nom prop rel
                   -> prop
                   -> Signature nom prop rel
addPropToSignature (Sig ns ps rs) p = Sig ns (Set.insert p ps) rs

addRelToSignature :: Ord rel
                  => Signature nom prop rel
                  -> rel
                  -> Signature nom prop rel
addRelToSignature (Sig ns ps rs) r = Sig ns ps (Set.insert r rs)

merge :: (Ord nom, Ord prop, Ord rel)
      => Signature nom prop rel
      -> Signature nom prop rel
      -> Signature nom prop rel
merge (Sig nl pl rl) (Sig nr pr rr) = Sig (nl `Set.union` nr)
                                          (pl `Set.union` pr)
                                          (rl `Set.union` rr)

isSubsignatureOf :: (Ord nom, Ord prop, Ord rel)
                 => Signature nom prop rel
                 -> Signature nom prop rel
                 -> Bool
(Sig nl pl rl) `isSubsignatureOf` (Sig nr pr rr) = and [nl `Set.isSubsetOf` nr,
                                                        pl `Set.isSubsetOf` pr,
                                                        rl `Set.isSubsetOf` rr]

class HasSignature a nom prop rel | a -> nom, a -> prop, a -> rel where
    getSignature :: a -> Signature nom prop rel

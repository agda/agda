{-# OPTIONS --rewriting #-}

module Issue8965 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

module _
  ( X00 X01 X02 X03 X04 X05 X06 X07 X08 X09
    X10 X11 X12 X13 X14 X15 X16 X17 X18 X19
    X20 X21 X22 X23 X24 X25 X26 X27 X28 X29
    X30 X31 X32 X33 X34 X35 X36 X37 X38 X39
    X40 X41 X42 X43 X44 X45 X46 X47 X48 X49
    X50 X51 X52 X53 X54 X55 X56 X57 X58 X59
    X60 X61 X62 X63 : Set)
  where

  postulate
    X  : Set
    eq : X ≡ X00
  {-# REWRITE eq #-}

  _ : X ≡ X00
  _ = refl

{-# OPTIONS --no-qualified-instances #-}

module Issue8958Open where

open import Agda.Builtin.Bool

module OpenImported where
  import Issue8958.A as A
  import Issue8958.B as B
  open A using (a)
  open B using (b)
  open B renaming (b to another)

module M (_ : Bool) where
  instance
    ff tt : Bool
    ff = false
    tt = true
  {-# INCOHERENT ff tt #-}

module Applied where
  open M true using (ff)
  open M true using (tt)

module SameOpening where
  open M true

module LetOpen where
  import Issue8958.A as A
  import Issue8958.B as B

  value : Bool
  value = let open A using (a)
              open B using (b)
          in true

module LetApply where
  value : Bool → Bool
  value b = let open M b using (ff)
                open M b using (tt)
            in true

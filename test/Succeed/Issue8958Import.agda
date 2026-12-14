module Issue8958Import where

module NamedCopy where
  import Issue8958.A as A using (a)
  private
    module Copy = A

module Qualified where
  import Issue8958.A as A using (a)
  import Issue8958.B as B using ()
  import Issue8958.B as B using (b)
  import Issue8958.B as Alias using (b)
  open B using (b)

module OpenImport where
  import Issue8958.A as A using (a)
  open import Issue8958.B as B using ()

module Submodules where
  import Issue8958.A as A using (module First)
  open import Issue8958.B as _ using (module Second)

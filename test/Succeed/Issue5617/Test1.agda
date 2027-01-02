module Issue5617.Test1 (A : Set1) where

B : Set1
B = Set
{-# WARNING_ON_USAGE B "Don't use B!" #-}

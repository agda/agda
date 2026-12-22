{-# OPTIONS --cubical-compatible --safe --no-sized-types --no-guardedness --no-irrelevance --level-universe #-}

module Agda.Builtin.String where

open import Agda.Builtin.Bool
open import Agda.Builtin.Char
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma

postulate String : Set
{-# BUILTIN STRING String #-}

primitive
  primStringUncons   : String → Maybe (Σ Char (λ _ → String))
  primStringToList   : String → List Char
  primStringFromList : List Char → String
  primStringAppend   : String → String → String
  primStringEquality : String → String → Bool
  primShowChar       : Char → String
  primShowString     : String → String
  primShowNat        : Nat → String

-- A Char is a code point, so the JS bindings split strings by code point,
-- not by UTF-16 code unit: a character outside the BMP is one Char (#8911).
{-# COMPILE JS primStringUncons = function(x) {
   if (x === "") { return z_jAgda_Agda_Builtin_Maybe["Maybe"]["nothing"]; };
   var c = String.fromCodePoint(x.codePointAt(0));
   return z_jAgda_Agda_Builtin_Maybe["Maybe"]["just"](z_jAgda_Agda_Builtin_Sigma["_,_"](c)(x.slice(c.length)));
   }
 #-}
{-# COMPILE JS primStringToList = function(x) { return Array.from(x); } #-}
{-# COMPILE JS primStringFromList = function(x) { return x.join(""); } #-}
{-# COMPILE JS primStringAppend = function(x) { return function(y) { return x+y; }; } #-}
{-# COMPILE JS primStringEquality = function(x) { return function(y) { return x===y; }; } #-}
{-# COMPILE JS primShowChar = function(x) {
    const c = x === "'" ? "\\'" : exports["primShowString"](x).slice(1, -1);
    return "'" + c + "'";
} #-}
-- Agda normalizes line separators on input. End numeric escapes with \&
-- so a following digit cannot become part of the escape.
{-# COMPILE JS primShowString = function(x) {
    const escapes = { '"': '"', '\\': '\\', '\x07': 'a', '\b': 'b', '\t': 't',
                      '\n': 'n', '\v': 'v', '\f': 'f', '\r': 'r' };
    return '"' + x.replace(/["\\\x00-\x1f\u0085\u2028\u2029]/g,
        c => '\\' + (escapes[c] || c.charCodeAt(0) + '\\&')) + '"';
} #-}
{-# COMPILE JS primShowNat = function(x) { return x.toString(); } #-}

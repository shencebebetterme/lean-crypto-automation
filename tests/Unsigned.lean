import CryptoAutomation.Bounds
open CryptoAutomation
set_option autoImplicit false

-- These products are nonlinear even when the output limit is constant.
example (x y : BitVec 16) : x.toNat * y.toNat < 2^32 := by word_bounds

example (x y : BitVec 16) :
    (x.setWidth 32 * y.setWidth 32).toNat = x.toNat * y.toNat := by word_exact

example (x y : Nat) (hx : 7 ≤ x ∧ x < 11) (hy : 5 ≤ y ∧ y ≤ 9) :
    (x - y) * x ≤ 50 := by
  word_interval (((x - y) * x : Nat) : Int) as h
  have : 0 ≤ (((x - y) * x : Nat) : Int) ∧ (((x - y) * x : Nat) : Int) ≤ 50 := h
  omega

example (x y : Nat) (hx : x < 3329) (hy : y ≤ 1664) : x*y / 2 ≤ 2768896 := by word_bounds

example (x d : Nat) (hd : 0 < d) : x % d < d := by
  word_interval ((x % d : Nat) : Int) as h
  omega

example (x : Nat) (hx : x < 2^13) :
    ((BitVec.ofNat 32 x <<< 7) >>> 7).toNat = x * 2^7 / 2^7 := by word_exact

example (x : BitVec 32) :
    ((x >>> 16).setWidth 16).toNat = x.toNat / 65536 := by word_exact

-- A zero-extended word remains positive when read as a wider signed word.
example {u v : Nat} (x : BitVec u) (h : u < v) :
    (x.setWidth v).toInt = x.toNat := by word_exact

example (x : BitVec 16) : (x.setWidth 32).toInt = x.toNat := by
  fail_if_success
    have : (x.setWidth 16).toInt = x.toNat := by word_exact
  fail_if_success
    have : (x.setWidth 32).toInt = x.toInt := by word_exact
  word_exact

-- ML-DSA adds q before subtraction to preclude underflow.
example (x y : Nat) (hx : x < 8380417) (hy : y < 8380417) :
    (BitVec.ofNat 32 x + BitVec.ofNat 32 8380417 - BitVec.ofNat 32 y).toNat =
      x + 8380417 - y := by word_exact

-- Both sides of the subtraction guard are meaningful.
example (x y : BitVec 8) (h : x.toNat < y.toNat) :
    (x-y).toNat = 256 - (y.toNat - x.toNat) := by word_exact

example (x y : BitVec 8) (h : y.toNat ≤ x.toNat) :
    (x-y).toNat = x.toNat - y.toNat := by word_exact

-- On the full domain neither discarded high bits nor underflow may disappear.
example (x y : BitVec 8) : (x*y).toNat = (x.toNat * y.toNat) % 256 := by
  fail_if_success
    have : (x*y).toNat = x.toNat * y.toNat := by word_exact
  word_simp

example (x y : BitVec 8) : (x-y).toNat < 256 := by
  fail_if_success
    have : (x-y).toNat = x.toNat - y.toNat := by word_exact
  fail_if_success
    have : (x+y).toNat = x.toNat + y.toNat := by word_exact
  fail_if_success
    have : (x.setWidth 4).toNat = x.toNat := by word_exact
  exact (x-y).isLt

-- Width zero has no unsigned value other than zero.
example (x : BitVec 0) : x.toNat = 0 := by word_bounds

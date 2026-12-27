import CryptoAutomation.Bounds
open CryptoAutomation
set_option autoImplicit false

example (x y : BitVec 16) : (x.toInt * y.toInt).natAbs ≤ 1073741824 := by
  word_interval (x.toInt * y.toInt) as h
  omega

example (x y : Int) (hx : x.natAbs < 3329) (hy : y.natAbs ≤ 1664) :
    -5537792 ≤ x * y ∧ x * y ≤ 5537792 := by
  word_interval (x*y) as h
  exact h

example (x y : Int) (hx : -3 ≤ x ∧ x ≤ 8) (hy : Interval y (-6) 1) :
    -24 ≤ (x * y + 1) / 2 ∧ (x * y + 1) / 2 ≤ 9 := by
  word_interval ((x * y + 1) / 2) as h
  exact h

example (i : Fin 128) (a : BitVec 16) :
    ((i.val : Int) * a.toNat) ≤ 8322945 := by
  word_interval ((i.val : Int) * a.toNat) as h
  omega

example (x : Int) : -(x % 3329) - 1 < 0 := by
  word_interval (-(x % 3329) - 1) as h
  omega

example (x d : Int) (hd : 0 < d) : x % d < d := by
  word_interval (x % d) as h
  omega

example (x : Int) : x = x := by
  fail_if_success word_interval (x*x) as h
  fail_if_success word_interval (x%0) as h
  rfl

abbrev Fits32 (v : Int) := -2147483648 ≤ v ∧ v < 2147483648

example (x y : BitVec 16) : Fits32 (x.toInt * y.toInt) := by word_bounds

example (x y : BitVec 16) :
    (x.signExtend 32 * y.signExtend 32).toInt = x.toInt * y.toInt := by word_exact

example (x : BitVec 32) :
    ((x.sshiftRight 16).setWidth 16).toInt = x.toInt / 65536 := by word_exact

example (x y : BitVec 16) (hx : x.toInt.natAbs < 1665) (hy : y.toInt.natAbs < 3329) :
    (x + y).toInt = x.toInt + y.toInt := by word_exact

example (x : BitVec 16) :
    (((x.signExtend 32 * (20159 : BitVec 32)).sshiftRight 16).setWidth 16 + 512).toInt =
      x.toInt * 20159 / 65536 + 512 := by word_exact

-- A narrowing cast or unchecked signed addition can genuinely wrap.
example (x y : BitVec 8) : (x+y).toInt = (x.toInt + y.toInt).bmod 256 := by
  fail_if_success
    have : (x+y).toInt = x.toInt + y.toInt := by word_exact
  word_simp

-- Sign crossings and non-negative endpoints, including possible zero.
example (a b : Int) (ha : -17 ≤ a ∧ a ≤ -2) (hb : -5 ≤ b ∧ b ≤ -1) :
    2 ≤ a*b ∧ a*b ≤ 85 := by word_bounds

example (x y : Int) (hx : 2 ≤ x ∧ x ≤ 6) (hy : -8 ≤ y ∧ y ≤ 0) :
    -48 ≤ x*y ∧ x*y ≤ 0 := by word_bounds

example (a b : BitVec 13) :
    (a.signExtend 26 * b.signExtend 26).toInt = a.toInt * b.toInt := by word_exact

example (x y : BitVec 8) :
    ((x.signExtend 16 - y.signExtend 16) * (3 : BitVec 16)).toInt =
       (x.toInt - y.toInt) * 3 := by word_exact

-- Extreme signed negation is not representable at the original width.
example (x : BitVec 8) : (-x).toInt = (-x.toInt).bmod 256 := by
  fail_if_success
    have : (-x).toInt = -x.toInt := by word_exact
  word_simp

-- The proof records a range, not a false equality between dependent operands.
example (x : BitVec 8) : x.toInt - x.toInt = 0 := by
  word_interval (x.toInt - x.toInt) as h
  have : -255 ≤ x.toInt - x.toInt ∧ x.toInt - x.toInt ≤ 255 := h
  omega

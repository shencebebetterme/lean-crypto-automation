import CryptoAutomation.Packing
import CryptoAutomation.Sequence
set_option autoImplicit false

-- The same proof handles the ML-DSA widths and a different accumulator size.
example (word : BitVec 128) (j : Nat) :
    ((word >>> (13*j)).setWidth 32 &&& BitVec.ofNat 32 (2^13-1)).toNat =
      word.toNat / (2^13)^j % 2^13 := by word_pack

example (a : BitVec 64) (x : Nat) (ha : a.toNat < 2^48) (hx : x < 2^16) :
    (((a ||| (BitVec.ofNat 64 x <<< 48)) >>> 48).setWidth 16 &&&
      BitVec.ofNat 16 (2^16-1)).toNat = x := by word_pack

example {i d x w : Nat} {a : BitVec w}
    (ha : a.toNat < 2^i) (hx : x < 2^d) (space : i+d ≤ w) :
    (a ||| (BitVec.ofNat w x <<< i)).toNat = a.toNat + 2^i*x ∧
    (a ||| (BitVec.ofNat w x <<< i)).toNat < 2^(i+d) := by word_pack

-- Constructing the mask proves a strict bound on the shift count.
example {d t : Nat} (hd : d < t) (a : BitVec 128) (j : Nat) :
    ((a >>> (d * j)).setWidth t &&& ((BitVec.ofNat t 1 <<< d) - BitVec.ofNat t 1)).toNat =
      a.toNat / (2 ^ d) ^ j % (2 ^ d) := by word_pack

example {w d : Nat} (hd : d < w) :
    (BitVec.ofNat w 1 <<< d) - BitVec.ofNat w 1 = BitVec.ofNat w (2^d - 1) := by word_pack

-- The mask does not recover a bit already discarded by a narrow cast.
example : True := by
  fail_if_success
    have : (((256 : BitVec 16) >>> 0).setWidth 8 &&& BitVec.ofNat 8 (2^9-1)).toNat =
      (256 : BitVec 16).toNat / 2^0 % 2^9 := by word_pack
  trivial

example (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 12) :
    (xs.map (12 - ·)).map (12 - ·) = xs := by
  map_step x hx
  have := h x hx
  omega

example (xs : List Nat) :
    (xs.map (· + 1)).map (· + 2) = xs.map (· + 3) := by
  map_step x hx
  rfl

example (xs : List Nat) (s : Nat) :
    (xs.map (·+1)).foldl (·+·) s = xs.foldl (fun a x => a + (x+1)) s := by
  apply CryptoAutomation.Sequence.fold_rel (R := Eq)
  · intro a b x h
    rw [h]
  · rfl

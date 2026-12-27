import CryptoAutomation.Bounds
import CryptoAutomation.Packing
import CryptoAutomation.Sequence
import CryptoAutomation.Table

/-!
A 13-bit offset coefficient from the expanded key in a packed u128 buffer. Eight coefficients
fit in a block. The coefficient can straddle two byte boundaries.
-/
namespace CaseStudies.Codec

theorem capacity : ∀ j, j < 8 → 13*j + 13 ≤ 128 := by crypto_table

theorem recover (a : BitVec 128) (j x : Nat) (hj : j < 8)
    (prefixFits : a.toNat < 2^(13*j)) (digitFits : x < 2^13) :
    (((a ||| (BitVec.ofNat 128 x <<< (13*j))) >>> (13*j)).setWidth 32 &&&
      BitVec.ofNat 32 (2^13-1)).toNat = x := by
  word_pack

/-- Change representation of a whole vector on its signed domain. -/
theorem offset_inverse (xs : List Int) (limit : Nat)
    (valid : ∀ x ∈ xs, x ≤ limit) :
    (xs.map (fun x => ((limit : Int) - x).toNat)).map (fun (y : Nat) => (limit : Int) - y) = xs := by
  map_step x hx
  have := valid x hx
  omega

/-- Canonical ML-DSA residues. The sum fits and the offset prevents
underflow before the conditional reduction. -/
theorem field_sub (x y : Nat) (hx : x < 8380417) (hy : y < 8380417) :
    (BitVec.ofNat 32 x + BitVec.ofNat 32 8380417 - BitVec.ofNat 32 y).toNat =
      x + 8380417 - y := by
  word_exact

/-- Shifting one and subtracting one used to construct the unsigned mask. -/
theorem mask {d : Nat} (hd : d < 32) :
    ((BitVec.ofNat 32 1 <<< d) - BitVec.ofNat 32 1).toNat = 2^d - 1 := by
  have fit : 2^d < 2^32 := Nat.pow_lt_pow_right (by decide) hd
  have pos : 0 < 2^d := Nat.pow_pos (by decide)
  word_exact

end CaseStudies.Codec

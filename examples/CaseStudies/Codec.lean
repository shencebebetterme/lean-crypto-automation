import CryptoAutomation.Packing
import CryptoAutomation.Sequence
import CryptoAutomation.Table

/-!
A 13-bit public-key coefficient in a packed u128 buffer. Eight coefficients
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

end CaseStudies.Codec

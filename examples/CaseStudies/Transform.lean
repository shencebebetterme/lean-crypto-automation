import CryptoAutomation.Bounds
import CryptoAutomation.Table

/-!
Signed Barrett reduction with a high-half multiply, biased rounding and
a low-half subtraction. The proof quantifies over every i16 word.
-/
namespace CaseStudies.Transform

abbrev I16 := BitVec 16
def hi (x : I16) : I16 :=
  ((x.signExtend 32 * (20159 : BitVec 32)).sshiftRight 16).setWidth 16

def estimate (x : I16) := (hi x + 512).sshiftRight 10
def reduce (x : I16) := x - estimate x * 3329

theorem estimate_exact (x : I16) :
    (estimate x).toInt = (x.toInt * 20159 / 65536 + 512) / 1024 := by
  unfold estimate hi
  word_exact

theorem centered (x : I16) :
    -1664 ≤ x.toInt - (estimate x).toInt * 3329 ∧
    x.toInt - (estimate x).toInt * 3329 ≤ 1664 := by
  rw [estimate_exact]
  have := x.le_toInt
  have := BitVec.toInt_lt (x := x)
  omega

/-- The low product itself can wrap. Collapse the nested remainder first,
then use the correlated bound on the final difference. -/
theorem reduce_exact (x : I16) :
    (reduce x).toInt = x.toInt - (estimate x).toInt * 3329 := by
  unfold reduce
  rw [BitVec.toInt_sub, BitVec.toInt_mul, Int.sub_bmod_bmod,
    show (3329 : I16).toInt = 3329 by decide]
  have := centered x
  apply Int.bmod_eq_of_le <;> omega

theorem deferred_sum (a b : BitVec 16) (ha : a.toInt.natAbs < 3329)
    (hb : b.toInt.natAbs < 3329) :
    (8 * (a.toInt * b.toInt)).natAbs < 3329 * 32768 := by
  word_bounds

/-- A public index identity for splitting adjacent 16-lane registers. -/
theorem route : ∀ i, i < 256 → 32 * (i / 32) + 16 + i % 16 < 256 := by
  crypto_table

/-- Widen the canonical unsigned operand used in a signed multiply. -/
theorem widen (x : Fin 3329) :
    ((BitVec.ofNat 16 x.val).setWidth 32).toInt = x.val := by word_exact

theorem extensions_agree (x : Fin 3329) :
    (BitVec.ofNat 16 x.val).setWidth 32 = (BitVec.ofNat 16 x.val).signExtend 32 := by
  apply BitVec.eq_of_toInt_eq
  word_exact

theorem wide_unsigned (x y : BitVec 16) :
    (x.setWidth 32 * y.setWidth 32).toNat = x.toNat * y.toNat := by word_exact

end CaseStudies.Transform

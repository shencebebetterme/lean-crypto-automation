import CryptoAutomation.Table

/-! A one-source vector shuffle. The specification uses two contiguous halves.
The implementation check uses XOR. The compiler front end and IR parser are external. -/
namespace CryptoAutomation.Shuffle

def otherHalf (i : Nat) := if i < 8 then i + 8 else i - 8

theorem xor_half : ∀ i, i < 16 → i ^^^ 8 = otherHalf i := by
  crypto_table

theorem in_range : ∀ i, i < 16 → otherHalf i < 16 := by
  crypto_table

def check (m : List Nat) : Bool :=
  m.length == 16 && (List.range 16).all fun i => m[i]? == some (i ^^^ 8)

def reads {α : Type} (m : List Nat) (x : Nat → α) (i : Nat) : Option α :=
  m[i]?.map x

/-- One table of lane identities characterizes the shuffle on arbitrary data. -/
theorem check_iff (m : List Nat) : check m = true ↔
    m.length = 16 ∧ ∀ (α : Type) (x : Nat → α) i, i < 16 →
      reads m x i = some (x (otherHalf i)) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨len, h⟩
    exact ⟨len, fun _ _ i hi => by rw [reads, h i hi, xor_half i hi]; rfl⟩
  · rintro ⟨len, h⟩
    refine ⟨len, fun i hi => ?_⟩
    simpa [reads, xor_half i hi] using h Nat id i hi

end CryptoAutomation.Shuffle

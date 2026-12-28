import CryptoAutomation.Access
import CryptoAutomation.Replay

/-!
Each 16-lane update adds an adjacent lane with wraparound. Read both
operands before writing any lane. A depth-n result has 2^n leaves if
fully expanded. The size below is a property of the expression tree,
independent of a compiler, cache policy or stopwatch.
-/
namespace CaseStudies.Fanout
open CryptoAutomation.Symbolic

def update : Write Unit Unit :=
  ⟨0, fun j => .binary () (.atLane 0 j) (.atLane 0 ((j+1)%16))⟩

def program (depth : Nat) := List.replicate depth update

def layout : Layout Unit := ⟨1, 16, (· == 0), fun _ => true⟩

theorem in_bounds (depth : Nat) (seen : List (Write Unit Unit)) :
    layout.scan seen (program depth) = true := by
  induction depth generalizing seen with
  | zero => rfl
  | succ n ih =>
    rw [program, List.replicate_succ, Layout.scan, Bool.and_eq_true]
    refine ⟨?_, ih _⟩
    have read : ∀ k, k < 16 → layout.readable seen (.atLane 0 k) = true := by
      intro k hk
      simp [Layout.readable, Layout.available, layout, hk]
    rw [Layout.safe, Bool.and_eq_true, List.all_eq_true]
    refine ⟨by decide, fun j hj => ?_⟩
    change (layout.readable seen (.atLane 0 j) &&
        layout.readable seen (.atLane 0 ((j+1)%16))) = true
    rw [Bool.and_eq_true]
    exact ⟨read j (List.mem_range.mp hj), read _ (Nat.mod_lt _ (by decide))⟩

def additions : Algebra Unit Unit Nat := ⟨fun _ => 0, fun _ x y => x + y + 1⟩

theorem tree_size (depth j : Nat) :
    run additions (fun _ _ => 0) (program depth) 0 j + 1 = 2^depth := by
  induction depth generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [program, List.replicate_succ', run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let prev := run additions (fun _ _ => 0) (program n) 0
    change prev j + prev ((j+1)%16) + 1 + 1 = _
    have left : prev j + 1 = 2^n := ih _
    have right : prev ((j+1)%16) + 1 = 2^n := ih _
    rw [Nat.pow_succ]
    omega

def add32 : Algebra Unit Unit UInt32 := ⟨fun _ => 0, fun _ x y => x + y⟩

theorem all_widths (depth width : Nat) (input : File UInt32) :
    (Replay.execute width add32 input (program depth)).read = run add32 input (program depth) :=
  Replay.read_execute ..

end CaseStudies.Fanout

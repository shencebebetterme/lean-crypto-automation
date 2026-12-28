import CryptoAutomation.Access
import CryptoAutomation.Replay

open CryptoAutomation.Symbolic

def config : Layout Nat := ⟨3, 4, (· == 0), (· < 256)⟩
abbrev Instr := Write Nat Bool

def seed : Instr := ⟨1, fun j => .copy (.atLane 0 j)⟩
def mix : Instr := ⟨1, fun j => .binary true (.atLane 1 (3-j)) (.imm 255)⟩
def copy : Instr := ⟨2, fun j => .copy (.atLane 1 j)⟩

-- The alias is safe because the old slot is initialized.
example : config.scan [] [seed, mix, copy] = true := by decide +kernel

-- Overwriting a register later cannot justify a dead read.
example : config.scan [] [mix, seed, copy] = false := by decide +kernel

-- Only the last active lane reads out of range.
example : config.scan [] [⟨1, fun j => .copy (.atLane 0 (j+1))⟩, mix] = false := by
  decide +kernel

-- Both inputs are read in the previous state, before the destination is added.
example : config.scan [] [seed, ⟨2, fun j => .binary true (.atLane 1 j) (.atLane 2 j)⟩] =
    false := by decide +kernel
example : config.scan [] [seed, ⟨3, fun _ => .copy (.imm 0)⟩] = false := by decide +kernel
example : config.scan [] [seed, ⟨2, fun _ => .copy (.imm 256)⟩] = false := by decide +kernel
example : config.scan [] [⟨1, fun _ => .copy (.imm 0)⟩, ⟨1, fun _ => .copy (.imm 255)⟩, copy] =
    true := by decide +kernel

example (a : Algebra Nat Bool Nat) (s t : File Nat) (hs : ∀ j, j < 4 → s 0 j = t 0 j)
    (width : Nat) (j : Nat) (hj : j < 4) :
    (Replay.execute width a s [seed, mix, copy]).read 2 j = run a t [seed, mix, copy] 2 j := by
  rw [Replay.read_execute]
  apply Layout.scratch_irrelevant (l := config) (w := copy) a (by decide +kernel) _ (by simp) hj
  intro i k _ hk hi
  simp [config] at hi
  subst i
  exact hs k hk
-- A small whole-tree certificate. The second operand must use the old lane.
private def expected (j : Nat) : Formula.Tree Nat Bool :=
  .bin true (.ref (0,3-j)) (.lit 255)

private theorem expanded : ∀ j, j < 4 →
    ((Formula.simulate 4 [seed, mix, copy]).read 2 j).matchesWith
      (fun _ => false) (expected j) = true := by decide +kernel

example (a : Algebra Nat Bool Nat) (s : File Nat) (j : Nat) (hj : j < 4) :
    run a s [seed, mix, copy] 2 j = a.apply true (s 0 (3-j)) (a.literal 255) := by
  have comm : Commutes a (fun _ => false) := by intro op h; contradiction
  exact Formula.output comm s (expanded j hj)

example : ((Formula.simulate 4 [seed, mix, copy]).read 2 1).matchesWith
    (fun _ => false) (expected 2) = false := by decide +kernel

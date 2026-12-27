import CryptoAutomation.Negative
import CryptoAutomation.Table

set_option autoImplicit false

-- A change in the source can make a formerly useful simp lemma redundant.
-- Require the unsolved goal even when the linter emits another message.
#crypto_reject unsolved in
theorem attempted (x : Nat) : x + 0 = 5 := by
  simp [Nat.zero_add]

-- Reusing the same name shows that the rejected declaration was discarded.
theorem attempted (x : Nat) : x + 0 = x := rfl

#crypto_reject reflexivity in
example (x y : BitVec 16) : x - y = x + y := by rfl

#crypto_reject table 7 in
example : ∀ i, i < 10 → i < 7 := by crypto_table

-- A proof which unexpectedly succeeds must be discarded as well.
/-- error: missing expected failure (unsolved goals) -/
#guard_msgs in
#crypto_reject unsolved in
theorem succeeded : 4 + 3 = 7 := rfl

theorem succeeded : 9 = 9 := rfl

/-- error: expected crypto_table failed at row 8, got crypto_table failed at row 7 -/
#guard_msgs in
#crypto_reject table 8 in
example : ∀ i, i < 10 → i < 7 := by crypto_table

/-- error: crypto_reject expects a theorem or example -/
#guard_msgs in
#crypto_reject unsolved in
def ignored := 11

/-- error: expected unsolved, reflexivity or table followed by a row -/
#guard_msgs in
#crypto_reject table in
example : True := by trivial

/-- error: expected unsolved goals, got Unknown identifier `missingName` -/
#guard_msgs in
#crypto_reject unsolved in
example : True := by exact missingName

-- A warning without a proof failure is insufficient.
/-- error: missing expected failure (unsolved goals) -/
#guard_msgs in
#crypto_reject unsolved in
example (x : Nat) : x + 0 = x := by simp [Nat.zero_add]

-- A string that looks like a failed table check lacks the table diagnostic tag.
open Lean in
elab "simulatedRow" : tactic => throwError "crypto_table failed at row 7"

/-- error: wrong diagnostic tag for crypto_table failed at row 7 -/
#guard_msgs in
#crypto_reject table 7 in
example : True := by simulatedRow

-- Resource errors cannot count as the expected rejection.
open Lean in
elab "simulatedLimit" : tactic => throwError "maximum recursion depth has been reached"

/-- error: expected unsolved goals, got maximum recursion depth has been reached -/
#guard_msgs in
#crypto_reject unsolved in
example : True := by simulatedLimit

section
set_option Elab.async false
#crypto_reject table 3 in
example : ∀ i, i < 20 → i ≠ 3 := by crypto_table
end

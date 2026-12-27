import CryptoAutomation

#crypto_audit CryptoAutomation

private theorem localResult (x : Nat) : x + 0 = x := by simp

#crypto_roots [localResult, CryptoAutomation.Packing.insert, CryptoAutomation.Table.dependent]

/-- error: crypto audit found no imported theorems under AbsentPackage -/
#guard_msgs in
#crypto_audit AbsentPackage

/-- error: crypto audit expects a theorem, got Nat.succ -/
#guard_msgs in
#crypto_roots [Nat.succ]

import CryptoAutomation.Table
set_option autoImplicit false

-- Public index checks over each supported binder.
example : ∀ i, i < 256 → (i / 32) * 32 + i % 32 = i := by crypto_table
example : ∀ i : Fin 128, i.val * 2 + 1 < 256 := by crypto_table
example : ∀ i, ∀ h : i < 3, (#[3, 5, 7] : Array Nat)[i]'h = 3 + 2*i := by crypto_table
example : ∀ d ∈ [3, 4, 6, 10, 13, 18, 20], d ≤ 32 := by crypto_table
example : ∀ i, i < 8 → ∀ j, j < 32 → i * 32 + j < 256 := by crypto_table
example : ∀ i, i < 0 → False := by crypto_table

/-- error: crypto_table failed at row 7 -/
#guard_msgs in
example : ∀ i, i < 10 → i < 7 := by crypto_table

/-- error: crypto_table failed at row 4 -/
#guard_msgs in
example : ∀ i : Fin 17, i.val ≠ 4 := by crypto_table

/-- error: crypto_table failed at row 33 -/
#guard_msgs in
example : ∀ d ∈ [18, 33, 47], d ≤ 32 := by crypto_table

/-- error: crypto_table requires a closed table after specialization -/
#guard_msgs in
example (n : Nat) : ∀ i, i < n → i < n := by crypto_table

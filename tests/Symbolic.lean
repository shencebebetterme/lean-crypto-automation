import CryptoAutomation.Replay
import CryptoAutomation.Symbolic
import CryptoAutomation.Negative
import CryptoAutomation.Table

open CryptoAutomation.Symbolic

-- The guess is deliberately unconditional. Only one tree is accepted.
abbrev T := Term Nat Nat Bool
def lhs : T := .bin true (.ref 0) (.lit 9)
def rhs : T := .bin false (.ref 1) (.ref 2)
def row : T := .bin true lhs rhs
def rules : Rules Nat Nat Bool where
  swap := id
  guess _ := some 7
  expand k := if k == 7 then row else .ref k

example : (rules.contract (.bin true rhs (.bin true (.lit 9) (.ref 0)))).name? = some 7 := by
  decide +kernel

-- Wrong noncommutative order, operation, literal, leaf kind and ref.
example : ∀ t ∈ [Term.bin true lhs (.bin false (.ref 2) (.ref 1)),
    .bin false lhs rhs, .bin true (.bin true (.ref 0) (.lit 8)) rhs,
    .bin true (.bin true (.ref 0) (.ref 9)) rhs,
    .bin true (.bin true (.ref 3) (.lit 9)) rhs],
    (rules.contract t).name? = none := by crypto_table

example : rules.contract lhs = lhs := by rfl

def file : File T := fun i j => .ref (4*i+j)
def write : Write Nat Bool := ⟨1, fun j => .copy (.atLane 1 (3-j))⟩

example : ∀ i, i < 4 →
    (run rules.algebra file [write] 1 i).name? = some (7-i) ∧
    (run rules.algebra file [write] 2 i).name? = some (8+i) := by crypto_table

-- The unmodified lane is wrong only at the end of this permutation.
#crypto_reject table 3 in
example : ∀ i, i < 4 → (run rules.algebra file [write] 1 i).name? =
    some (if i < 3 then 7-i else 7) := by crypto_table
-- Reads below and beyond the cached prefix have identical semantics.
example : ∀ n, n < 6 → ∀ i : Fin 4,
    ((Replay.execute n rules.algebra file [write]).read 1 i.val).name? = some (7-i.val) := by
  crypto_table

example (width : Nat) : (Replay.execute width rules.algebra file [write]).read =
    run rules.algebra file [write] := Replay.read_execute _ _ _ _

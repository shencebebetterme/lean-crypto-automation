import CryptoAutomation.Symbolic
import CryptoAutomation.Table

/-!
Four packed words. Two registers contain inputs and a third register is
scratch. The last instruction shuffles one register in place. Its source
must be read before any lane of the destination is overwritten.
-/
namespace CaseStudies.Registers
open CryptoAutomation.Symbolic

abbrev W := BitVec 16
inductive Op where
  | add | sub
  deriving DecidableEq, Repr

inductive Key where
  | input (reg lane : Nat)
  | sum (lane : Nat)
  | diff (lane : Nat)
  deriving DecidableEq, Repr

abbrev T := Term Key W Op

def machine : Algebra W Op W where
  literal := id
  apply
    | .add => (· + ·)
    | .sub => (· - ·)

def value (inputs : File W) : Key → W
  | .input i j => inputs i j
  | .sum j => inputs 0 j + inputs 1 j
  | .diff j => inputs 0 j - inputs 1 j

def rules : Rules Key W Op where
  swap o := o == .add
  guess
    | .bin .add (.ref (.input _ j)) _ => some (.sum j)
    | .bin .sub (.ref (.input _ j)) _ => some (.diff j)
    | _ => none
  expand
    | .input i j => .ref (.input i j)
    | .sum j => .bin .add (.ref (.input 0 j)) (.ref (.input 1 j))
    | .diff j => .bin .sub (.ref (.input 0 j)) (.ref (.input 1 j))

theorem valid (inputs : File W) : rules.Valid machine (value inputs) where
  comm := by
    intro o h x y
    cases o with
    | add => exact BitVec.add_comm x y
    | sub => contradiction
  meaning := by intro k; cases k <;> rfl

def names : File T := fun i j => .ref (.input i j)

def program : List (Write W Op) :=
  [⟨2, fun j => .binary .add (.atLane 1 j) (.atLane 0 j)⟩,
   ⟨0, fun j => .binary .sub (.atLane 0 j) (.atLane 1 j)⟩,
   ⟨0, fun j => .copy (.atLane 0 (3-j))⟩]

theorem checked : ∀ j, j < 4 →
    (run rules.algebra names program 2 j).name? = some (.sum j) ∧
    (run rules.algebra names program 0 j).name? = some (.diff (3-j)) := by
  crypto_table

theorem butterfly (inputs : File W) (j : Nat) (hj : j < 4) :
    run machine inputs program 2 j = inputs 0 j + inputs 1 j ∧
    run machine inputs program 0 j = inputs 0 (3-j) - inputs 1 (3-j) :=
  ⟨output_eq (valid inputs) names program 2 j (.sum j) (Term.name?_eq.mp (checked j hj).1),
   output_eq (valid inputs) names program 0 j (.diff (3-j)) (Term.name?_eq.mp (checked j hj).2)⟩

end CaseStudies.Registers

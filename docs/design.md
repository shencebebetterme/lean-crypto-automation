# Design and proof boundary

## Signed arithmetic

[Interval.lean](../CryptoAutomation/Interval.lean) represents a closed interval
as `Interval x lo hi`. Leaves are precise constants, the full mathematical
range of a type, or local invariants. Typical local facts have the forms
`lo ≤ x ∧ x ≤ hi`, `x.natAbs < k`, `x.natAbs ≤ k` or `Interval x lo hi`.
The tactic accepts signed `BitVec.toInt` and natural casts of `BitVec.toNat`
and `Fin.val` to `Int`.

[Bounds.lean](../CryptoAutomation/Bounds.lean) traverses an elaborated
integer expression and applies a proof rule for each node. It handles
addition, subtraction, negation, multiplication, floor division by a
positive integer, and the remainder by a positive integer. The sign of a
symbolic divisor must be supplied in the local context. Both endpoints
of a product come from the four corner products. This avoids a sign
assumption on the operands.

`word_interval (x*y) as h` adds the lower and upper inequalities as one
conjunction. Closed endpoints are normalized to numerals before `omega`
sees them. Lean checks that the new type is definitionally equal to the
type of the proof. `word_bounds` gathers relevant expressions from a
comparison, a conjunction of comparisons or a comparison on `natAbs`,
and invokes `omega` after adding the interval facts.

`word_simp` uses the signed semantics of bit-vector operations. A balanced
remainder vanishes only when `Int.bmod_eq_of_le` applies. This requires
proving the lower and upper limits of the signed destination. `word_exact`
additionally requires the resulting equality to close.

## Unsigned arithmetic

Natural-number terms enter the same interval domain through a cast to
`Int`. For a natural `x`, the tactic recognizes `x < n`, `x ≤ n`,
`l ≤ x ∧ x < n` and `l ≤ x ∧ x ≤ n`. It also handles natural products
and quotients inside a cast. The natural subtraction rule clips both
endpoints at zero. The typed bound on the goal stays separate from the
signed or unsigned representation of any source word.

A width-$w$ subtraction in the actual word has a different rule. When
$y > x$ the unsigned output represents $2^w-(y-x)$. Otherwise it is
$x-y$. The simplifier keeps the conditional whenever neither order
can be proved. Addition, multiplication, left shift and narrowing
preserve the remainder unless a bound justifies discarding it.

```lean
import CryptoAutomation

example (x y : BitVec 8) (h : x.toNat < y.toNat) :
    (x-y).toNat = 256 - (y.toNat - x.toNat) := by
  word_exact

example (x y : Nat) (hx : 7 ≤ x ∧ x < 11) (hy : 5 ≤ y ∧ y ≤ 9) :
    (x-y) * x ≤ 50 := by
  word_bounds
```

When a word is **strictly** widened using `setWidth`, the new sign bit
is clear. Reading it with `toInt` yields its old `toNat`. At equal width
the sign bit could already be set. A [regression test](../tests/Unsigned.lean)
requires the generalization to fail. These lemmas concern Lean bit-vector
semantics. Language-specific shift and overflow conditions still need to
be checked at the client boundary.

### A useful limit

Interval arithmetic forgets correlations. Subtracting an 8-bit signed
variable from itself gives the interval $[-255,255]$ by independent
endpoint arithmetic. Linear arithmetic can still prove the expression is
zero. The [Barrett example](../examples/CaseStudies/Transform.lean) shows
a more important case. The rounded quotient and input are correlated.
The proof first exposes the exact quotient, then uses a separate linear
argument for the final centered interval. The intermediate product can
wrap, so a modular identity is needed before applying a no-wrap lemma.

## Packing

[Packing.lean](../CryptoAutomation/Packing.lean) separates three requirements
for insertion by shift and bitwise OR.

* The accumulator is below $2^i$, so it has no occupied bits above the
  insertion boundary.
* The digit is below $2^d$.
* The insertion ends within the word, $i+d\leq w$.

Reading the digit back requires the cast width to be at least $d$.
When the mask itself is constructed as `(1 << d) - 1` at width $t$,
`computed_mask` and `digit_computed` require the stricter $d < t$.
This rules out an out-of-range shift in the modeled code.
`word_pack` tries a focused rule and discharges its obligations with local
facts or Presburger arithmetic. It can be used after unfolding a thin
wrapper around one of the supported word expressions.

## Finite tables

[Table.lean](../CryptoAutomation/Table.lean) turns a bounded universal
statement into an equality about `List.all`. There are rules for natural
ranges, dependent bounds, `Fin n`, and list membership. The check must be
closed. Specialize a parameter set with `cases` before invoking the tactic
if its values determine the table.

The proof uses kernel reduction. On failure only, a second pass evaluates
`List.find?` on the negated row test and reports the first failing **value**.
For a range this coincides with the index. A nested predicate reports the
outer failing value. The diagnostic can be unavailable if reduction
itself runs out of resources. The tactic targets small public tables.

## Sequence refinement

[Sequence.lean](../CryptoAutomation/Sequence.lean) offers two forms of
composition. `map_step x hx` retains the fact that `x` came from the input
list. This allows inverses that are valid only over a bounded domain.
`fold_rel` lifts a relation between two accumulator states through a list
of encoded inputs. `fold_map_eq` specializes the equality case where both
implementations receive the same encoded data.

## Testing generated terms

[Negative.lean](../CryptoAutomation/Negative.lean) runs a single theorem or
example in a saved Lean command state. It collects both synchronous and
asynchronous messages, then restores the state even when the command fails.
This permits reusing the same theorem name in multiple tests.

```lean
#crypto_reject reflexivity in
theorem candidate (x y : BitVec 16) : x - y = x + y := by rfl

#crypto_reject unsolved in
theorem candidate (x : Nat) : x + 0 = 5 := by simp

theorem candidate (x : Nat) : x + 0 = x := rfl
```

For source translation tests, first compile the unchanged proof. Then
change a temporary input expression, regenerate its definition and place
the guard around the relevant unchanged theorem. In the codec a changed
shift leaves an equality between different words. In the transform a
changed shuffle selector can move the first failing lane.

| Mode | Required diagnostic |
|---|---|
| `unsolved` | Lean's `Tactic.unsolvedGoals` message kind |
| `reflexivity` | The pinned Lean version's message for a definitional mismatch from `by rfl` |
| `table n` | The `CryptoAutomation.tableFailure` tag and the exact value `n` |

Another error fails the check. The one allowed companion is the unused
simp-argument lint, since a changed input may remove the subterm a lemma
used to simplify. That lint alone cannot satisfy a guard. The
[tests](../tests/Negative.lean) exercise success, failure at the wrong row,
a matching string with the wrong tag and resource-limit diagnostics.

A passing guard only establishes that the selected proof failed as
expected. It makes no claim that a proposition is false. The command
is for trusted regression fixtures. Restoring Lean's command state cannot
undo external effects such as file writes performed by arbitrary tactics.

## Auditing

[Audit.lean](../CryptoAutomation/Audit.lean) looks up imported modules by
**module name**. A private theorem generated by a matching module is
included even when its declaration name starts with a private prefix.
Each requested module prefix must contain at least one imported theorem.
Use a separate audit file that imports the root of the package.

```lean
#crypto_audit CryptoAutomation
#crypto_roots [CryptoAutomation.Interval.mul, CryptoAutomation.Packing.read_insert]
```

The module command rejects new axiom declarations in the selected modules.
Both commands check transitive theorem dependencies against `propext`,
`Classical.choice` and `Quot.sound`. The explicit-root command also checks
theorems declared earlier in the current file. The
[negative controls](../tests/forbidden.sh) create a disposable foreign
axiom and confirm detection through a private downstream theorem.

This audit checks theorem dependencies. It cannot determine whether a
specification matches an external implementation or whether a proposition
is useful. [The test script](../scripts/check.sh) also invokes Lean's
replay checker and exports a focused proof closure to an independent kernel.
Running counters and smoke tests are separate evidence from these proofs.

## Symbolic execution and cut points

[Symbolic](../CryptoAutomation/Symbolic.lean) runs the same list of lane
writes over two algebras. The concrete algebra computes words. The
symbolic algebra builds expressions and tries to replace each result by
a short name. Every write reads all source lanes in the old file. This
matters when an instruction overwrites one of its own inputs.

A client supplies three things in `Rules`.

* `swap` marks commutative operations. `Valid.comm` requires a proof for
  each marked operation, so a subtraction cannot be swapped by accident.
* `expand` gives one expression per name. `Valid.meaning` relates one
  expansion to the client's independent interpretation of the name.
* `guess` proposes a name for a new expression. A bad guess needs no
  proof. `contract` retains the entire expression unless it matches the
  expansion, up to the permitted swaps.

`Term.matchesWith_sound` proves the local comparison, `Rules.contract_sound`
justifies each replacement, and `Hom.run_eq` lifts the result through all
writes. The final `output_eq` consumes a certificate naming the last value
at a requested slot and lane. The [register example](../examples/CaseStudies/Registers.lean)
checks four public indices once and instantiates the certificate for
arbitrary 16-bit inputs. [Tests](../tests/Symbolic.lean) deliberately use
a guess that always returns the same name.

The register file uses natural-number indices. Clients are responsible
for bounding physical addresses, assigning non-overlapping storage slots
when appropriate and relating a machine instruction to a lane write.
Expansion matching is structural. It does not search for associativity,
distributivity or an alternative expression for an instruction. Deep
unmatched trees can be costly, especially for commutative operations.

Short programs can use [`Formula.output`](../CryptoAutomation/Replay.lean)
without choosing any intermediate names. Leaves are initial slot/lane
pairs or literals. Matching the full result to an expected expression
proves that equality for arbitrary input files. The client still has to
supply the commutativity proof for any enabled operand swaps.

## Reading only initialized lanes

[Access](../CryptoAutomation/Access.lean) adds an optional physical layout
to the functional register file. A layout fixes a slot count, a common lane
width, input slots and a predicate on immediate values. The scan maintains
the reversed list of earlier writes. On each write it checks the destination
and every operand against the old file, then adds the new destination.
`Layout.scan_at` exposes the condition at any prefix. `Layout.origin` gives
the lane bound, slot bound and either an initial input or an earlier write.

`Layout.Agree.write` relates two executions that agree only on initialized
lanes. Induction gives `Layout.scratch_irrelevant` for every written
destination and arbitrary initial scratch data. [The tests](../tests/Access.lean)
include an invalid source whose result is overwritten. Equality of final
outputs alone could miss it. The check assumes whole-register writes.
Clients model partial updates by reading old lanes explicitly or dividing
registers into smaller slots. Aliased addresses, alignment and the mapping
from machine code to these slots are external obligations.

## Reusing a computed row

The meaning of `run` is a left fold of functional updates. Repeated
reads of a destination can recompute its source tree. [Replay](../CryptoAutomation/Replay.lean)
stores the first `width` lanes at each write and keeps the original
function for any other index. `Replay.read_execute` proves equality with
`run` at every slot and lane, for every program and width, including zero.
Bind the returned `State` once before reading several lanes. This lets
compiled Lean reuse the row across the whole scan. Cache width controls
cost only. It cannot justify a physical access outside a register.
See the [16-lane workload and raw results](benchmark.md).

## Check the actual export

The pinned exporter can print a panic for an unknown root and still
return success with a valid, incomplete stream. [The replay gate](../scripts/replay.py)
rejects exporter diagnostics and reads the versioned name table in the
temporary export. It requires a theorem declaration for every distinct
root before passing the same file to Nanoda. A definition, a dependency
mention or a quoted identifier containing a dot cannot stand in for a
requested theorem. The gate supports ordinary dot-separated names.

[The regression tests](../tests/replay_test.py) include a real request
with one valid and one missing declaration. They also simulate a panic
with exit status zero and a syntactically valid partial export.

# Lean Crypto Automation

[![Verification](https://github.com/shencebebetterme/lean-crypto-automation/actions/workflows/ci.yml/badge.svg)](https://github.com/shencebebetterme/lean-crypto-automation/actions/workflows/ci.yml)
[中文导读](docs/zh.md) · [Design and limits](docs/design.md) · [Executable examples](examples/CaseStudies)

A small Lean 4 library for the obligations that recur in word-level
cryptographic implementations. It infers signed and unsigned bounds,
proves when word operations are exact, checks finite layout tables and
lifts local equalities through a sequence. The library needs only the
pinned Lean 4.35.0 toolchain.

```lean
import CryptoAutomation

example (x y : BitVec 16) :
    (x.signExtend 32 * y.signExtend 32).toInt = x.toInt * y.toInt := by
  word_exact

example (x : BitVec 32) :
    ((x.sshiftRight 16).setWidth 16).toInt = x.toInt / 65536 := by
  word_exact

example (x y : BitVec 16) :
    (x.setWidth 32 * y.setWidth 32).toNat = x.toNat * y.toNat := by
  word_exact

example : ∀ i, i < 256 → 32 * (i / 32) + 16 + i % 16 < 256 := by
  crypto_table
```

The tactics build ordinary proof terms. CI checks their transitive axioms,
replays the modules with `leanchecker` and exports the three worked examples
and core lemmas to [Nanoda](https://github.com/ammkrn/nanoda_lib), an
independent kernel written in Rust.

## Pick a tool

| Goal | Entry point | Worked example |
|---|---|---|
| Recover a field after shift, OR, cast and mask | `word_pack` | [13-bit coefficient](examples/CaseStudies/Codec.lean) |
| Learn the interval of an integer expression | `word_interval (a * b) as h` | [Signed and unsigned inputs](tests/Bounds.lean) |
| Prove a nonlinear range goal | `word_bounds` | [Eight deferred products](examples/CaseStudies/Transform.lean) |
| Normalize a signed or unsigned expression and expose possible wrap | `word_simp` | [Overflow controls](tests/Bounds.lean) |
| Check whether unsigned subtraction can underflow | `word_exact` | [Field subtraction and mask construction](examples/CaseStudies/Codec.lean) |
| Close a word equality with checked side conditions | `word_exact` | [Barrett quotient](examples/CaseStudies/Transform.lean) |
| Check every public index and report a failing row | `crypto_table` | [Nat, Fin, dependent and list binders](tests/Tables.lean) |
| Reduce a map equality to a reachable element | `map_step x hx` | [Signed offset conversion](examples/CaseStudies/Codec.lean) |
| Lift a simulation or equality through a fold | `Sequence.fold_rel`, `Sequence.fold_map_eq` | [Generic statements](CryptoAutomation/Sequence.lean) |
| Certify lane writes with symbolic intermediates | `Symbolic.output_eq` | [In-place shuffle](examples/CaseStudies/Registers.lean) |
| Check that a changed source expression breaks the intended proof | `#crypto_reject` | [Isolated failure cases](tests/Negative.lean) |
| Check dependencies on axioms | `#crypto_audit`, `#crypto_roots` | [Library gate](tests/Audit.lean) |

For example, `word_interval` derives $[-24,9]$ for the following expression.
The left endpoint uses floor division on negative integers.

```lean
open CryptoAutomation

example (x y : Int) (hx : -3 ≤ x ∧ x ≤ 8) (hy : Interval y (-6) 1) :
    -24 ≤ (x * y + 1) / 2 ∧ (x * y + 1) / 2 ≤ 9 := by
  word_interval ((x * y + 1) / 2) as h
  exact h
```

For unsigned subtraction, a missing order hypothesis matters. On an
8-bit word, subtracting 1 from 0 gives 255. The tactic preserves that
case. These [negative controls](tests/Unsigned.lean) also check narrowing,
multiplication overflow and the sign bit at equal widths.

For a false finite goal such as `∀ i, i < 10 → i < 7`, the diagnostic is
`crypto_table failed at row 7`. The failing row is computed only after a
proof attempt fails. The proof of a true table uses `decide +kernel`.

## Check the failure as well

For a regression test, require a diagnostic at a particular row. This
example compiles only when the failed check has the expected row and
diagnostic tag. The rejected theorem is discarded.

```lean
#crypto_reject table 7 in
example : ∀ i, i < 10 → i < 7 := by crypto_table
```

Use `#crypto_reject unsolved` for a residual proof goal, or
`#crypto_reject reflexivity` for a failed `by rfl`. An unrelated compiler
error or an unexpected success fails the test. See the [design note](docs/design.md)
for the diagnostic boundary and the two source translation use cases.

## Run or depend on the package

Install [elan](https://github.com/leanprover/elan). From a Git clone on Linux,
use the following commands. The full suite also uses Python 3.10+, Git, Bash
and `sha256sum` for snapshot tests.

```sh
lake build
scripts/check.sh
```

For a sibling checkout, add the following to your `lakefile.toml`, run
`lake update` and write `import CryptoAutomation` in your Lean file.
[examples/](examples) is a separate Lake package using this interface.

```toml
[[require]]
name = "lean-crypto-automation"
path = "../lean-crypto-automation"
```

If a build environment cannot read a private sibling repository,
[scripts/vendor.py](scripts/vendor.py) exports just the library and its
Lake configuration from a committed Git revision.

```sh
python3 scripts/vendor.py ../my-project
python3 scripts/vendor.py ../my-project --check
```

Use `path = "vendor/lean-crypto-automation"` in that project. The recorded
revision and SHA-256 manifest let reviewers check the dependency from a
clean checkout. The exporter refuses to overwrite edited library files.

## Where the rules came from

* [RustCrypto ML-DSA Codec](https://github.com/shencebebetterme/rustcrypto-ml-dsa-codec-lean)
  motivated the packing theorem for both directions of a u128 codec,
  unsigned subtraction and `map_step` for signed fields and dense hints.
* [RustCrypto ML-KEM NTT](https://github.com/shencebebetterme/rustcrypto-ml-kem-ntt-lean)
  uses the signed rules for widened multiplication and reduction, table
  certificates for SIMD routing, and a fold lemma for source refinement.

Both projects run the module audit in CI. The [standalone examples](examples)
are self-contained and do not need access to either project. These tools
prove facts about the Lean definitions they receive. Source correspondence
and application-specific invariants remain obligations of the client.

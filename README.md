# Lean Crypto Tactics

Use Lean 4 tactics to verify fixed-width arithmetic, register operations and SIMD lane layouts against a specification.

[中文导读](docs/zh.md) · [Choose a tactic](#pick-an-entry-point) · [Design notes](docs/design.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **The RGBA round trip restores all 64 bytes, even though the packer puts 32 in the wrong rows.**

In the [faulty build](examples/pixels/pixels.c), packing and unpacking each swap the middle two rows of a 4×4 tile.
Use the Lean register interpreter to check both directions of a SIMD rewrite against the layout another reader expects.

## A round trip can hide a row swap

With Lean 4.35.0, Lake and Python 3.10+ installed, run the [offline checker](scripts/pixels.py)
from the repository root. Replaying the archived captures requires no C compiler or extra Python packages.

```sh
lake build CryptoAutomation.Pixels
python3 -S scripts/pixels.py examples/pixels/top.json

# Counterexample, expected exit 1
python3 -S scripts/pixels.py examples/pixels/swapped.json
```

The packer interleaves four color planes into four rows. The independent decode test
feeds the unpacker reference rows. The round trip feeds it the packer’s own output.

| Clang capture | `packed_errors` | `decoded_errors` | `restored_errors` | Exit |
| --- | ---: | ---: | ---: | ---: |
| [Top down](examples/pixels/top.json) | 0 | 0 | 0 | 0 |
| [Swapped rows, top down required](examples/pixels/swapped.json) | 32 | 32 | 0 | 1 |
| [Bottom up](examples/pixels/bottom.json) | 0 | 0 | 0 | 0 |

The first `pack_origin_mismatch` is at **register 1, lane 0**.
In zero-based `[row, column, channel]` coordinates the expected source is `[1, 0, 0]`.
The program reads `[2, 0, 0]`, the red component one row below. Check the row selection
in both functions before accepting the rewrite.

### What the coordinates prove

Each function uses eight two-input LLVM shuffles and four stores.
The [Lean interpreter](CryptoAutomation/Pixels.lean) follows the source of all 64 positions.
The `run_map` theorem lifts that check to arbitrary pixel values, including repeated values.
For a correct layout, `Correct.routes` gives each read in both directions and
`Correct.inverse` proves both inverse laws for every four-register input of width 16.

In all three captures, `PixelReplay.measured` proves that the recorded CPU outputs match
the extracted programs. For the swapped capture, `PixelReplay.violates` proves the layout
contract fails and `PixelReplay.stillRestores` proves that **every** tile survives the round trip.

### Save and replay the certificates

```sh
lake build CryptoAutomation.Pixels
out=$(mktemp -d)
for name in top bottom swapped; do
    expected=0
    if [ "$name" = swapped ]; then expected=1; fi
    for mode in --write --verify; do
        rc=0
        python3 -S scripts/pixels.py "examples/pixels/$name.json" "$mode" "$out/$name.lean" || rc=$?
        test "$rc" = "$expected" || exit 1
    done
done
```

The JSON verdict uses exit 0 for a certified layout and 1 for a certified discrepancy.
The latter includes counts and the first offset in the failed comparison. Exit 2 covers
malformed or unsupported input, mismatched certificates and tool or file errors.
`--write` requires a new path. `--verify` compares every byte against regenerated
source including the input SHA-256, then sends only that source to Lean with `--trust=0`.

Each `rgba-tile-v1` JSON file contains the row convention (`bottom_up`),
LLVM lines (`llvm`) and four blocks of four lowercase hex strings, each
encoding 16 bytes. `input` holds the planes, `packed` the encoder output,
`decoded` the decoder output on independently interleaved rows and
`restored` the decoder output on `packed`. The checker accepts
up to 64 KiB and the pinned module shape with at most 16 shuffles per
function. Each output pointer receives one aligned store. The proof
assumes distinct, valid destinations and trusts decoding and capture.
It covers the extracted programs. Compilation, the ABI and machine code
remain outside the theorem.

### Capture new CPU observations

Optional x86-64 Linux recapture uses Lean 4.35.0's Clang 23.1.0, a C11
host `cc` (tested with GCC 11.5.0) and Python 3.10+ with no extra packages.

```sh
out=$(mktemp -d)
python3 -S scripts/capture_pixels.py "$out/fresh"
for name in top bottom swapped; do
    cmp "examples/pixels/$name.json" "$out/fresh/$name.json" || exit 1
done
```

The [capture script](scripts/capture_pixels.py) compiles the archived IR
and links a [separate driver](examples/pixels/driver.c). Scalar indexing
checks 259 tiles per build, or 149,184 output bytes. The injected swap
changes 8,224 packed bytes and 8,224 independently decoded bytes.
Two inputs have equal middle rows and hide every byte difference.
[Offline tests](tests/pixels.py) also try all 7,936 single mask-entry
substitutions of the top-down graph in the Python diagnostic and replay
all three freshly issued certificates with `leanchecker` and Nanoda.

## Check an actual Clang shuffle

The [C example](examples/shuffle/halves.c) compiles to one LLVM `shufflevector`.
Its mask should exchange two eight-byte halves. A second build reads lane 1
twice, so the first disagreement is at output 8. The [proof](CryptoAutomation/Shuffle.lean)
relates the XOR check to contiguous half selection for arbitrary input values.

```sh
lake build
out=$(mktemp -d)
python3 scripts/shuffle.py examples/shuffle/halves.ll --write "$out/Halves.lean"
python3 scripts/shuffle.py examples/shuffle/halves.ll --verify "$out/Halves.lean"
python3 scripts/shuffle.py examples/shuffle/duplicate.ll  # exit 1
python3 tests/shuffle.py --compiler
```

The first three checks run offline on the included IR. Exit 0 means the exact
mask passed, 1 reports a kernel-checked lane witness, and 2 covers unsupported
IR, I/O, stale proof or tool failure. Verification checks the input SHA-256
and the whole proof by regenerating the file, then sends only regenerated
source to Lean. Even a whitespace change requires a fresh certificate.

The optional last test uses the Lean 4.35.0 Clang on x86-64 Linux and a host
C compiler. It regenerates both IR files, compiles them and compares all
8,192 output bytes to a rotation reference. The proof concerns the decoded
mask. The restricted text reader trusts the IR scaffold and accepts only
the example function shape. It does not verify compilation or machine code.

## An out-of-range lane

**A 16-lane shuffle passes the first eight checks. What happens at lane 8?**

```lean
import CryptoAutomation

-- Exchange the two 8-lane halves of a register.
example : ∀ i, i < 16 → (i ^^^ 8) < 16 := by crypto_table

-- Replacing XOR with addition sends lane 8 to index 16.
#crypto_reject table 8 in
example : ∀ i, i < 16 → i + 8 < 16 := by crypto_table
```

Both examples belong in CI. The first produces a kernel-checked proof. The
second compiles only if Lean reports the expected failing row. A typo, a
timeout or a proof that unexpectedly succeeds will fail the test.

## From one word to a whole register file

```lean
example (x y : BitVec 16) :
    (x.signExtend 32 * y.signExtend 32).toInt = x.toInt * y.toInt := by
  word_exact

example (x : BitVec 32) :
    ((x.sshiftRight 16).setWidth 16).toInt = x.toInt / 65536 := by
  word_exact
```

The first proof requires a bound on a signed product. The second combines
a shift, floor division and narrowing. [Overflow tests](tests/Unsigned.lean)
show which facts stop being true if a cast is too narrow.

For larger programs, [the register example](examples/CaseStudies/Registers.lean)
computes a sum and a difference, then reverses a register in place. A
symbolic run checks the public lane indices once. Its theorem applies to
**every input word**. Three decisions keep the checker small.

* **Allow bad guesses.** Any heuristic may suggest a name for a partial
  result. [`Rules.contract_sound`](CryptoAutomation/Symbolic.lean) requires a
  matching expansion and proofs for allowed operand swaps. A wrong guess
  leaves the expression intact.
* **Check every read.** [`Layout.scan`](CryptoAutomation/Access.lean) checks
  the old file before making the destination available, even for dead
  writes. [`scratch_irrelevant`](CryptoAutomation/Access.lean) proves that
  changing initial scratch values preserves every written output lane.
* **Reuse computed rows.** [`Replay.read_execute`](CryptoAutomation/Replay.lean)
  proves equality with the direct interpreter for any cache width, including
  zero. At depth 12 the [16-lane example](docs/benchmark.md) has 65,520
  additions in its expanded trees and 192 stored lane results. Shallow
  examples show when caching costs more than it saves.

## Pick an entry point

Use this Lean 4 library to prove fixed-width arithmetic, check register programs and test
implementation changes against a specification. Start with [four worked examples](examples/CaseStudies).
The library grew out of the [RustCrypto ML-DSA codecs](https://github.com/shencebebetterme/lean-ml-dsa-codec)
and [ML-KEM transforms](https://github.com/shencebebetterme/lean-ml-kem-ntt).
**Lean 4.35.0 is the only library dependency.**

| Goal | Tool | Example |
| --- | --- | --- |
| Round-trip a shifted, masked field across a cast | `word_pack` | [13-bit coefficient in a u128](examples/CaseStudies/Codec.lean) |
| Find or prove a nonlinear interval | `word_interval`, `word_bounds` | [Eight deferred products](examples/CaseStudies/Transform.lean) |
| Expose wrap conditions or discharge a word equality | `word_simp`, `word_exact` | [Signed products](tests/Bounds.lean) and [underflow](tests/Unsigned.lean) |
| Check a public table and identify the first failing row | `crypto_table` | [Nat, Fin, dependent and list binders](tests/Tables.lean) |
| Prove a loop invariant or a reachable map equality | `Sequence.fold_rel`, `map_step` | [Sequence lemmas](CryptoAutomation/Sequence.lean) |
| Compare a short program to an expression over the initial file | `Formula.output` | [Whole-tree certificate](tests/Access.lean) |
| Lift a symbolic certificate to arbitrary data | `Symbolic.output_eq` | [Shuffle with aliasing](examples/CaseStudies/Registers.lean) |
| Detect uninitialized reads and invalid lanes | `Layout.scan` | [Dead reads and aliases](tests/Access.lean) |
| Assert a specific failure and roll back the declaration | `#crypto_reject` | [Diagnostic tests](tests/Negative.lean) |
| Audit theorem dependencies, including private helpers | `#crypto_audit`, `#crypto_roots` | [Forbidden axiom test](tests/forbidden.sh) |

## Reproduce or reuse

[Manual verification workflow](https://github.com/shencebebetterme/lean-crypto-tactics/actions/workflows/ci.yml)

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-crypto-tactics) · [Replay benchmark](docs/benchmark.md)

Install [elan](https://github.com/leanprover/elan) and run from a Linux
checkout. The full suite also uses Bash, Git, Python 3.10+ and `sha256sum`.

```sh
lake build
(cd examples && lake exe fanout)    # local timing and independent array checks
scripts/check.sh                    # proofs, negative controls and independent replay
```

[The test suite](scripts/check.sh) compiles the Lean blocks in the docs,
runs a separate Lake client, audits transitive axioms and replays modules
with `leanchecker`. A successful exporter exit can still leave an incomplete
proof file. [The replay driver](scripts/replay.py) confirms the **42 original
theorem roots** and **11 pixel theorem roots** in two separate exports
before passing those files to
[Nanoda](https://github.com/ammkrn/nanoda_lib). [Regression tests](tests/replay_test.py)
exercise missing exports, partial output and a zero-exit panic.

For a sibling checkout, add this dependency to `lakefile.toml`, run
`lake update` and write `import CryptoAutomation`. The [example package](examples)
uses the same interface.

```toml
[[require]]
name = "lean-crypto-tactics"
path = "../lean-crypto-tactics"
```

For a self-contained checkout, use `path = "vendor/lean-crypto-tactics"`
and [export a committed snapshot](scripts/vendor.py). The exporter records
the revision and SHA-256 manifest and refuses to overwrite local edits.

```sh
python3 scripts/vendor.py ../my-project
python3 scripts/vendor.py ../my-project --check
```

**Scope.** These tools reason about supplied Lean definitions. A client
still has to justify source extraction, machine semantics, operand bounds
and the intended specification. [Design notes](docs/design.md) describe
the proof rules, diagnostic limits and trust boundary.

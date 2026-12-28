# What does a cached register buy?

Take a register with sixteen 32-bit words. Each round replaces lane `j`
by the sum of the old lanes `j` and `(j+1) mod 16`, wrapping at 32 bits.
At the end read all sixteen lanes once.

The [functional interpreter](../CryptoAutomation/Symbolic.lean) represents a
register file as a function of slot and lane. Repeated requests can expand
the same expression several times. [Replay](../CryptoAutomation/Replay.lean)
computes one finite row when the write occurs. A lookup beyond its cached
prefix calls the original function.

[`tree_size`](../examples/CaseStudies/Fanout.lean) proves by induction
that a single expanded result at depth `d` has `2^d − 1` addition nodes.
The full-width cache stores `16 × d` lane results over the run.
[`read_execute`](../CryptoAutomation/Replay.lean) proves equality for any
program, algebra and cache width. These are structural statements. Timing
also depends on allocation, sharing, lookup and compiler decisions.

## Reproduce

```sh
cd examples
lake build fanout
.lake/build/bin/fanout --check
for trial in 1 2 3; do .lake/build/bin/fanout; done
```

[The native executable](../examples/Bench.lean) first compares 120 vectors to
a separate array loop over six depths and four seeds. It checks the direct
interpreter and caches of widths 0, 5, 16 and 23. CI runs these comparisons
without timing thresholds.

For each depth, the benchmark discards one warm-up pair and takes seven
paired batches, alternating which version runs first. Each batch repeats
the program on changing seeds and checks a checksum against the other
version. Program construction happens before timing. Executing a program,
collecting the sixteen lanes and summing them are included in both times.
State construction is outside the per-lane callback. Moving the interpreter
inside that callback can repeat a whole run for each lane.

## A local measurement

Native Lean 4.35.0, Linux x86-64, AMD EPYC 9654 on a shared machine. Each
cell shows the median of three process medians, in nanoseconds per full
program. [Raw output](benchmark.txt) includes all three trials.

| Rounds | Repetitions per batch | Expanded additions | Stored lanes | Direct ns | Replay ns |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 128 | 16 | 16 | 1,834 | 4,178 |
| 3 | 128 | 112 | 48 | 6,877 | 6,850 |
| 6 | 128 | 1,008 | 96 | 56,284 | 17,350 |
| 9 | 32 | 8,176 | 144 | 409,075 | 16,699 |
| 12 | 32 | 65,520 | 192 | 3,791,956 | 23,915 |

For one round the extra cache costs more than the saved work. By twelve
rounds, sharing dominates. The direct depth-12 medians ranged from 3.61
to 5.42 ms. Small differences between adjacent rows are within the variation
of this host. This synthetic workload deliberately reuses intermediate
values. It measures concrete Lean execution only. The figures say nothing
about proof-checking time, RustCrypto throughput or disjoint programs that
read a single output.

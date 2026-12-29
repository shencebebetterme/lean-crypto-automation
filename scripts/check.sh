#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
for test in Words Bounds Unsigned Tables Symbolic Access Negative Audit; do
    lake env lean -DwarningAsError=true "tests/$test.lean"
done
tests/forbidden.sh
tests/vendor.sh
python3 tests/docs.py
python3 tests/replay_test.py
python3 tests/shuffle.py
lake env leanchecker CryptoAutomation
(
    cd examples
    lake build CaseStudies fanout
    .lake/build/bin/fanout --check
    lake env lean -DwarningAsError=true Audit.lean
    lake env leanchecker CaseStudies
    python3 ../scripts/replay.py CaseStudies ../tests/nanoda.json \
        CaseStudies.Fanout.all_widths CaseStudies.Fanout.in_bounds CaseStudies.Fanout.tree_size \
        CryptoAutomation.Symbolic.Formula.output \
        CryptoAutomation.Symbolic.Layout.scratch_irrelevant CryptoAutomation.Symbolic.Layout.origin \
        CaseStudies.Registers.butterfly CryptoAutomation.Symbolic.output_eq CryptoAutomation.Symbolic.Replay.read_execute \
        CaseStudies.Codec.capacity CaseStudies.Codec.recover CaseStudies.Codec.offset_inverse \
        CaseStudies.Codec.field_sub CaseStudies.Codec.mask \
        CaseStudies.Transform.widen CaseStudies.Transform.wide_unsigned CaseStudies.Transform.extensions_agree \
        CaseStudies.Transform.reduce_exact CaseStudies.Transform.deferred_sum CaseStudies.Transform.route \
        CryptoAutomation.Packing.insert CryptoAutomation.Packing.digit CryptoAutomation.Packing.digit_computed \
        CryptoAutomation.Sequence.fold_rel CryptoAutomation.Sequence.fold_map_eq \
        CryptoAutomation.Table.range CryptoAutomation.Table.fin CryptoAutomation.Table.dependent \
        CryptoAutomation.Table.members CryptoAutomation.Interval.mul CryptoAutomation.Interval.unsigned \
        CryptoAutomation.Interval.signed CryptoAutomation.Interval.ediv CryptoAutomation.Interval.emod \
        CryptoAutomation.Interval.natAdd CryptoAutomation.Interval.natSub CryptoAutomation.Interval.natMul \
        CryptoAutomation.Interval.natDiv CryptoAutomation.Interval.natMod \
        CryptoAutomation.Bounds.unsigned_sub CryptoAutomation.Bounds.unsigned_widen \
        CryptoAutomation.Bounds.signed_narrow
)
lake env lean --trust=0 -DwarningAsError=true tests/Pixels.lean
python3 -S tests/pixels.py
python3 scripts/replay.py CryptoAutomation.Pixels tests/nanoda.json \
    CryptoAutomation.Pixels.run_map CryptoAutomation.Pixels.planes_at CryptoAutomation.Pixels.rows_at \
    CryptoAutomation.Pixels.pipeline_sound CryptoAutomation.Pixels.sound CryptoAutomation.Pixels.Correct.packed_at \
    CryptoAutomation.Pixels.complete CryptoAutomation.Pixels.rejection \
    CryptoAutomation.Pixels.Correct.inverse CryptoAutomation.Pixels.Correct.routes \
    CryptoAutomation.Pixels.Correct.zero_errors

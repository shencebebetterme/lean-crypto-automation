#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
for test in Words Bounds Tables Audit; do
    lake env lean -DwarningAsError=true "tests/$test.lean"
done
tests/forbidden.sh
tests/vendor.sh
python3 tests/docs.py
lake env leanchecker CryptoAutomation
(
    cd examples
    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env leanchecker CaseStudies
    lake env leanexport CaseStudies -- \
        CaseStudies.Codec.capacity CaseStudies.Codec.recover CaseStudies.Codec.offset_inverse \
        CaseStudies.Transform.reduce_exact CaseStudies.Transform.deferred_sum CaseStudies.Transform.route \
        CryptoAutomation.Packing.insert CryptoAutomation.Packing.digit \
        CryptoAutomation.Sequence.fold_rel CryptoAutomation.Sequence.fold_map_eq \
        CryptoAutomation.Table.range CryptoAutomation.Table.fin CryptoAutomation.Table.dependent \
        CryptoAutomation.Table.members CryptoAutomation.Interval.mul CryptoAutomation.Interval.unsigned \
        CryptoAutomation.Interval.signed CryptoAutomation.Interval.ediv CryptoAutomation.Interval.emod \
        CryptoAutomation.Bounds.signed_narrow |
        lake env nanoda_bin ../tests/nanoda.json
)

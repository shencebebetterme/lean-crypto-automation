#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp examples/{lean-toolchain,lakefile.toml} "$scratch/"
python3 scripts/vendor.py "$scratch"
python3 scripts/vendor.py "$scratch" --check
dest="$scratch/vendor/lean-crypto-automation"
(cd "$dest" && sha256sum --check --quiet SHA256SUMS)
mv "$dest/scripts" "$scratch/scripts"
ln -s "$scratch/scripts" "$dest/scripts"
if python3 scripts/vendor.py "$scratch" --check > "$scratch/log" 2>&1; then
    echo "unexpected acceptance of a symlinked scripts directory" >&2
    exit 1
fi
grep -q "symlinked destination" "$scratch/log"
unlink "$dest/scripts"
mv "$scratch/scripts" "$dest/scripts"
echo '-- unsaved downstream edit' >> "$dest/CryptoAutomation.lean"
if python3 scripts/vendor.py "$scratch" > "$scratch/log" 2>&1; then
    echo "unexpected overwrite of a local edit" >&2
    exit 1
fi
grep -q 'snapshot mismatch in CryptoAutomation.lean' "$scratch/log"
grep -q 'unsaved downstream edit' "$dest/CryptoAutomation.lean"
echo 'Refused to overwrite an edited snapshot.'

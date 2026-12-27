#!/usr/bin/env bash
# Separate, disposable fixtures ensure rejecting an axiom never pollutes the library.
set -euo pipefail
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cat > "$scratch/Foreign.lean" <<'LEAN'
axiom foreignProof : False
theorem indirect : False := foreignProof
LEAN
cat > "$scratch/Client.lean" <<'LEAN'
import Foreign
private theorem hiddenUse : False := indirect
LEAN
(
  export LEAN_PATH="$(lake env printenv LEAN_PATH):$scratch"
  lean_bin="$(lean --print-prefix)/bin/lean"
  cd "$scratch"
  "$lean_bin" --root=. -o Foreign.olean Foreign.lean
  "$lean_bin" --root=. -o Client.olean Client.lean
  reject_fixture() {
    printf 'import CryptoAutomation.Audit\nimport Client\n%s\n' "$1" > Check.lean
    if "$lean_bin" --root=. Check.lean > check.log 2>&1; then
      echo "unexpected acceptance of $1" >&2
      exit 1
    fi
    grep -qF "$2" check.log || { cat check.log >&2; exit 1; }
    echo "Rejected $1 as expected."
  }
  reject_fixture '#crypto_audit Foreign' 'declares axiom foreignProof'
  reject_fixture '#crypto_audit Client' 'depends on foreignProof'
  reject_fixture '#crypto_roots [indirect]' 'depends on foreignProof'
)

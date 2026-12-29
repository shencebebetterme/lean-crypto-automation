#!/usr/bin/env python3
"""Check one Clang vector-shuffle mask and recheck its Lean proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
# Match the complete function, including the returned register. Outside it,
# allow only the single-file scaffold emitted by the example Clang build.
FUNCTION = re.compile(
    r"define dso_local <16 x i8> @exchange\(<16 x i8> noundef %0\) local_unnamed_addr #0 \{\n"
    r"%2 = shufflevector <16 x i8> %0, <16 x i8> poison, <16 x i32> "
    r"<(i32 [0-9]{1,2}(?:, i32 [0-9]{1,2}){15})>\n"
    r"ret <16 x i8> %2\n\}"
)
SCAFFOLD = re.compile(r'(?:source_filename|target (?:datalayout|triple)) = "[^"]*"'
                      r'|attributes #0 = \{ [^{}]* \}|![.a-z0-9]+ = !\{[^{}]*\}')


def parse(raw):
    lines = [s.strip() for s in raw.decode("ascii").splitlines()]
    body = "\n".join(s for s in lines if s and not s.startswith(";") and not SCAFFOLD.fullmatch(s))
    match = FUNCTION.fullmatch(body)
    if not match:
        raise ValueError("expected one supported @exchange function")
    mask = [int(i) for i in re.findall(r"i32 ([0-9]+)", match[1])]
    if any(i >= 16 for i in mask):
        raise ValueError("mask accesses poison or leaves the two operands")
    return mask


def proof(raw, mask, bad):
    header = f"""import CryptoAutomation.Shuffle
-- input-sha256 {hashlib.sha256(raw).hexdigest()}
namespace Recorded
open CryptoAutomation.Shuffle
def lanes : List Nat := {mask}
theorem verdict : check lanes = {str(bad is None).lower()} := by decide +kernel
"""
    if bad is None:
        body = """theorem exchange (α : Type) (x : Nat → α) (i : Nat) (hi : i < 16) :
    reads lanes x i = some (x (otherHalf i)) :=
  ((check_iff lanes).mp verdict).2 α x i hi
"""
    else:
        body = f"""theorem witness : reads lanes id {bad} ≠ some (otherHalf {bad}) := by decide +kernel
theorem first : ∀ i, i < {bad} → reads lanes id i = some (otherHalf i) := by crypto_table
"""
    return (header + body + "end Recorded\n").encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ir", type=Path)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path)
    group.add_argument("--verify", type=Path)
    args = cli.parse_args()
    try:
        raw = args.ir.read_bytes()
        if len(raw) > 65536:
            raise ValueError("IR exceeds 64 KiB")
        mask = parse(raw)
        bad = next((i for i, v in enumerate(mask) if v != i ^ 8), None)
        source = proof(raw, mask, bad)
        if args.verify and args.verify.read_bytes() != source:
            raise ValueError("certificate mismatch")
        # Feed only our generated source to Lean, never the supplied path.
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                       cwd=ROOT, input=source, stdout=sys.stderr, check=True,
                       env=dict(os.environ, LEAN_NUM_THREADS="4"))
        if args.write:
            with args.write.open("xb") as out:
                out.write(source)
        result = {"accepted": bad is None, "lanes": len(mask)}
        if bad is not None:
            result.update(first=bad, expected=bad ^ 8, actual=mask[bad])
        print(json.dumps(result, sort_keys=True))
        return int(bad is not None)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())

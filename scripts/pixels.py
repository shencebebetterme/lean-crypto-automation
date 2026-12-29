#!/usr/bin/env python3
"""Certify an RGBA pack/unpack LLVM graph and three CPU observations."""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MAX_BYTES = 65536
MAX_STEPS = 16

# Only the two function bodies vary. Match the rest of the pinned module
# exactly so an extra function, attribute or instruction cannot be ignored.
PREAMBLE = [
    "; ModuleID = 'pixels.c'",
    'source_filename = "pixels.c"',
    'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"',
    'target triple = "x86_64-unknown-linux-gnu"',
    "",
]
ATTRS = "mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write)"
ARGS = ", ".join([f"<16 x i8> noundef %{r}" for r in range(4)] + [
    f"ptr nofree noundef writeonly captures(none) initializes((0, 16)) %{r}" for r in range(4, 8)])
TRAILER = [
    'attributes #0 = { ' + ATTRS + ' "min-legal-vector-width"="128" "no-builtins" '
    '"no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" '
    '"target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }',
    "",
    "!llvm.module.flags = !{!0, !1}",
    "",
    '!0 = !{i32 8, !"PIC Level", i32 2}',
    '!1 = !{i32 7, !"PIE Level", i32 2}',
]
SHUFFLE = re.compile(
    r"  %([1-9][0-9]?) = shufflevector <16 x i8> %(0|[1-9][0-9]?), <16 x i8> %(0|[1-9][0-9]?), "
    r"<16 x i32> <(i32 (?:[0-9]|[1-9][0-9])(?:, i32 (?:[0-9]|[1-9][0-9])){15})>")
STORE = re.compile(r"  store <16 x i8> %(0|[1-9][0-9]?), ptr %([4-7]), align 16")
TILES = ("input", "packed", "decoded", "restored")


@dataclass
class Program:
    code: list[tuple[int, int, list[int]]]
    outputs: list[int]

    def run(self, inputs):
        file = list(inputs)
        for left, right, mask in self.code:
            lanes = file[left] + file[right]
            file.append([lanes[i] for i in mask])
        return [file[r] for r in self.outputs]

    def lean(self):
        steps = ",\n      ".join(f"⟨{a}, {b}, {m}⟩" for a, b, m in self.code)
        return f"⟨[{steps}],\n     {self.outputs}⟩"


def function(lines, start, name):
    header = ["; Function Attrs: " + ATTRS,
              f"define dso_local void @{name}({ARGS}) local_unnamed_addr #0 {{"]
    if lines[start:start+2] != header:
        raise ValueError(f"expected the supported @{name} function header")
    # %0..3 are vectors, %4..7 are distinct destination pointers, %8 is
    # the entry block. Compact the SSA vector numbers to list positions.
    registers = {r: r for r in range(4)}
    code, stores = [], {}
    i = start + 2
    while i < len(lines) and lines[i] != "  ret void":
        if m := SHUFFLE.fullmatch(lines[i]):
            dest, a, b = (int(m[g]) for g in (1, 2, 3))
            mask = [int(v) for v in re.findall(r"i32 ([0-9]+)", m[4])]
            if len(code) >= MAX_STEPS or dest != 9 + len(code):
                raise ValueError(f"@{name} expected consecutive SSA names and at most {MAX_STEPS} shuffles")
            if a not in registers or b not in registers or max(mask) >= 32:
                raise ValueError(f"@{name} invalid vector register or lane")
            code.append((registers[a], registers[b], mask))
            registers[dest] = len(registers)
        elif m := STORE.fullmatch(lines[i]):
            src, ptr = int(m[1]), int(m[2])
            if src not in registers or ptr in stores:
                raise ValueError(f"@{name} invalid store source or duplicate output")
            stores[ptr] = registers[src]
        else:
            raise ValueError(f"@{name} unsupported LLVM instruction on line {i+1}")
        i += 1
    if len(stores) != 4 or lines[i:i+3] != ["  ret void", "}", ""]:
        raise ValueError(f"@{name} expected four stores and return")
    return Program(code, [stores[r] for r in range(4, 8)]), i + 3


def unique(fields):
    obj = dict(fields)
    if len(obj) != len(fields):
        raise ValueError("duplicate JSON key")
    return obj


def parse(raw):
    if len(raw) > MAX_BYTES:
        raise ValueError("trace exceeds 64 KiB")
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    if (not isinstance(obj, dict) or set(obj) != {"schema", "bottom_up", "llvm", *TILES}
            or obj["schema"] != "rgba-tile-v1" or type(obj["bottom_up"]) is not bool):
        raise ValueError("expected an rgba-tile-v1 record")
    lines = obj["llvm"]
    if (not isinstance(lines, list) or not all(isinstance(s, str) for s in lines)
            or lines[:len(PREAMBLE)] != PREAMBLE):
        raise ValueError("unsupported LLVM module header")
    pack, i = function(lines, len(PREAMBLE), "pack")
    unpack, i = function(lines, i, "unpack")
    if lines[i:] != TRAILER:
        raise ValueError("unsupported LLVM module trailer")
    tiles = {}
    for key in TILES:
        rows = obj[key]
        if (not isinstance(rows, list) or len(rows) != 4
                or not all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{32}", v) for v in rows)):
            raise ValueError(f"{key} must contain four 16-byte lowercase hex vectors")
        tiles[key] = [list(bytes.fromhex(row)) for row in rows]
    return obj["bottom_up"], pack, unpack, tiles


def reference(bottom_up, src):
    rows = [[(3-r if bottom_up else r, i // 4, i % 4) for i in range(16)] for r in range(4)]
    return rows, [[src[c][4*y+x] for y, x, c in row] for row in rows]


def compare(bottom_up, pack, unpack, tiles):
    planes = [[(i // 4, i % 4, c) for i in range(16)] for c in range(4)]
    src = tiles["input"]
    rows, packed = reference(bottom_up, src)
    encoded = pack.run(planes)
    report = dict(bottom_up=bottom_up, shuffles=len(pack.code) + len(unpack.code), accepted=True)
    for name, actual, expected in [
        ("pack_origin", encoded, rows),
        ("unpack_origin", unpack.run(rows), planes),
        ("packed", tiles["packed"], packed),
        ("decoded", tiles["decoded"], src),
        ("restored", tiles["restored"], src),
        ("round_trip_origin", unpack.run(encoded), planes),
    ]:
        diffs = [(r, i) for r in range(4) for i in range(16) if actual[r][i] != expected[r][i]]
        report[name + "_errors"] = len(diffs)
        if diffs and report["accepted"]:
            r, i = diffs[0]
            report.update(accepted=False, error=name + "_mismatch", register=r, lane=i,
                          actual=actual[r][i], expected=expected[r][i])
    return report


def counterexample(report):
    """A typed discrepancy for the first failed comparison in the report."""
    error = report["error"]
    at = f'{report["register"]} {report["lane"]}'
    offset = 16 * report["register"] + report["lane"]
    actual, expected = report["actual"], report["expected"]
    if error in ("pack_origin_mismatch", "unpack_origin_mismatch"):
        program, src, dst = (("pack", "planes", "(rows sample.bottomUp)") if error == "pack_origin_mismatch"
                             else ("unpack", "(rows sample.bottomUp)", "planes"))
        observed = f"((run sample.{program} {src}).bind fun xs => lane xs {at})"
        target = f"lane {dst} {at}"
        first = f"((run sample.{program} {src}).bind fun xs => (differences xs {dst}).head?)"
        actual, expected = (f"⟨{r}, {x}, {c}⟩" for r, x, c in (actual, expected))
    else:
        field = {"packed_mismatch": "packed", "decoded_mismatch": "decoded",
                 "restored_mismatch": "restored"}[error]
        observed = f"lane sample.{field} {at}"
        dst = "(paint sample.value (rows sample.bottomUp))" if field == "packed" else "sample.input"
        target = f"lane {dst} {at}"
        first = f"(differences sample.{field} {dst}).head?"
    claim = f"""theorem discrepancy :
    {first} = some {offset} ∧
    {observed} = some {actual} ∧
    {target} = some {expected} ∧
    {observed} ≠ {target} := by decide +kernel
"""
    if report["round_trip_origin_errors"] == 0:
        claim += """theorem stillRestores (α : Type) (f : Cell → α) :
    pipeline sample.pack sample.unpack (paint f planes) = some (paint f planes) :=
  pipeline_sound (p := sample.pack) (q := sample.unpack) (ids := planes) (by decide +kernel) f
"""
    return claim


def certificate(raw, bottom_up, pack, unpack, tiles, report):
    # Only typed booleans and numbers, plus a fixed-length hex digest,
    # cross from the trace into the regenerated Lean source.
    header = f"""import CryptoAutomation.Pixels
-- input-sha256 {hashlib.sha256(raw).hexdigest()}
namespace PixelReplay
open CryptoAutomation.Pixels
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sample : Trace where
  bottomUp := {str(bottom_up).lower()}
  pack := {pack.lean()}
  unpack := {unpack.lean()}
"""
    header += "".join(f"  {name} := {tiles[name]}\n" for name in TILES)
    if report["accepted"]:
        body = """theorem checked : check sample = true := by decide +kernel
theorem result : Correct sample := sound sample checked
theorem measured : MatchesCPU sample := ⟨result.packed, result.decoded, result.restored⟩
"""
    else:
        body = """theorem rejected : check sample = false := by decide +kernel
theorem violates : ¬Correct sample := rejection sample rejected
""" + counterexample(report)
        _, canonical = reference(bottom_up, tiles["input"])
        if (pack.run(tiles["input"]) == tiles["packed"] and unpack.run(canonical) == tiles["decoded"]
                and unpack.run(tiles["packed"]) == tiles["restored"]):
            body += "theorem measured : MatchesCPU sample := by decide +kernel\n"
        else:
            body += "theorem inconsistent : ¬MatchesCPU sample := by decide +kernel\n"
    numbers = ", ".join(str(report[k]) for k in (
        "shuffles", "pack_origin_errors", "unpack_origin_errors", "packed_errors",
        "decoded_errors", "restored_errors", "round_trip_origin_errors"))
    term = "result.zero_errors" if report["accepted"] else "by decide +kernel"
    body += f"theorem counts : metrics sample = some ⟨{str(bottom_up).lower()}, {numbers}⟩ := {term}\n"
    return (header + "\n" + body + "end PixelReplay\n").encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", type=Path)
    action = cli.add_mutually_exclusive_group()
    action.add_argument("--write", type=Path)
    action.add_argument("--verify", type=Path)
    args = cli.parse_args()
    try:
        with args.trace.open("rb") as f:
            raw = f.read(MAX_BYTES + 1)
        sample = parse(raw)
        report = compare(*sample)
        source = certificate(raw, *sample, report)
        if args.verify:
            with args.verify.open("rb") as f:
                if f.read(len(source) + 1) != source:
                    raise ValueError("certificate mismatch")
        # Never compile either the submitted LLVM text or the supplied proof.
        subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000", "-DwarningAsError=true", "--stdin"],
                       cwd=ROOT, input=source, stdout=sys.stderr, check=True,
                       env=dict(os.environ, LEAN_NUM_THREADS="4"))
        if args.write:
            with args.write.open("xb") as f:
                f.write(source)
        print(json.dumps(report, sort_keys=True))
        return 0 if report["accepted"] else 1
    except (OSError, ValueError, RecursionError, subprocess.CalledProcessError) as exc:
        print(str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())

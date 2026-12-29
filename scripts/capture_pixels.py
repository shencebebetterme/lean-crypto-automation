#!/usr/bin/env python3
"""Compile the local RGBA example, compare against scalar indexing and save three traces."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/pixels"
CLANG = "clang version 23.1.0 (https://github.com/llvm/llvm-project ea7d852a70e8bdfaf601d6626a760f9771b2c4b4)"
CASES = (("top", "TOP_DOWN", 0), ("bottom", "BOTTOM_UP", 256), ("swapped", "SWAPPED", 0))


def probes():
    # Every lane sees every byte. Add a second, nonconsecutive pattern and
    # two cases where distinct source rows happen to hold the same data.
    yield from (bytes((offset + i) % 256 for i in range(64)) for offset in range(256))
    yield bytes((197 + 53*i) % 256 for i in range(64))
    yield bytes([17]) * 64
    yield bytes(i - 4 if i % 16 in range(8, 12) else i for i in range(64))


def scalar(src, bottom_up):
    order = (3, 2, 1, 0) if bottom_up else (0, 1, 2, 3)
    return bytes(src[16*c + 4*y + x] for y in order for x in range(4) for c in range(4))


def swap_middle(data, stride):
    """Exchange rows within each channel (stride 4) or whole RGBA rows (stride 16)."""
    return b"".join(data[i:i+stride] for base in range(0, 64, 4*stride)
                    for i in (base, base + 2*stride, base + stride, base + 3*stride))


def tile(data):
    return [data[i:i+16].hex() for i in range(0, 64, 16)]


def capture(clang, scratch, mode, sample_index):
    ir, obj, exe = (scratch / name for name in ("pixels.ll", "pixels.o", "driver"))
    subprocess.run([clang, "-O2", "-ffreestanding", "-fno-ident", "-fno-strict-aliasing",
                    "-S", "-emit-llvm", "-D" + mode, "pixels.c", "-o", ir],
                   cwd=SOURCE, check=True)
    raw = ir.read_bytes()
    lines = raw.decode("ascii").splitlines()
    if ("\n".join(lines) + "\n").encode() != raw:
        raise ValueError("expected LF-terminated LLVM IR")
    # Link the object made from the archived IR with a separately compiled driver.
    subprocess.run([clang, "-O2", "-c", ir, "-o", obj], check=True)
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                    SOURCE / "driver.c", obj, "-o", exe], check=True)

    bottom_up = mode == "BOTTOM_UP"
    requests = [(src, scalar(src, bottom_up)) for src in probes()]
    measured = subprocess.check_output([exe], input=b"".join(src + rows for src, rows in requests))
    if len(measured) != 192 * len(requests):
        raise ValueError("truncated or extra output")
    differences = [0, 0, 0]
    silent = 0
    for index, (src, rows) in enumerate(requests):
        offset = index * 192
        actual = [measured[i:i+64] for i in range(offset, offset+192, 64)]
        reference = [rows, src, src]
        expected = reference
        if mode == "SWAPPED":
            expected = [swap_middle(rows, 16), swap_middle(src, 4), src]
            silent += int(actual == reference)
        if actual != expected:
            raise ValueError(f"{mode} probe {index} disagrees with the expected byte routing")
        for j in range(3):
            differences[j] += sum(a != b for a, b in zip(actual[j], reference[j], strict=True))
        if index == sample_index:
            packed, decoded, restored = actual
            record = dict(schema="rgba-tile-v1", bottom_up=bottom_up, llvm=lines,
                          input=tile(src), packed=tile(packed), decoded=tile(decoded),
                          restored=tile(restored))
    return record, dict(tiles=len(requests), output_bytes=len(measured), packed=differences[0],
                        decoded=differences[1], restored=differences[2], silent_faults=silent)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path, help="new or empty output directory")
    out = cli.parse_args().out
    if out.is_symlink() or (out.exists() and (not out.is_dir() or any(out.iterdir()))):
        cli.error("expected a fresh output directory")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    clang = Path(prefix) / "bin/clang"
    version = subprocess.check_output([clang, "--version"], text=True).splitlines()
    if version[:2] != [CLANG, "Target: x86_64-unknown-linux-gnu"]:
        cli.error("expected x86-64 Linux and the Clang bundled with Lean 4.35.0")
    records, report = {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        for name, mode, sample_index in CASES:
            records[name], report[name] = capture(clang, Path(tmp), mode, sample_index)
    out.mkdir(parents=True, exist_ok=True)
    for name, record in records.items():
        with (out / (name + ".json")).open("xb") as f:
            f.write((json.dumps(record, indent=2) + "\n").encode("ascii"))
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()

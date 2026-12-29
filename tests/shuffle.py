"""Validate archived masks and optionally exercise the actual Clang output."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = ROOT / "examples/shuffle"
COMPILE = "--compiler" in sys.argv
if COMPILE:
    sys.argv.remove("--compiler")


class Shuffle(unittest.TestCase):
    def cli(self, *args, status=0):
        result = subprocess.run([sys.executable, ROOT / "scripts/shuffle.py", *args],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return result.stderr if status == 2 else json.loads(result.stdout)

    def test_binding_and_first_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            good, bad = SAMPLE / "halves.ll", SAMPLE / "duplicate.ll"
            proof, other = folder / "A.lean", folder / "B.lean"
            self.assertTrue(self.cli(good, "--write", proof)["accepted"])
            self.assertEqual(self.cli(bad, "--write", other, status=1),
                             dict(accepted=False, lanes=16, first=8, expected=0, actual=1))
            self.assertEqual(self.cli(bad, "--verify", other, status=1)["first"], 8)
            self.cli(good, "--verify", proof)
            self.assertIn("certificate mismatch", self.cli(good, "--verify", other, status=2))
            changed = folder / "changed.ll"
            original = good.read_bytes()
            changed.write_bytes(original + b"\n")
            self.assertIn("certificate mismatch", self.cli(changed, "--verify", proof, status=2))
            self.cli(changed, "--write", proof, status=2)
            proof.write_bytes(proof.read_bytes() + b"-- after proof\n")
            self.assertIn("certificate mismatch", self.cli(good, "--verify", proof, status=2))
            for edit in [original.replace(b"ret <16 x i8> %2", b"ret <16 x i8> %0"),
                         original.replace(b"i32 8,", b"i32 16,"), original + original,
                         original.replace(b"i32 8,", b"poison,"), original[:30]]:
                changed.write_bytes(edit)
                self.cli(changed, status=2)
            changed.write_bytes(original.replace(b"i32 8,", b"i32 0,"))
            self.assertEqual(self.cli(changed, status=1)["first"], 0)

    @unittest.skipUnless(COMPILE, "use --compiler to rebuild with the pinned Clang")
    def test_real_shuffle(self):
        cc = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/clang"
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            caller = folder / "caller.c"
            caller.write_text("""
#include <stdio.h>
typedef unsigned char Bytes16 __attribute__((vector_size(16)));
extern Bytes16 exchange(Bytes16);
int main(void) {
    Bytes16 x;
    while (fread(&x, sizeof x, 1, stdin)) {
        Bytes16 y = exchange(x);
        if (!fwrite(&y, sizeof y, 1, stdout)) return 1;
    }
    return ferror(stdin);
}
""")
            # 256 batches with injective rows, each lane sees every byte.
            raw = bytes((b + i) % 256 for b in range(256) for i in range(16))
            expected = bytes((b + (i + 8) % 16) % 256 for b in range(256) for i in range(16))
            for name, flags in [("halves", []), ("duplicate", ["-DWRONG"])]:
                ir = folder / (name + ".ll")
                obj = folder / "shuffle.o"
                exe = folder / "exchange"
                subprocess.run([cc, "-O2", "-ffreestanding", "-fno-ident", "-S", "-emit-llvm",
                                *flags, "halves.c", "-o", ir], cwd=SAMPLE, check=True)
                self.assertEqual(ir.read_bytes(), (SAMPLE / ir.name).read_bytes())
                subprocess.run([cc, "-c", ir, "-o", obj], check=True)
                subprocess.run(["cc", caller, obj, "-o", exe], check=True)
                actual = subprocess.check_output([exe], input=raw)
                self.assertEqual(len(actual), len(expected))
                diffs = [i for i, (a, b) in enumerate(zip(actual, expected)) if a != b]
                self.assertEqual(diffs, list(range(8, len(actual), 16)) if flags else [])
                result = self.cli(ir, status=int(bool(diffs)))
                self.assertEqual(result.get("first"), diffs[0] if diffs else None)


if __name__ == "__main__":
    unittest.main()

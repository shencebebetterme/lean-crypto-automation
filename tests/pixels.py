"""Offline adversarial and binding tests for pixel graphs. Optional native recapture."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import pixels  # noqa: E402

PROGRAM = ROOT / "scripts/pixels.py"
SAMPLE = ROOT / "examples/pixels"
GOOD = dict(accepted=True, shuffles=16, pack_origin_errors=0, unpack_origin_errors=0,
            packed_errors=0, decoded_errors=0, restored_errors=0, round_trip_origin_errors=0)
CASES = {
    "top": dict(GOOD, bottom_up=False),
    "bottom": dict(GOOD, bottom_up=True),
    "swapped": dict(GOOD, accepted=False, bottom_up=False, pack_origin_errors=32, unpack_origin_errors=32,
                    packed_errors=32, decoded_errors=32, error="pack_origin_mismatch", register=1,
                    lane=0, expected=[1, 0, 0], actual=[2, 0, 0]),
}
COMPILE = "--compiler" in sys.argv
if COMPILE:
    sys.argv.remove("--compiler")


def fixture(name="top"):
    return json.loads((SAMPLE / (name + ".json")).read_bytes())


def operation(graph, reg=9, function="pack"):
    start = next(i for i, line in enumerate(graph) if line.startswith("define ") and "@" + function in line)
    return next(i for i in range(start, len(graph)) if graph[i].startswith(f"  %{reg} = "))


class Pixels(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)

    def cli(self, *args, status=0):
        cmd = [sys.executable, "-S", PROGRAM, *args]
        proc = subprocess.run(cmd, cwd=self.out, capture_output=True, text=True)
        self.assertEqual(proc.returncode, status, proc.stdout + proc.stderr)
        if status == 2:
            self.assertFalse(proc.stdout)
            return proc.stderr
        self.assertFalse(proc.stderr, proc.stderr)
        return json.loads(proc.stdout)

    def mismatch(self, trace, proof):
        before = proof.read_bytes()
        self.assertIn("certificate mismatch", self.cli(trace, "--verify", proof, status=2))
        self.assertEqual(proof.read_bytes(), before)

    def check(self, obj, status):
        path = self.out / "snapshot.json"
        path.write_text(json.dumps(obj))
        return self.cli(path, status=status)

    def test_certificates_and_actual_refusal(self):
        for name, report in CASES.items():
            path = SAMPLE / (name + ".json")
            status = int(not report["accepted"])
            proof = self.out / (name + ".lean")
            self.assertEqual(self.cli(path, "--write", proof, status=status), report)
            self.assertEqual(self.cli(path, "--verify", proof, status=status), report)
            raw = path.read_bytes()
            source = proof.read_bytes()
            self.assertIn(hashlib.sha256(raw).hexdigest().encode(), source)
            self.assertIn(b"theorem counts : metrics sample", source)
            self.assertIn(b"theorem measured : MatchesCPU sample", source)
            if status:
                self.assertEqual(self.cli(path, status=status), report)
                for thm in [b"theorem rejected", b"theorem violates", b"theorem discrepancy",
                            b"theorem stillRestores"]:
                    self.assertIn(thm, source)
            else:
                self.assertIn(b"theorem result : Correct sample", source)
            copied = self.out / "copy.json"
            copied.write_bytes(raw)
            self.assertEqual(self.cli(copied, "--verify", proof, status=status), report)
            copied.write_bytes(raw + b"\n")
            self.mismatch(copied, proof)
            other = self.out / ("formatted-" + name + ".lean")
            self.assertEqual(self.cli(copied, "--write", other, status=status), report)
            self.assertNotEqual(source, other.read_bytes())
            self.mismatch(path, other)
            for target in CASES:
                if name != target:
                    self.mismatch(SAMPLE / (target + ".json"), proof)
            marker = self.out / "executed"
            candidate = self.out / "candidate.lean"
            candidate.write_bytes(source + f'\n#eval IO.FS.writeFile "{marker}" "bad"\n'.encode())
            self.mismatch(path, candidate)
            self.assertFalse(marker.exists())
            candidate.write_bytes(source[:-1])
            self.mismatch(path, candidate)
        self.cli(SAMPLE / "top.json", "--write", proof, status=2)
        self.assertEqual(proof.read_bytes(), source)

    def test_independent_replay(self):
        # Generate from data in this process. Never compile a candidate
        # proof submitted to the CLI or a file from a mutation test.
        env = dict(os.environ, LEAN_PATH=str(self.out))
        for name, expected in CASES.items():
            raw = (SAMPLE / (name + ".json")).read_bytes()
            sample = pixels.parse(raw)
            source = pixels.certificate(raw, *sample, pixels.compare(*sample))
            module = "Captured" + name.title()
            proof = self.out / (module + ".lean")
            proof.write_bytes(source)
            subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000", "-DwarningAsError=true",
                            f"--root={self.out}", "-o", proof.with_suffix(".olean"), proof],
                           check=True, cwd=ROOT)
            subprocess.run(["lake", "env", "leanchecker", module], check=True, cwd=ROOT, env=env)
            roots = (["checked", "result"] if expected["accepted"]
                     else ["rejected", "violates", "discrepancy", "stillRestores"])
            roots += ["measured", "counts"]
            subprocess.run([sys.executable, "-S", "scripts/replay.py", module, "tests/nanoda.json",
                            *("PixelReplay." + root for root in roots)], check=True, cwd=ROOT, env=env)

    def test_observations_and_provenance(self):
        for field in pixels.TILES:
            obj = fixture()
            obj[field][0] = "ff" + obj[field][0][2:]
            report = self.check(obj, 1)
            self.assertEqual(report["error"], ("packed" if field == "input" else field) + "_mismatch")
            self.assertEqual((report["register"], report["lane"]), (0, 0))
        changed = self.out / "stale-output.lean"
        self.cli(self.out / "snapshot.json", "--write", changed, status=1)
        self.assertIn("theorem inconsistent : ¬MatchesCPU sample", changed.read_text())
        # Two channels or rows can contain equal values. Still reject wrong origins.
        for name, status in (("top", 0), ("swapped", 1)):
            obj = fixture(name)
            for field in pixels.TILES:
                obj[field] = ["11" * 16] * 4
            report = self.check(obj, status)
            self.assertEqual(report["pack_origin_errors"], 32 * status)
            self.assertEqual((report["packed_errors"], report["decoded_errors"], report["restored_errors"]),
                             (0, 0, 0))

    def test_alternate_graph_and_boundary(self):
        obj = fixture()
        graph = obj["llvm"]
        i = operation(graph, 16) + 1
        mask = ", ".join(f"i32 {k}" for k in range(16))
        for n in range(17, 26):
            step = f"  %{n} = shufflevector <16 x i8> %{n-1}, <16 x i8> %0, <16 x i32> <{mask}>"
            graph.insert(i, step)
            i += 1
            graph[i] = graph[i].replace(f"%{n-1},", f"%{n},")
            if n == 24:
                self.assertEqual(self.check(obj, 0), dict(GOOD, bottom_up=False, shuffles=24))
        with self.assertRaisesRegex(ValueError, "at most 16"):
            pixels.parse(json.dumps(obj).encode())

    def test_graph_mutations(self):
        for direction in ("pack", "unpack"):
            for old, new in [("i32 0,", "i32 1,"), ("%0,", "%1,")]:
                obj = fixture()
                i = operation(obj["llvm"], function=direction)
                obj["llvm"][i] = obj["llvm"][i].replace(old, new)
                report = self.check(obj, 1)
                self.assertEqual(report["error"], direction + "_origin_mismatch")
                self.assertGreater(report["round_trip_origin_errors"], 0)
        obj = fixture()
        i = operation(obj["llvm"], 14) + 1
        obj["llvm"][i] = obj["llvm"][i].replace("%14,", "%13,")
        self.assertEqual(self.check(obj, 1)["pack_origin_errors"], 16)

    def test_all_single_mask_edits_in_the_python_diagnostic(self):
        sample = pixels.parse((SAMPLE / "top.json").read_bytes())
        count = 0
        for name, program in zip(("pack", "unpack"), sample[1:3], strict=True):
            for _, _, mask in program.code:
                for index, original in enumerate(mask):
                    for replacement in range(32):
                        if replacement == original:
                            continue
                        mask[index] = replacement
                        report = pixels.compare(*sample)
                        self.assertEqual(report["error"], name + "_origin_mismatch")
                        self.assertEqual(report[name + "_origin_errors"], 1)
                        self.assertEqual(report["round_trip_origin_errors"], 1)
                        mask[index] = original
                        count += 1
        self.assertEqual(count, 7936)
        self.assertTrue(pixels.compare(*sample)["accepted"])

    def test_malformed(self):
        raw = (SAMPLE / "top.json").read_bytes()
        invalid = [raw[:-20], raw + b" " * 65536, raw.replace(b"{", b'{"bottom_up":false,', 1),
                   b"[]", b"\xff", b'{"x":NaN}']
        for key, bad in [("extra", 1), ("schema", "v2"), ("bottom_up", 0), ("llvm", False),
                         ("llvm", [None]), ("input", []), ("packed", ["g" * 32] * 4),
                         ("restored", [True] * 4), ("decoded", ["ab" * 15] * 4)]:
            invalid.append(json.dumps(dict(fixture(), **{key: bad})).encode())
        for old, new in [
            ("@unpack(", "@unknown("), ("x86_64-unknown", "aarch64-unknown"),
            ("i32 0,", "i32 32,"), ("i32 0,", "i32 poison,"), ("i32 0, i32 16,", "i32 0,"),
            ("%9 =", "%10 ="), ("%0, <16 x i8>", "%9, <16 x i8>"), ("%0, <16 x i8>", "%4, <16 x i8>"),
            ("ptr %5,", "ptr %4,"), ("align 16", "align 1"), ("store <16 x i8> %13", "store <16 x i8> %16"),
            ("ret void", "unreachable"), ("!llvm.module.flags", "!unknown"),
        ]:
            edit = raw.replace(old.encode(), new.encode(), 1)
            self.assertNotEqual(raw, edit)
            invalid.append(edit)
        obj = fixture()
        del obj["llvm"][operation(obj["llvm"], 13) + 1]
        invalid.append(json.dumps(obj).encode())
        obj = fixture()
        obj["llvm"] += ["#eval IO.println 0"]
        invalid.append(json.dumps(obj).encode())
        for blob in invalid:
            with self.assertRaises(ValueError):
                pixels.parse(blob)
        path, proof = self.out / "invalid.json", self.out / "unsafe.lean"
        path.write_bytes(invalid[-1])
        self.cli(path, "--write", proof, status=2)
        self.assertFalse(proof.exists())

    @unittest.skipUnless(COMPILE, "use --compiler to recompile and rerun the native probes")
    def test_compiler(self):
        dest = self.out / "fresh"
        cmd = [sys.executable, "-S", ROOT / "scripts/capture_pixels.py", dest]
        observed = json.loads(subprocess.check_output(cmd, cwd=self.out))
        clean = dict(tiles=259, output_bytes=49728, packed=0, decoded=0, restored=0, silent_faults=0)
        self.assertEqual(observed, dict(top=clean, bottom=clean,
                                        swapped=dict(clean, packed=8224, decoded=8224, silent_faults=2)))
        proc = subprocess.run(cmd, cwd=self.out, capture_output=True)
        self.assertEqual(proc.returncode, 2)
        self.assertIn(b"fresh output directory", proc.stderr)
        for name in CASES:
            self.assertEqual((SAMPLE / (name + ".json")).read_bytes(), (dest / (name + ".json")).read_bytes())


if __name__ == "__main__":
    unittest.main()

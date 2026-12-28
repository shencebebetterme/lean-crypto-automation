"""Exercise the export gate even if the exporter exits successfully."""

import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import replay  # noqa: E402


def stream(*rows):
    header = {"meta": {"format": {"version": "3.1.0"}}}
    return io.BytesIO(b"".join(json.dumps(r).encode() + b"\n" for r in (header, *rows)))


A = {"in": 1, "str": {"pre": 0, "str": "A"}}
B = {"in": 2, "str": {"pre": 1, "str": "b"}}
THM = {"thm": {"name": 2}}


class ExportTests(unittest.TestCase):
    def test_present(self):
        replay.verify_export(stream(A, B, THM), ["A.b"])

    def test_partial(self):
        with self.assertRaisesRegex(ValueError, "missing theorem records: A.c"):
            replay.verify_export(stream(A, B, THM), ["A.b", "A.c"])

    def test_only_definition(self):
        with self.assertRaisesRegex(ValueError, "missing theorem"):
            replay.verify_export(stream(A, B, {"def": {"name": 2}}), ["A.b"])

    def test_quoted_name(self):
        with self.assertRaisesRegex(ValueError, "missing theorem"):
            replay.verify_export(stream({"in": 2, "str": {"pre": 0, "str": "A.b"}}, THM), ["A.b"])

    def test_duplicate(self):
        with self.assertRaisesRegex(ValueError, "duplicate Lean name"):
            replay.verify_export(stream(A, A, B, THM), ["A.b"])
        with self.assertRaisesRegex(ValueError, "unique theorem"):
            replay.verify_export(stream(A, B, THM), ["A.b", "A.b"])

    def test_zero_exit_panic(self):
        good = stream(A, B, THM)
        result = subprocess.CompletedProcess([], 0, stderr=b"PANIC at LeanExport")
        with patch("replay.subprocess.run", return_value=result):
            with self.assertRaisesRegex(ValueError, "PANIC at LeanExport"):
                replay.export("A", ["A.b"], good)

    def test_real_missing_root(self):
        with tempfile.TemporaryFile() as file:
            with self.assertRaisesRegex(ValueError, "leanexport failed|missing theorem"):
                replay.export("CryptoAutomation", ["CryptoAutomation.Sequence.fold_rel",
                                                    "CryptoAutomation.NoSuchTheorem"], file)


if __name__ == "__main__":
    unittest.main()

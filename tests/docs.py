#!/usr/bin/env python3
"""Type-check each document's Lean blocks as one file, in reading order."""

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
checked = 0
for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
    snippets = re.findall(r"^```lean\n(.*?)^```$", path.read_text(), flags=re.S | re.M)
    if snippets:
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            input="\n".join(snippets),
            text=True,
            cwd=ROOT,
            check=True,
        )
        print(f"Checked {len(snippets)} Lean blocks in {path.name}")
        checked += len(snippets)
if checked == 0:
    raise SystemExit("no Lean snippets found")

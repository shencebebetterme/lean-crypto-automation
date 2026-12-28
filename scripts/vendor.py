#!/usr/bin/env python3
"""Pin a Lean-only copy of this package in another Lake project."""

import argparse
import hashlib
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAME = "lean-crypto-automation"
ORIGIN = "https://github.com/shencebebetterme/" + NAME
EXPORT = ("CryptoAutomation", "CryptoAutomation.lean", "lean-toolchain",
          "lakefile.toml", "lake-manifest.json", "scripts/replay.py")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def files(revision):
    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    paths = git("ls-tree", "--name-only", "-r", commit, "--", *EXPORT).decode().splitlines()
    bundle = {p: git("show", f"{commit}:{p}") for p in paths}
    bundle["UPSTREAM"] = f"{ORIGIN}\n{commit}\n".encode()
    bundle["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(blob).hexdigest()}  {p}\n" for p, blob in sorted(bundle.items())
    ).encode()
    return bundle


def require_match(dest, bundle):
    dirty = []
    for p, data in bundle.items():
        target = dest / p
        if target.is_symlink() or not target.is_file() or target.read_bytes() != data:
            dirty.append(p)
    for target in (dest / "CryptoAutomation").rglob("*.lean"):
        name = target.relative_to(dest).as_posix()
        if name not in bundle:
            dirty.append(name)
    if dirty:
        raise SystemExit("snapshot mismatch in " + ", ".join(dirty))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="destination Lake package, not its vendor folder")
    parser.add_argument("--revision", help="default HEAD, or the recorded commit in check mode")
    parser.add_argument("--check", action="store_true", help="read-only comparison with Git objects")
    args = parser.parse_args()
    project = args.project.resolve()
    if project == ROOT or not any((project / f"lakefile.{ext}").is_file() for ext in ("lean", "toml")):
        raise SystemExit("destination must be another Lake package")
    dest = project / "vendor" / NAME
    if any(p.is_symlink() for p in (dest.parent, dest, dest / "CryptoAutomation", dest / "scripts")):
        raise SystemExit("refusing a symlinked destination")
    previous = {}
    if dest.exists():
        ref = dest / "UPSTREAM"
        if ref.is_symlink() or not ref.is_file():
            raise SystemExit("destination exists without snapshot metadata")
        origin, revision = ref.read_text().splitlines()
        if origin != ORIGIN:
            raise SystemExit("different upstream in destination")
        previous = files(revision)
        require_match(dest, previous)
    if args.check:
        if not previous:
            raise SystemExit("no snapshot found")
        if args.revision:
            require_match(dest, files(args.revision))
        print(f"Verified {dest} against its Git revision")
        return
    bundle = files(args.revision or "HEAD")
    if (project / "lean-toolchain").read_bytes().strip() != bundle["lean-toolchain"].strip():
        raise SystemExit("toolchains differ")
    for name in bundle.keys() - previous.keys():
        path = dest / name
        if path.exists() or path.is_symlink():
            raise SystemExit(f"refusing to overwrite {path}")
    for name, data in bundle.items():
        path = dest / name
        if data != previous.get(name):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    for name in previous.keys() - bundle.keys():
        (dest / name).unlink()
    require_match(dest, bundle)
    print(f"Wrote {dest} from {bundle['UPSTREAM'].decode().splitlines()[1]}")


if __name__ == "__main__":
    main()

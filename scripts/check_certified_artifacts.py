#!/usr/bin/env python3
"""Check the lean-svm pin and the compiled programs (stdlib only).

1. The pinned `lean-svm` revision is the same in `lakefile.toml`, `lake-manifest.json` and `README.md`.
2. Every program in `programs.json` has the listed size and SHA-256. By default the files present in `build/` are
   compared. `--check-build-dir <dir>` requires every one of them in `<dir>`; `--no-build-dir` skips them.
"""
import argparse
from bisect import bisect_right
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SHA_RE = re.compile(r"(?<![\w])[0-9a-fA-F]{7,40}(?![\w])")


def pinned_lean_svm_rev() -> str:
    """Verify and return the 40-char `lean-svm` commit SHA from Lake files."""
    config = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    pins = []
    for table in re.split(r"^\s*\[\[require\]\]\s*(?:#.*)?$", config, flags=re.M)[1:]:
        table = re.split(r"^\s*\[", table, maxsplit=1, flags=re.M)[0]
        fields = {
            m[1]: json.loads(m[2])
            for m in re.finditer(
                r'^\s*(name|rev)\s*=\s*("(?:[^"\\]|\\.)*")\s*(?:#.*)?$',
                table,
                re.M,
            )
        }
        if fields.get("name") == "lean-svm":
            pins.append(fields.get("rev"))
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))[
        "packages"
    ]
    manifest = [p["rev"] for p in packages if p["name"].strip("«»") == "lean-svm"]
    if len(pins) != 1 or len(manifest) != 1:
        raise ValueError("expected exactly one lean-svm pin in lakefile.toml and lake-manifest.json")
    if pins != manifest or not re.fullmatch(r"[0-9a-f]{40}", pins[0] or ""):
        raise ValueError(f"Lake lean-svm pin mismatch: {pins} vs {manifest}")
    return pins[0]


def check_doc_pins(pin: str, errors: list[str]) -> None:
    """Verify README.md references the pinned lean-svm revision."""
    for doc_name in ("README.md",):
        path = ROOT / doc_name
        if not path.is_file():
            errors.append(f"missing doc file {path.relative_to(ROOT)}")
            continue
        text = path.read_text(encoding="utf-8")
        if pin not in text:
            errors.append(
                f"{doc_name}: missing full pinned lean-svm revision {pin}"
            )
        lines = text.splitlines(keepends=True)
        starts: list[int] = []
        pos = 0
        for line in lines:
            starts.append(pos)
            pos += len(line)
        for m in SHA_RE.finditer(text):
            line_idx = bisect_right(starts, m.start()) - 1
            line = lines[line_idx]
            if "lean-svm" not in line:
                continue
            sha = m.group(0).lower()
            if sha != pin[: len(sha)]:
                errors.append(
                    f"{doc_name}:{line_idx + 1}: lean-svm revision drift {sha} "
                    f"(expected prefix of {pin})"
                )


def check_build_dir(build_dir: Path, strict: bool, errors: list[str]) -> str:
    """Compare the programs in `build_dir` with `programs.json`. Returns a line about what was compared."""
    programs = json.loads((ROOT / "programs.json").read_text(encoding="utf-8"))
    checked = 0
    for program in programs:
        path = build_dir / program["file"]
        if not path.is_file():
            if strict:
                errors.append(f"missing compiled program: {path}")
            continue
        data = path.read_bytes()
        if len(data) != program["size"]:
            errors.append(f"{path}: size {len(data)} != expected {program['size']}")
        if hashlib.sha256(data).hexdigest() != program["sha256"]:
            errors.append(f"{path}: sha256 {hashlib.sha256(data).hexdigest()} != expected {program['sha256']}")
        checked += 1
    return f"compared {checked}/{len(programs)} programs in {build_dir}"


def main() -> int:
    parser = argparse.ArgumentParser(description="Check the lean-svm pin and the compiled programs.")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check-build-dir", type=Path, help="require every program in this directory")
    group.add_argument("--no-build-dir", action="store_true", help="do not look at build/")
    args = parser.parse_args()

    errors: list[str] = []
    pin = pinned_lean_svm_rev()
    check_doc_pins(pin, errors)
    status = "no programs compared"
    if args.check_build_dir is not None:
        status = check_build_dir(args.check_build_dir, True, errors)
    elif not args.no_build_dir:
        status = check_build_dir(ROOT / "build", False, errors)
    for error in errors:
        print(f"ERROR: {error}", file=sys.stderr)
    if errors:
        return 1
    print(f"CERTIFIED_ARTIFACTS=OK (pin={pin[:7]}, {status})")
    return 0


if __name__ == "__main__":
    sys.exit(main())

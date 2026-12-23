#!/usr/bin/env python3
"""Verify certified-artifact index parity, lean-svm pin docs, and optional ELF outputs.

Checks (stdlib only):
  1. Pinned `lean-svm` revision matches across `lakefile.toml`, `lake-manifest.json`,
     `README.md`, and `INVARIANTS.md`.
  2. `Percolator/Verify/TypedCertifiedIndex.lean` lists all 12 `TypedCertified*` targets
     with unique entries, unique 64-hex SHA-256 digests, unique `.so` filenames, and
     positive sizes.
  3. Every one of the 12 `Percolator/Verify/TypedCertified*.lean` leaves matches
     `TypedCertifiedIndex` on `expectedElfSize`, `expectedSha256Hex`, entrypoint
     symbol, and `abiMode` (`cursorScratch` vs `directAbi`), and no unindexed leaf
     defines `expectedElfSize` / `expectedSha256Hex`.
  4. `scripts/build-and-test.sh` compiles every indexed target with `--certify`.
  5. Compiled `.so` ELFs match their pinned byte size and FIPS 180-4 SHA-256 digest.
     By default `build/` is scanned: ELFs present there are checked, and ones absent are
     reported as not checked (not a failure). `--check-build-dir <dir>` instead requires
     every target to be present in `<dir>` and match; `--no-build-dir` skips the scan.
"""
import argparse
from bisect import bisect_right
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
INDEX_PATH = ROOT / "Percolator" / "Verify" / "TypedCertifiedIndex.lean"
VERIFY_DIR = ROOT / "Percolator" / "Verify"
BUILD_SCRIPT = ROOT / "scripts" / "build-and-test.sh"

SHA_RE = re.compile(r"(?<![\w])[0-9a-fA-F]{7,40}(?![\w])")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def strip_lean_comments(text: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments."""
    out: list[str] = []
    i, n = 0, len(text)
    block_depth = 0
    in_string = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append(c)
                i += 1
        elif in_string:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif c == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if c == '"':
                in_string = True
                out.append(c)
                i += 1
            elif c == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif c == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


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
    """Verify README.md and INVARIANTS.md reference the pinned lean-svm revision."""
    for doc_name in ("README.md", "INVARIANTS.md"):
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


def extract_block(text: str, start_re: re.Pattern[str]) -> str:
    """Extract a Lean declaration block from `start_re` up to the next top-level decl."""
    m = start_re.search(text)
    if not m:
        raise ValueError(f"missing declaration matching {start_re.pattern}")
    rest = text[m.end() :]
    end_m = re.search(
        r"^(?:def|theorem|inductive|structure|abbrev|end|private|protected)\b",
        rest,
        re.M,
    )
    return rest[: end_m.start()] if end_m else rest


def parse_match_arms(block: str, val_pattern: str) -> tuple[dict[str, str], str | None]:
    """Parse `| .ctor => <val>` match arms and optional `| _ => <val>` wildcard."""
    arms: dict[str, str] = {}
    wildcard: str | None = None
    arm_re = re.compile(
        rf"^\s*\|\s*(?:\.([A-Za-z_][A-Za-z0-9_]*)|(_))\s*=>\s*({val_pattern})\s*$",
        re.M,
    )
    for m in arm_re.finditer(block):
        if m.group(1):
            ctor = m.group(1)
            if ctor in arms:
                raise ValueError(f"duplicate match arm for .{ctor}")
            arms[ctor] = m.group(3)
        else:
            wildcard = m.group(3)
    return arms, wildcard


def parse_index(errors: list[str]) -> dict[str, dict[str, object]]:
    """Parse `TypedCertifiedIndex.lean` and return per-target metadata."""
    if not INDEX_PATH.is_file():
        raise ValueError(f"missing {INDEX_PATH.relative_to(ROOT)}")
    stripped = strip_lean_comments(INDEX_PATH.read_text(encoding="utf-8"))

    target_block = extract_block(
        stripped, re.compile(r"^inductive\s+CertifiedTarget\b", re.M)
    )
    ctors = re.findall(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_]*)\s*$", target_block, re.M)
    all_block = extract_block(
        stripped,
        re.compile(r"^def\s+CertifiedTarget\.all\s*:\s*List\s+CertifiedTarget\s*:=", re.M),
    )
    all_list = re.findall(r"\.([A-Za-z_][A-Za-z0-9_]*)", all_block)
    if len(ctors) != 12 or len(set(ctors)) != 12:
        errors.append(f"TypedCertifiedIndex: expected 12 CertifiedTarget constructors, got {ctors}")
    if all_list != ctors:
        errors.append(
            f"TypedCertifiedIndex: CertifiedTarget.all {all_list} != constructors {ctors}"
        )

    entry_arms, entry_wc = parse_match_arms(
        extract_block(
            stripped,
            re.compile(r"^def\s+CertifiedTarget\.entry\s*:\s*CertifiedTarget\s*→\s*String", re.M),
        ),
        r'"[^"]+"',
    )
    size_arms, size_wc = parse_match_arms(
        extract_block(
            stripped,
            re.compile(r"^def\s+CertifiedTarget\.expectedSize\s*:\s*CertifiedTarget\s*→\s*Nat", re.M),
        ),
        r"\d+",
    )
    digest_arms, digest_wc = parse_match_arms(
        extract_block(
            stripped,
            re.compile(r"^def\s+CertifiedTarget\.expectedDigest\s*:\s*CertifiedTarget\s*→\s*String", re.M),
        ),
        r'"[^"]+"',
    )
    abi_arms, abi_wc = parse_match_arms(
        extract_block(
            stripped,
            re.compile(
                r"^def\s+CertifiedTarget\.abiMode\s*:\s*CertifiedTarget\s*→\s*CertifiedAbiMode",
                re.M,
            ),
        ),
        r"\.[A-Za-z_][A-Za-z0-9_]*",
    )
    elf_arms, elf_wc = parse_match_arms(
        extract_block(
            stripped,
            re.compile(r"^def\s+CertifiedTarget\.elfFile\s*:\s*CertifiedTarget\s*→\s*String", re.M),
        ),
        r'"[^"]+"',
    )

    if any(wc is not None for wc in (entry_wc, size_wc, digest_wc, elf_wc)):
        errors.append("TypedCertifiedIndex: unexpected wildcard arm in entry/size/digest/elfFile")

    targets: dict[str, dict[str, object]] = {}
    for ctor in all_list:
        entry_raw = entry_arms.get(ctor)
        size_raw = size_arms.get(ctor)
        digest_raw = digest_arms.get(ctor)
        abi_raw = abi_arms.get(ctor, abi_wc)
        elf_raw = elf_arms.get(ctor)
        if not all([entry_raw, size_raw, digest_raw, abi_raw, elf_raw]):
            errors.append(f"TypedCertifiedIndex: incomplete metadata for .{ctor}")
            continue
        entry = entry_raw.strip('"')
        size = int(size_raw)
        digest = digest_raw.strip('"')
        abi = abi_raw.lstrip(".")
        elf = elf_raw.strip('"')
        if size <= 0:
            errors.append(f"TypedCertifiedIndex: non-positive expectedSize {size} for .{ctor}")
        if not HEX64_RE.fullmatch(digest):
            errors.append(f"TypedCertifiedIndex: invalid sha256 '{digest}' for .{ctor}")
        if abi not in ("cursorScratch", "directAbi"):
            errors.append(f"TypedCertifiedIndex: invalid abiMode '{abi}' for .{ctor}")
        targets[ctor] = {
            "entry": entry,
            "size": size,
            "digest": digest,
            "abiMode": abi,
            "elfFile": elf,
        }

    for field in ("entry", "digest", "elfFile"):
        vals = [str(info[field]) for info in targets.values()]
        if len(vals) != len(set(vals)):
            errors.append(f"TypedCertifiedIndex: duplicate {field} values")

    return targets


def leaf_path_for_ctor(ctor: str) -> Path:
    return VERIFY_DIR / f"TypedCertified{ctor[0].upper()}{ctor[1:]}.lean"


def check_leaves(targets: dict[str, dict[str, object]], errors: list[str]) -> None:
    """Verify 100% parity between `TypedCertifiedIndex` and all 12 leaf files."""
    expected_leaves = {leaf_path_for_ctor(ctor) for ctor in targets}
    discovered_leaves = set()
    for path in sorted(VERIFY_DIR.glob("TypedCertified*.lean")):
        if path == INDEX_PATH:
            continue
        stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
        if re.search(r"\bdef\s+(?:expectedElfSize|expectedSha256Hex)\b", stripped):
            discovered_leaves.add(path)
    unindexed = sorted(discovered_leaves - expected_leaves)
    for path in unindexed:
        errors.append(f"unindexed TypedCertified leaf with pinned ELF constants: {path.relative_to(ROOT)}")

    for ctor, info in targets.items():
        leaf = leaf_path_for_ctor(ctor)
        if not leaf.is_file():
            errors.append(f"missing leaf file {leaf.relative_to(ROOT)} for .{ctor}")
            continue
        stripped = strip_lean_comments(leaf.read_text(encoding="utf-8"))
        sz_m = re.search(r"\bdef\s+expectedElfSize\s*:\s*Nat\s*:=\s*(\d+)", stripped)
        sha_m = re.search(
            r'\bdef\s+expectedSha256Hex\s*:\s*String\s*:=\s*"([0-9a-fA-F]+)"',
            stripped,
        )
        if not sz_m:
            errors.append(f"{leaf.name}: missing `def expectedElfSize : Nat := ...`")
        elif int(sz_m.group(1)) != info["size"]:
            errors.append(
                f"{leaf.name}: expectedElfSize {sz_m.group(1)} != index {info['size']}"
            )
        if not sha_m:
            errors.append(f"{leaf.name}: missing `def expectedSha256Hex : String := ...`")
        elif sha_m.group(1) != info["digest"]:
            errors.append(
                f"{leaf.name}: expectedSha256Hex {sha_m.group(1)} != index {info['digest']}"
            )

        if "StrictElfArtifact" in stripped:
            errors.append(f"{leaf.name}: legacy `StrictElfArtifact` reference found in code")
        if not re.search(r"\bCheckedArtifact\s+expectedElfSize\s+expectedSha256Hex\b", stripped):
            errors.append(
                f"{leaf.name}: missing `CheckedArtifact expectedElfSize expectedSha256Hex`"
            )

        expected_entry = str(info["entry"])
        # A raw program names `<Module>.entrypoint`; a program of declared handlers names `<Module>.entry`.
        symbol = expected_entry.rsplit(".", 1)[1]
        entries = set(re.findall(rf"\b([A-Za-z0-9_.]+\.{symbol})\b", stripped))
        if not entries:
            errors.append(f"{leaf.name}: missing `<Module>.{symbol}` reference")
        else:
            for raw_entry in sorted(entries):
                resolved = raw_entry if raw_entry.startswith("Percolator.") else f"Percolator.{raw_entry}"
                if resolved != expected_entry:
                    errors.append(
                        f"{leaf.name}: entrypoint `{raw_entry}` (resolved `{resolved}`) "
                        f"!= index `{expected_entry}`"
                    )

        has_cursor = "CheckedCursorRuntimeObligations" in stripped
        # The SDK command generates a FullCursorReplayCertificate theorem for this exact dispatch and pin.
        short = expected_entry.removeprefix("Percolator.")
        dispatch = short.removesuffix(".entrypoint") + ".dispatch" if symbol == "entrypoint" else short
        wrapper = re.search(
            rf"^checked_dispatch\s+\w+\s+for\s+{re.escape(dispatch)}\s+with\s+rows\s+else\s+[\w.]+"
            r"\s+cursor_replay\s+\w+\s+at\s+expectedElfSize\s+expectedSha256Hex\b",
            stripped,
            re.M,
        )
        has_cursor_replay = wrapper is not None or "FullCursorReplayCertificate" in stripped
        has_direct = "DirectRuntimeObligations" in stripped
        has_direct_replay = "FullReplayCertificate" in stripped
        abi_mode = info["abiMode"]
        if abi_mode == "cursorScratch" and (
            not has_cursor or not has_cursor_replay or has_direct or has_direct_replay
        ):
            errors.append(
                f"{leaf.name}: abiMode mismatch (index=cursorScratch, "
                f"cursor={has_cursor}, cursorReplay={has_cursor_replay}, "
                f"direct={has_direct}, directReplay={has_direct_replay})"
            )
        elif abi_mode == "directAbi" and (
            not has_direct or not has_direct_replay or has_cursor or has_cursor_replay
        ):
            errors.append(
                f"{leaf.name}: abiMode mismatch (index=directAbi, "
                f"cursor={has_cursor}, cursorReplay={has_cursor_replay}, "
                f"direct={has_direct}, directReplay={has_direct_replay})"
            )


def check_build_script(targets: dict[str, dict[str, object]], errors: list[str]) -> None:
    """Verify `scripts/build-and-test.sh` builds every certified target with `--certify`."""
    if not BUILD_SCRIPT.is_file():
        errors.append(f"missing {BUILD_SCRIPT.relative_to(ROOT)}")
        return
    script_text = BUILD_SCRIPT.read_text(encoding="utf-8")
    built = dict(
        re.findall(
            r'build\s+[A-Za-z0-9_.]+\s+([A-Za-z0-9_.]+)\s+-o\s+build/([^\s\\]+)\s+--certify',
            script_text,
        )
    )
    for ctor, info in targets.items():
        entry = str(info["entry"])
        elf = str(info["elfFile"])
        if entry not in built:
            errors.append(f"scripts/build-and-test.sh: missing `--certify` build for {entry} (.{ctor})")
        elif built[entry] != elf:
            errors.append(
                f"scripts/build-and-test.sh: {entry} outputs build/{built[entry]}, expected build/{elf}"
            )


def check_build_dir(
    build_dir: Path,
    targets: dict[str, dict[str, object]],
    errors: list[str],
    notes: list[str],
    *,
    strict: bool,
) -> int:
    """Verify compiled `.so` ELFs in `build_dir` match the pinned size and SHA-256.

    An ELF that is present but wrong is always an error. A missing ELF (or a missing
    `build_dir`) is an error only when `strict` (an explicit `--check-build-dir`); in the
    default scan it is recorded in `notes` as "not checked". Returns the number of ELFs
    actually checked.
    """
    if not build_dir.is_dir():
        if strict:
            errors.append(f"build directory not found: {build_dir}")
        else:
            notes.append(f"{build_dir} not present; compiled ELFs not checked")
        return 0
    checked = 0
    missing: list[str] = []
    for ctor, info in targets.items():
        elf_path = build_dir / str(info["elfFile"])
        if not elf_path.is_file():
            if strict:
                errors.append(f"missing compiled ELF for .{ctor}: {elf_path}")
            else:
                missing.append(str(info["elfFile"]))
            continue
        data = elf_path.read_bytes()
        actual_size = len(data)
        actual_sha = hashlib.sha256(data).hexdigest()
        if actual_size != info["size"]:
            errors.append(
                f"{elf_path}: size {actual_size} != expected {info['size']} (.{ctor})"
            )
        if actual_sha != info["digest"]:
            errors.append(
                f"{elf_path}: sha256 {actual_sha} != expected {info['digest']} (.{ctor})"
            )
        checked += 1
    if not strict and missing:
        notes.append(
            f"{len(missing)}/{len(targets)} compiled ELF(s) not present in {build_dir} "
            f"and not checked: {', '.join(sorted(missing))}"
        )
    return checked


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify TypedCertifiedIndex parity, lean-svm pin docs, and optional ELF artifacts."
    )
    build_dir_options = parser.add_mutually_exclusive_group()
    build_dir_options.add_argument(
        "--check-build-dir",
        type=Path,
        default=None,
        help="Directory of compiled .so ELFs to verify strictly (every target must be present "
        "and match). Overrides the default scan of build/.",
    )
    build_dir_options.add_argument(
        "--no-build-dir",
        action="store_true",
        help="Skip the default scan of build/ (cannot be combined with --check-build-dir).",
    )
    args = parser.parse_args()

    errors: list[str] = []
    try:
        pin = pinned_lean_svm_rev()
    except (OSError, ValueError, KeyError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    check_doc_pins(pin, errors)
    try:
        targets = parse_index(errors)
    except (OSError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    check_leaves(targets, errors)
    check_build_script(targets, errors)

    notes: list[str] = []
    if args.check_build_dir is not None:
        checked_dir = args.check_build_dir
        checked_elves = check_build_dir(checked_dir, targets, errors, notes, strict=True)
    elif args.no_build_dir:
        checked_dir = None
        checked_elves = 0
        notes.append("default build/ scan skipped (--no-build-dir)")
    else:
        checked_dir = ROOT / "build"
        checked_elves = check_build_dir(checked_dir, targets, errors, notes, strict=False)

    for note in notes:
        print(f"NOTE: {note}", file=sys.stderr)

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        print(
            f"CERTIFIED_ARTIFACTS=FAIL (targets={len(targets)}, errors={len(errors)}, pin={pin[:7]})",
            file=sys.stderr,
        )
        return 1

    elf_status = (
        f", checked_elves={checked_elves}/{len(targets)} ({checked_dir})"
        if checked_elves
        else ", checked_elves=0"
    )
    print(
        f"CERTIFIED_ARTIFACTS=OK (targets={len(targets)}/12, pin={pin[:7]}{elf_status})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

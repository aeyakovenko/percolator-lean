#!/usr/bin/env python3
"""Check that every Lean module under Percolator/ is transitively imported.

Every `.lean` file under `Percolator/` is transitively reachable from `Percolator.lean` (stdlib only).

Run from any directory: python3 -B /path/to/repo/scripts/check_orphans.py
"""
from collections import deque
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
IMPORT_RE = re.compile(
    r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.']*)$"
)


def path_to_module(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def strip_lean_comments(text: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments."""
    out = []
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


def parse_imports(path: Path) -> list[str]:
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
    imports = []
    for raw_line in stripped.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m = IMPORT_RE.match(line)
        if m:
            imports.append(m.group(1))
    return imports


def transitive_closure(graph: dict[str, list[str]], start: str) -> set[str]:
    seen = set()
    queue = deque([start])
    while queue:
        mod = queue.popleft()
        if mod in seen:
            continue
        seen.add(mod)
        for dep in graph.get(mod, ()):
            if dep not in seen:
                queue.append(dep)
    return seen


def main() -> int:
    root_file = ROOT / "Percolator.lean"
    if not root_file.is_file():
        print(f"ERROR: missing root file {root_file}", file=sys.stderr)
        return 1

    percolator_dir = ROOT / "Percolator"
    if not percolator_dir.is_dir():
        print(f"ERROR: missing directory {percolator_dir}", file=sys.stderr)
        return 1

    all_files = [root_file] + sorted(percolator_dir.rglob("*.lean"))
    mod_to_file = {path_to_module(p): p for p in all_files}

    graph: dict[str, list[str]] = {}
    missing_imports: list[tuple[str, str]] = []
    for mod, path in mod_to_file.items():
        deps = []
        for imp in parse_imports(path):
            if imp == "Percolator" or imp.startswith("Percolator."):
                if imp in mod_to_file:
                    deps.append(imp)
                else:
                    missing_imports.append((mod, imp))
        graph[mod] = deps

    percolator_modules = {m for m in mod_to_file if m != "Percolator"}
    orphans = sorted(percolator_modules - transitive_closure(graph, "Percolator"))

    if missing_imports:
        print("Broken Percolator.* imports:")
        for mod, imp in missing_imports:
            print(f"  {mod} -> {imp} (missing file)")

    if orphans:
        print(f"Orphaned from Percolator.lean ({len(orphans)}):")
        for mod in orphans:
            print(f"  {mod} ({mod_to_file[mod].relative_to(ROOT)})")

    reachable = f"REACHABLE={len(percolator_modules) - len(orphans)}/{len(percolator_modules)}"
    if orphans or missing_imports:
        print(f"{reachable}, ORPHANS={len(orphans)}, BROKEN_IMPORTS={len(missing_imports)}")
        return 1

    print(f"{reachable}, ORPHANS=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())

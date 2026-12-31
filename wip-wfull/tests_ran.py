#!/usr/bin/env python3
"""usage: tests_ran.py <tree> <cargo test output>: every #[test] of the tree's committed svm-runner sources must be in the output."""
import re, subprocess, sys
tree, out = sys.argv[1:3]
git = lambda *a: subprocess.run(["git", "-C", tree, *a], capture_output=True, text=True, check=True).stdout
ran = {n.split("::")[-1] for n in re.findall(r"^test (\S+)", open(out, errors="replace").read(), re.M)}
want, other = [], []
for f in git("ls-files", "svm-runner").split("\n"):
    if f.endswith(".rs"):
        src = git("show", "HEAD:" + f)
        for cfg, n in re.findall(r"^([ \t]*#\[cfg[^\n]*\n)?[ \t]*#\[test\]\s*(?:#\[[^\n]*\]\s*|//[^\n]*\n\s*)*(?:pub\s+)?fn\s+(\w+)", src, re.M):
            (other if cfg else want).append((f, n))
gone = [x for x in want if x[1] not in ran]
print(f"tests named in the sources {len(want)}, not run {len(gone)}")
for f, n in other:
    if n not in ran: print(f"behind a #[cfg], not run here: {f} {n}")
for f, n in gone: print(f"ERROR: test did not run (stale runner?): {f} {n}")
sys.exit(1 if gone or not want else 0)

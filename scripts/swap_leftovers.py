#!/usr/bin/env python3
"""List what only the deleted program used.

usage: scripts/swap_leftovers.py [BASE]      (BASE: the commit before the swap, default origin/main)

Prints each declaration of a Lean file that still exists and that the files deleted since BASE mentioned, when no other
remaining text mentions it. Such a declaration is a candidate for deletion: read it, then delete it.
"""
import re
import subprocess
import sys

base = sys.argv[1] if len(sys.argv) > 1 else "origin/main"


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def code(text):
    """The text without comments, so that a mention in a docstring does not count as a use."""
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))


deleted = [f for f in git("diff", "--no-renames", "--name-only", "--diff-filter=D", base, "--", "*.lean").split()]
gone = "\n".join(code(git("show", f"{base}:{f}")) for f in deleted)
files = [f for f in git("ls-files", "*.lean").split()]
texts = {f: code(open(f).read()) for f in files}
word = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
uses = {}
for text in texts.values():
    for w in word.findall(text):
        uses[w] = uses.get(w, 0) + 1
mentioned = set(word.findall(gone))
decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(?:def|theorem|abbrev|structure|inductive|svm_struct)\s+([A-Za-z0-9_.']+)", re.M)
for f, text in texts.items():
    for name in decl.findall(text):
        last = name.split(".")[-1]
        if last in mentioned and uses.get(last, 0) <= 1:
            print(f"{f}: {name}")

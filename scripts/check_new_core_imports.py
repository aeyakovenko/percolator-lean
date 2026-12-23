#!/usr/bin/env python3
"""The new Core table and its statements and proofs must not import the old Core or its words over the old records,
directly or through other files.

Every page under `Core/Audit` is checked unless it is named in `OLD_PAGES`, the pages that leave with the old Core, so
a new page cannot slip through. Of `Core/Proofs`, the files that speak of the new records or import a handler the table
names are checked. Run from the repository root; exit code 1 on a path."""
import pathlib
import re
import sys

OLD = {"Percolator.Core." + name for name in [
    "Dispatch", "SimpleOps", "VaultOps", "TradeAndLiqOps", "Impl.SimpleOpsDsl", "Impl.AdminOpsDsl",
    "Impl.InitOpsDsl", "Impl.VaultPayoutsDsl", "Impl.Cash", "Impl.Core", "Impl.LiquidateDsl", "Impl.TradeDsl",
    "Impl.TradeMatcherDsl", "Impl.Withdraw"]}
# The pages of the old Core. They leave at the switch. Never add a page here to silence the check.
OLD_PAGES = {"Percolator.Core.Audit." + name for name in [
    "AdminAndOracle", "BufferAndIns", "Core", "Deposit", "InitPortfolio", "Ledger", "LiquidateDsl", "Money", "Pots",
    "PotsExact", "Risk", "TradeAndLiq", "Vocabulary", "WindDown", "Withdraw"]}
# words over the old records: a new page that reaches one says next to nothing
OLD |= {"Percolator.Core.Audit." + name for name in ["Money", "Vocabulary", "Ledger"]}
TABLE = "Percolator.Core.Program"


def imports(module):
    path = pathlib.Path(module.replace(".", "/") + ".lean")
    if not module.startswith("Percolator") or not path.exists():
        return []
    return re.findall(r"^import\s+(Percolator[\w.]*)", path.read_text(), re.M)


def reach(root):
    """Every module `root` imports, each with the module that leads to it."""
    parent = {root: None}
    queue = [root]
    for module in queue:
        for imported in imports(module):
            if imported not in parent:
                parent[imported] = module
                queue.append(imported)
    return parent


# what a file says when it is written against the new records
NEW_WORDS = re.compile(r"Percolator\.Records|\bRec\.(Market|Portfolio|Dex|Leg)\b|^svm_call", re.M)


def new_modules():
    handlers = {m for m in imports(TABLE) if m.startswith("Percolator.Core.Impl.")}
    new = [TABLE]
    for folder in ("Audit", "Proofs"):
        for path in sorted(pathlib.Path("Percolator/Core", folder).rglob("*.lean")):
            module = ".".join(path.with_suffix("").parts)
            if folder == "Audit":
                if module not in OLD_PAGES:
                    new.append(module)
            elif NEW_WORDS.search(path.read_text()) or handlers & set(imports(module)) or TABLE in imports(module):
                new.append(module)
    return new


def main():
    new = new_modules()
    bad = 0
    for root in new:
        parent = reach(root)
        for old in sorted(OLD & set(parent)):
            path = [old]
            while parent[path[-1]]:
                path.append(parent[path[-1]])
            print(" -> ".join(reversed(path)))
            bad += 1
            break
    print(f"{len(new)} new modules, {bad} of them reach the old Core")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

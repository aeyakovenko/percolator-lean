#!/usr/bin/env python3
"""Check that check_docs.py refuses broken links (stdlib only). Run: python3 -B scripts/test_check_docs.py"""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

CHECK = Path(__file__).resolve().parent / 'check_docs.py'
PIN = '0' * 40
GOOD = '# One `thing`, and_more\n\n## Twice\n\n## Twice\n'


def run(files):
    """Run the check on a repository that holds `files`; return its exit status and output."""
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        files = {'scripts/check_docs.py': CHECK.read_text(encoding='utf-8'),
                 'lakefile.toml': f'[[require]]\nname = "lean-svm"\nrev = "{PIN}"\n',
                 'lake-manifest.json': json.dumps({'packages': [{'name': 'lean-svm', 'rev': PIN}]}),
                 'GOOD.md': GOOD, 'Page.lean': 'def Price.new := 0\n', **files}
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding='utf-8')
        done = subprocess.run([sys.executable, '-I', str(root / 'scripts/check_docs.py')],
                              capture_output=True, text=True)
        return done.returncode, done.stdout


CASES = [  # file, its text, the error it must give; None if it is fine
    ('A.md', '[a](GOOD.md) [b](GOOD.md#one-thing-and_more) [c](GOOD.md#twice-1) [d](#here)\n\n# Here\n', None),
    ('docs/a.md', '[a](../GOOD.md#twice) [b](https://example.org/x.md#y)\n', None),
    ('A.md', '[a](Gone.lean)\n', 'missing target: Gone.lean'),
    ('A.md', '[a][r]\n\n[r]: Gone.md\n', 'missing target: Gone.md'),
    ('A.md', '[a](GOOD.md#gone)\n', 'missing heading: GOOD.md#gone'),
    ('A.md', '[a](#gone)\n', 'missing heading: #gone'),
    ('docs/a.md', '[a](GOOD.md)\n', 'docs/a.md:1: missing target: GOOD.md'),
    ('A.md', '[a](scripts/check_docs.py) (`Gone`)\n[b](GOOD.md) (`Gone`)\n', None),
    ('A.md', '[a](Page.lean) (`Price.new`)\n', None),
    ('A.md', '[a](Page.lean) (`Gone`)\n', "name 'Gone' is not in Page.lean"),
]


def main():
    failed = 0
    for name, text, error in CASES:
        status, output = run({name: text})
        if (status, output.count('ERROR: ')) != ((0, 0) if error is None else (1, 1)) or (error or '') not in output:
            failed += 1
            print(f'FAIL {name} {text!r}: exit {status}\n{output}')
    print(f'CHECK_DOCS_TESTS={len(CASES) - failed}/{len(CASES)}')
    return int(bool(failed))


if __name__ == '__main__':
    sys.exit(main())

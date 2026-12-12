#!/usr/bin/env python3
"""Check root Markdown source anchors, compiler pins, and wording (stdlib only).

Run from any directory: python3 /path/to/repo/scripts/check_docs.py
Lean namespace prefixes in labels are allowed to be implicit in declarations.
"""
import json
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
INLINE = re.compile(r'\[([^\]\n]*)\]\(\s*<?([^\s<>]+?)>?(?:\s+"[^"\n]*")?\s*\)')
REFERENCE = re.compile(r'^ {0,3}\[([^\]\n]+)\]:\s*<?([^\s<>]+)>?', re.M)
ANCHOR = re.compile(r'^(.*?)#L(\d+)(?:-L?(\d+))?$')
SHA = re.compile(r'(?<![\w])[0-9a-fA-F]{40}(?![\w])|(?<![\w])[0-9a-fA-F]{8}(?![\w])')
IDENTIFIER = re.compile(r"^[A-Za-z_\u0080-\uffff][\w.'\u0080-\uffff]*$")
DECLARATION = re.compile(
    r"^\s*(?:@\[.*?\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|def|structure|inductive|abbrev|opaque|axiom|svm_struct|audit_alias|story_theorem)"
    r"\s+([\w.']+)")


def pinned_sha():
    # Parse Lake's [[require]] tables on Python 3.10 as well as newer Python.
    # Only the name/rev string fields are needed; json decodes TOML basic strings.
    config = (ROOT / 'lakefile.toml').read_text(encoding='utf-8')
    pins = []
    for table in re.split(r'^\s*\[\[require\]\]\s*(?:#.*)?$', config, flags=re.M)[1:]:
        table = re.split(r'^\s*\[', table, maxsplit=1, flags=re.M)[0]
        fields = dict((m[1], json.loads(m[2])) for m in re.finditer(
            r'^\s*(name|rev)\s*=\s*("(?:[^"\\]|\\.)*")\s*(?:#.*)?$', table, re.M))
        if fields.get('name') == 'lean-svm':
            pins.append(fields.get('rev'))
    packages = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    manifest = [p['rev'] for p in packages if p['name'].strip('«»') == 'lean-svm']
    if len(pins) != 1 or len(manifest) != 1:
        raise ValueError('expected one lean-svm pin in each Lake file')
    if pins != manifest or not re.fullmatch(r'[0-9a-f]{40}', pins[0] or ''):
        raise ValueError(f'Lake lean-svm pin mismatch: {pins} vs {manifest}')
    return pins[0]


def main():
    errors = []
    counts = dict(anchors=0, sha=0, oob=0, identifiers=0, drift=0)
    try:
        pin = pinned_sha()
    except (OSError, ValueError, KeyError) as exc:
        print(f'ERROR: {exc}')
        return 1
    cache = {}
    docs = sorted(ROOT.glob('*.md'))
    for doc in docs:
        source = doc.read_text(encoding='utf-8')

        def report(offset, message):
            line = source.count('\n', 0, offset) + 1
            errors.append(f'{doc.name}:{line}: {message}')

        forbidden = re.compile(r'\b' + 'r' + r'ug(?:ged|-free)?\b', re.I)
        for match in forbidden.finditer(source):
            report(match.start(), 'forbidden wording')
        # Catch unescaped `|` inside backticks on GFM table rows (breaks GitHub table columns).
        pos = 0
        for row in source.splitlines(keepends=True):
            if row.lstrip().startswith('|'):
                for tick in re.finditer(r'`([^`\n]+)`', row):
                    if re.search(r'(?<!\\)\|', tick.group(1)):
                        report(pos + tick.start(), f'unescaped pipe in table code span: `{tick.group(1)}`')
            pos += len(row)
        # Include wrapped prose and table entries, without treating unrelated
        # projects' revisions or hexadecimal constants as compiler pins.
        for match in SHA.finditer(source):
            boundary = source.rfind('\n\n', 0, match.start())
            start = boundary + 2 if boundary >= 0 else 0
            end = source.find('\n\n', match.end())
            paragraph = source[start:end if end != -1 else len(source)]
            if 'lean-svm' not in paragraph:
                continue
            counts['sha'] += 1
            if match[0].lower() != pin[:len(match[0])]:
                counts['drift'] += 1
                report(match.start(), f'SHA drift: {match[0]} (expected {pin[:len(match[0])]})')
        for pattern in (INLINE, REFERENCE):
            for match in pattern.finditer(source):
                label, url = match.groups()
                if urlsplit(url).scheme or url.startswith('//'):
                    continue
                anchor = ANCHOR.fullmatch(url)
                if not anchor:
                    if '#L' in url:
                        report(match.start(), f'malformed line anchor: {url}')
                    continue
                counts['anchors'] += 1
                path, first, last = anchor.groups()
                first, last = int(first), int(last or first)
                target = doc.parent / unquote(path)
                if not target.is_file():
                    report(match.start(), f'missing target: {path}')
                    continue
                if target not in cache:
                    cache[target] = target.read_text(encoding='utf-8').splitlines()
                lines = cache[target]
                if not 1 <= first <= last <= len(lines):
                    counts['oob'] += 1
                    report(match.start(), f'OOB anchor: {url} ({len(lines)} lines)')
                    continue
                for embedded in re.finditer(r'#L(\d+)(?:-L?(\d+))?', label):
                    if int(embedded[1]) != first or (embedded[2] and int(embedded[2]) != last):
                        counts['identifiers'] += 1
                        report(match.start(), f'label anchor differs from URL: {label} -> {url}')
                for filename in re.findall(r'([\w.-]+\.\w+)#L\d+', label):
                    if filename != target.name:
                        counts['identifiers'] += 1
                        report(match.start(), f'label filename {filename} differs from {target.name}')
                window = lines[max(0, first - 2):min(len(lines), first + 1)]
                declarations = [m[1] for line in window if (m := DECLARATION.match(line))]
                for identifier in re.findall(r'`([^`]+)`', label):
                    if not IDENTIFIER.fullmatch(identifier):
                        continue
                    # Qualified names are written unqualified inside namespaces.
                    present = any(identifier == name or identifier.endswith('.' + name)
                                  for name in declarations)
                    if not present:
                        counts['identifiers'] += 1
                        report(match.start(), f'identifier {identifier!r} absent at {url} (±1 line)')
                if re.search(r'\.\w+#L\d+', label) and not declarations:
                    counts['identifiers'] += 1
                    report(match.start(), f'filename anchor is not at a declaration: {url}')
    for error in errors:
        print('ERROR: ' + error)
    status = 'OK' if not errors else 'FAIL'
    print(f"TOTAL_ANCHORS={counts['anchors']} {status}, SHA={pin} {status} "
          f"(SHA_REFERENCES={counts['sha']}, MARKDOWN_FILES={len(docs)})")
    print(f"ERRORS={len(errors)}, OOB_ANCHORS={counts['oob']}, "
          f"MISMATCHED_IDENTIFIERS={counts['identifiers']}, SHA_DRIFT={counts['drift']}")
    return int(bool(errors))


if __name__ == '__main__':
    sys.exit(main())

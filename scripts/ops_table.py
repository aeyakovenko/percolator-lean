#!/usr/bin/env python3
"""Check OPS.md against the dispatchers of the programs, or rewrite it with --write.

Read from the code: the ops of each program, and whether the deployed handler is declared from the input on. That
means `dsl_entry` or `.entry`, with no code in front that unpacks accounts. A handler may read a byte of the
instruction to pick one of several declared entries. A declared handler has an older form if its type is one that
lean-svm#210 removes. The other columns of OPS.md are kept by hand.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / 'OPS.md'
PROGRAMS = {
    'Core': 'Core.Dispatch', 'Insurance': 'InsuranceModule', 'Governance': 'GovernanceModule',
    'Incentives': 'IncentivesModule', 'Vault': 'PercolatorVault', 'Reward': 'RewardModule',
    'OracleAdapter': 'OracleAdapter', 'EwmaOracle': 'EwmaOracle', 'PropAmm': 'Matcher',
    'OracleAmm': 'OracleAmmMatcher', 'LimitMatcher': 'LimitMatcher'}
ENTRY = re.compile(r'\bdsl_entry\b|\.entry(?:Timed|Pda)?\b')
BY_HAND = re.compile(r'nextCursor|parseStrict|[uU]npack|Cursor\.fixed|requireNonDup|\bstoreU\d+|\.set_')
OLD = re.compile(r':\s*(?:\w+\.)*(?:VerifiedHandler(?:Ev|NEv|2)?|Verified(?:Cpi|Close|Create|Tail|Realloc|PostStage)\w*'
                 r'|BranchHandler\w+|CpiUpdate2?)(?![\w.])')
START = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |noncomputable )*(?:def|abbrev|theorem|structure|namespace|end|open'
                   r'|instance|inductive|section|set_option|svm_\w+)\b[ \t]*(\S*)', re.M)
AUTO = re.compile(r'(?s)<!-- totals -->.*?<!-- end -->')


def sources(module):
    """The module and all Percolator modules below it, without comments."""
    todo, seen = [module], {}
    while todo:
        name = todo.pop()
        path = ROOT / 'Percolator' / (name.replace('.', '/') + '.lean')
        if name in seen or not path.exists():
            continue
        text = path.read_text(encoding='utf-8')
        todo += re.findall(r'^(?:public )?import Percolator\.(\S+)', text, re.M)
        seen[name] = re.sub(r'--.*', '', re.sub(r'(?s)/-.*?-/', '', text))
    return seen


def definitions(files, module):
    """Bodies by short name. The program's own namespace goes before the others."""
    out, own = {}, {}
    for text in files.values():
        starts = list(START.finditer(text))
        spaces = []
        for i, m in enumerate(starts):
            if m[0].startswith('namespace'):
                spaces.append(m[1])
            elif m[0].startswith('end') and spaces and spaces[-1] == m[1]:
                spaces.pop()
            if re.search(r'\b(def|abbrev)\b', m[0]):
                stop = starts[i + 1].start() if i + 1 < len(starts) else len(text)
                mine = '.'.join(spaces).startswith('Percolator.' + module.split('.')[0])
                (own if mine else out).setdefault(m[1].split('.')[-1], []).append(text[m.end():stop])
    return {**out, **own}


def rows_of(text, codes):
    """Pairs of opcode and handler, from an if-chain or a table."""
    pairs = re.findall(r'op == (\S+)\s+then\s+(\S+) input', text)
    if not pairs:
        pairs = re.findall(r'\((\d+), (?:\S*exactly \d+ )?([\w.]+)\)', text)
    return {int(op) if op.isdigit() else codes[op.split('.')[-1]]: h.split('.')[-1] for op, h in pairs}


def declared(name, defs, depth=0):
    bodies = defs.get(name, [])
    if len(bodies) != 1:
        sys.exit(f'{name}: {len(bodies)} definitions, cannot tell which one is deployed')
    body = bodies[0]
    if BY_HAND.search(body) or depth > 3:
        return False
    if ENTRY.search(body):
        return True
    # a choice between entries: `(KIND, entry)` in a table, or a plain call
    calls = re.findall(r'\(\w+, (\w+)\)', body) or re.findall(r':=\s*(?:do\s+)?(?:\w+\.)*(\w+) input\s*$', body)
    return bool(calls) and all(c in defs and declared(c, defs, depth + 1) for c in calls)


def older(name, defs, depth=0):
    """Does the handler, or one that it names, have a type of an older form?"""
    for text in defs.get(name, []):
        head = re.split(r':=|\bwhere\b', text, maxsplit=1)
        if OLD.search(head[0]):
            return True
        names = set(re.findall(r'\w+', head[-1])) - {name}
        if depth < 3 and 'SolanaM' in head[0] and any(older(n, defs, depth + 1) for n in names):
            return True
    return False


def from_code():
    layout = (ROOT / 'Percolator/Layout.lean').read_text(encoding='utf-8')
    codes = {m[1]: int(m[2]) for m in re.finditer(r'def (\w+)\s*: UInt8 := (\d+)', layout.split('namespace IxOp')[1])}
    out = {}
    for program, module in PROGRAMS.items():
        files = sources(module)
        defs = definitions(files, module)
        for op, handler in rows_of(files[module], codes).items():
            out[program, op] = declared(handler, defs) and ('yes, older form' if older(handler, defs) else 'yes')
    return out


def main():
    code, text = from_code(), DOC.read_text(encoding='utf-8')
    lines, seen, full, old, half, errors = text.split('\n'), set(), 0, 0, 0, []
    for i, line in enumerate(lines):
        cells = [c.strip() for c in line.strip('|').split('|')]
        if not line.startswith('|') or cells[0].rsplit(' ', 1)[0] not in PROGRAMS:
            continue
        program, op = cells[0].rsplit(' ', 1)
        key = program, int(op)
        if key in seen or key not in code:
            errors.append(f'{cells[0]}: twice in OPS.md, or not in the program')
            continue
        seen.add(key)
        now = code[key] or ('no' if cells[2].startswith('yes') else cells[2])
        if now != cells[2]:
            errors.append(f'{cells[0]}: OPS.md says "{cells[2]}", the code says "{now}"')
            cells[2] = now
            lines[i] = '| ' + ' | '.join(cells) + ' |'
        counts = cells[3] != 'in main' and not cells[4].startswith('not')  # green, and no second handler beside it
        full += now == 'yes' and counts
        old += now == 'yes, older form' and counts
        half += now == 'accounts by hand' and counts
    errors += [f'{p} {op}: missing in OPS.md' for p, op in sorted(set(code) - seen)]
    totals = (f'<!-- totals -->\n**{full} of {len(code)} operations are done.**\n'
              f'{old} more are declared from the input on, but in an older handler form.\n'
              f'{half} more run a declared handler that still gets its accounts from code by hand.\n<!-- end -->')
    new = AUTO.sub(lambda _: totals, '\n'.join(lines))
    if '--write' in sys.argv:
        DOC.write_text(new, encoding='utf-8')
    elif new != '\n'.join(lines):
        errors.append('the totals in OPS.md are old')
    print('\n'.join(errors) or f'OPS.md OK: {full} done, {old} in an older form, {half} accounts by hand, '
          f'{len(code)} ops')
    return bool(errors) and '--write' not in sys.argv


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""What a change reaches beyond the files that it touches. scripts/gate.sh asks.

    scripts/gate_scope.py importers BASE   modules that import a changed definition, however indirectly
    scripts/gate_scope.py implchecks BASE  the #impl_check files of the programs that contain a changed file
    scripts/gate_scope.py programs BASE    programs whose code changed since BASE while their hash in
                                           Verify/TypedCertifiedIndex.lean did not; exit 1 if there is one

A definition is all that others can depend on: definitions, records, instances, notations, attributes, imports, and the
statements of theorems. Comments, proofs, examples and #eval are not, and neither is a new definition or theorem.
"""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
INDEX = 'Percolator/Verify/TypedCertifiedIndex.lean'
WORDS = 'private|protected|noncomputable|partial|unsafe|local|scoped|public|meta'
HEAD = re.compile(rf'(?s)((?:@\[.*?\]\s*)?)(?:(?:{WORDS})\s+)*([\w#]+)')
IMPORT = re.compile(r'^(?:public )?(?:meta )?import (?:all )?([\w.]+)', re.M)
ROOTS = re.compile(r'Percolator|(?:.*\.)?(?:PromiseMasterIndex|Check)')
NOTHING = {'example', 'end'}
HARMLESS_IF_NEW = {'def', 'abbrev', 'theorem', 'lemma', 'structure', 'inductive', 'opaque', 'svm_struct', 'import',
                   'namespace', 'section', 'open', 'variable', 'set_option', 'universe'}


def git(*args):
    return subprocess.run(['git', *args], cwd=ROOT, capture_output=True, text=True)


def no_comments(text):
    """Block comments nest."""
    out, depth, i = [], 0, 0
    for m in re.finditer(r'/-|-/|--[^\n]*', text):
        if m.start() < i or (depth and m[0].startswith('--')):
            # `--/`-like ends inside a comment: look at the characters
            if depth and '-/' in m[0]:
                depth, i = depth - 1, m.start() + m[0].index('-/') + 2
            continue
        if m[0] == '/-':
            if not depth:
                out.append(text[i:m.start()])
            depth, i = depth + 1, m.end()
        elif m[0] == '-/' and depth:
            depth, i = depth - 1, m.end()
        elif not depth:
            out.append(text[i:m.start()])
            i = m.end()
    return ''.join(out) + ('' if depth else text[i:])


def statement(block):
    """A theorem without its proof."""
    depth = 0
    for i, c in enumerate(block):
        depth += (c in '([{⟨') - (c in ')]}⟩')
        if depth == 0 and (block.startswith(':=', i) or block.startswith('\n  | ', i)):
            return block[:i]
    return block


def definitions(text):
    """The parts of a file that others can depend on, each with its kind."""
    out, attribute = Counter(), ''
    for block in re.split(r'\n(?=[A-Za-z@#])', '\n' + no_comments(text)):
        block = attribute + block.strip()
        attribute = ''
        if not block:
            continue
        if re.fullmatch(r'(?s)@\[[^\n]*\]', block):
            attribute = block + ' '
            continue
        m = HEAD.match(block)
        kind = m[2] if m else '?'
        if kind.startswith('#') or kind in NOTHING:
            continue
        if kind in ('theorem', 'lemma'):
            block = statement(block)
        if m and m[1]:
            kind = '@' + kind       # an attribute may act on others: a new one counts too
        out[kind, ' '.join(block.split())] += 1
    return out


def differs(old, new, theorems=True):
    """Is a definition gone or different, or is there a new one that acts on others?"""
    old, new = definitions(old), definitions(new)
    gone = old - new
    more = {key for key in new - old if key[0] not in HARMLESS_IF_NEW}
    return any(theorems or key[0].lstrip('@') not in ('theorem', 'lemma') for key in [*gone, *more])


def changed(base, theorems=True):
    """Lean files under Percolator/ with a changed or deleted definition since `base`."""
    names = git('diff', '--name-only', '--no-renames', base, '--', 'Percolator').stdout.split()
    out = set()
    for name in names:
        before = git('show', f'{base}:{name}')
        if not name.endswith('.lean') or before.returncode:
            continue
        path = ROOT / name
        if not path.exists() or differs(before.stdout, path.read_text(encoding='utf-8'), theorems):
            out.add(name[:-5].replace('/', '.'))
    return out


def graph():
    out = {}
    for f in [ROOT / 'Percolator.lean', *(ROOT / 'Percolator').rglob('*.lean')]:
        out['.'.join(f.relative_to(ROOT).with_suffix('').parts)] = set(IMPORT.findall(f.read_text(encoding='utf-8')))
    return out


def importers(base):
    imports, reached = graph(), changed(base)
    old = set(reached)
    while True:
        more = {m for m, below in imports.items() if m not in reached and not ROOTS.fullmatch(m)
                and below & reached and not any(ROOTS.fullmatch(b) for b in below)}
        if not more:
            break
        reached |= more
    print('\n'.join(sorted((reached - old) & set(imports))))


def below(imports, module):
    """The Percolator modules that `module` needs, itself included."""
    todo, seen = [module], set()
    while todo:
        m = todo.pop()
        if m not in seen and m in imports:
            seen.add(m)
            todo += imports[m]
    return seen


def implchecks(base):
    """A hidden step in a file of Impl shows only in the check of its program, which does not import the file itself."""
    imports = graph()
    names = git('diff', '--name-only', '--no-renames', base, '--', 'Percolator').stdout.split()
    files = {name[:-5].replace('/', '.') for name in names if name.endswith('.lean')}
    print('\n'.join(sorted(m for m in imports if '.Verify.ImplCheck.' in m and below(imports, m) & files)))


def index(text):
    """Hash by ELF file name, from the certified index."""
    def table(name):
        body = text.split(f'def CertifiedTarget.{name} ')[1].split('\n\n')[0]
        return dict(re.findall(r'\| \.(\w+) => "([^"]*)"', body))
    files, digests = table('elfFile'), table('expectedDigest')
    return {files[t]: digests[t] for t in files}


def programs(base):
    imports, touched = graph(), changed(base, theorems=False)
    now = index((ROOT / INDEX).read_text(encoding='utf-8'))
    before = git('show', f'{base}:{INDEX}')
    then = index(before.stdout) if not before.returncode else {}
    script = (ROOT / 'scripts/build-and-test.sh').read_text(encoding='utf-8')
    found = False
    for module, elf in re.findall(r'^build (\S+) \S+ -o build/(\S+) --certify', script, re.M):
        if elf not in now or now[elf] != then.get(elf):
            continue
        todo, seen = [module], set()
        while todo:
            m = todo.pop()
            if m in seen or re.search(r'\.(Audit|Proofs|Verify)\b', m):
                continue
            seen.add(m)
            todo += imports.get(m, set()) if m.startswith('Percolator') else []
        why = sorted(seen & touched)
        if why:
            found = True
            print(f'certify {elf} again: {", ".join(why)} changed, its hash in {INDEX} did not')
    return found


if __name__ == '__main__':
    commands = {'importers': importers, 'implchecks': implchecks, 'programs': programs}
    if len(sys.argv) != 3 or sys.argv[1] not in commands:
        sys.exit(__doc__)
    sys.exit(commands[sys.argv[1]](sys.argv[2]))

#!/usr/bin/env python3
"""Combine the transitive project imports of FinalProof into a direct payload.
This is a module-level concatenation, NOT a declaration-level decomposition.
The checked platform definitions remain imports; the target theorem is never imported.
"""
from pathlib import Path
import argparse, hashlib, json, re
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('project', type=Path)
p.add_argument('output', type=Path)
a = p.parse_args()
root = a.project.resolve()
seen, stack, order, external = set(), set(), [], set()
records = {}
def visit(mod):
    if mod in seen: return
    if mod in stack: raise ValueError('Cycle: '+mod)
    stack.add(mod)
    path = root.joinpath(*mod.split('.')).with_suffix('.lean')
    src = path.read_text(encoding='utf8')
    # All project modules in this pinned release have a contiguous, simple import header.
    lines = src.splitlines(keepends=True)
    n = 0
    for line in lines:
        if not line.startswith('import '):
            break
        m = re.fullmatch(r'import ([A-Za-z0-9_.]+)\s*', line)
        if m is None: raise ValueError(f'Unexpected import {path}: {line!r}')
        dep = m[1]
        if dep.startswith('Reach285.'): visit(dep)
        elif dep == 'Std' or dep.startswith(('Mathlib.', 'Definitions.Def_TCS500_A_')): external.add(dep)
        else: raise ValueError(f'Unexpected external import: {dep}')
        n += 1
    if n == 0 or any(re.match(r'\s*(?:public\s+|private\s+)?import\s+', l) for l in lines[n:]):
        raise ValueError(f'Unexpected header shape: {path}')
    body = ''.join(lines[n:])
    records[mod] = dict(original_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                        import_header_lines=n, body=body)
    order.append(mod)
    seen.add(mod)
    stack.remove(mod)
visit('Reach285.FinalProof')
text = '/- Direct disproof payload for TCS-6556. Generated from the frozen v7 Lean checkpoint 10.\nThe official platform definitions are imported rather than redefined.\nEach source module is enclosed in its own section to isolate file-local option and scope settings. -/\n'
# The platform imports are exact as used in the original project; mathlib already supplies its own deps.
text += ''.join(f'import {dep}\n' for dep in sorted(external))
text += '\nset_option autoImplicit false\n'
for mod in order:
    text += '\n/- ===== '+mod+' ===== -/\nsection\n'+records[mod].pop('body').rstrip()+'\nend\n'
a.output.parent.mkdir(parents=True, exist_ok=True)
a.output.write_text(text, encoding='utf8')
meta = {'target_id':'497f44ce-e0b0-5318-b231-1e1e68325eeb','proof_type':'disprove',
        'target_type':'¬ AtlasA.Stream.TCS6556','module_order':order,
        'external_imports':sorted(external),'source_files':records,
        'solution_sha256':hashlib.sha256(a.output.read_bytes()).hexdigest()}
a.output.with_suffix('.manifest.json').write_text(json.dumps(meta, indent=2, ensure_ascii=False)+'\n')
print(f'{len(order)} modules; {len(external)} external imports; {a.output.stat().st_size} bytes')

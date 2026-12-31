"""Check exported target and declaration inventory. Proof checking is delegated to nanoda."""
import collections, json, sys
from pathlib import Path

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)
def name(s):
    return tuple(s.split('.'))
allow = {name(s) for s in ('propext', 'Classical.choice', 'Quot.sound')}
target = name('AtlasA.Stream.TCS6556')
head = name('Reach285.not_TCS6556_of_v7Root')
arg = name('Reach285.v7Root')
wanted = {target, head, arg, ('Not',)}
required = {head, arg, name('Reach285.RecGraph.hardAt_root'),
            name('Reach285.RecGraph.root_Hu_small'), ('solution',)}
names = {0: ()}
axioms, consts, applications, thms = set(), {}, {}, set()
counts = collections.Counter()
roots = []
target_defs = 0
with open(sys.argv[1], 'rb') as f:
    meta = json.loads(next(f))['meta']
    require(meta['lean']['version'] == '4.33.1', 'Unexpected Lean version')
    require(meta['lean']['githash'] == '819816b2e0a3bf405af45ae5c7af2491d8f5bee6', 'Unexpected Lean revision')
    require(meta['format']['version'] == '3.1.0', 'Unexpected export format')
    for line in f:
        row = json.loads(line)
        if 'in' in row:
            s = row.get('str', row.get('num'))
            require(row['in'] not in names, 'Duplicate name index')
            names[row['in']] = names[s['pre']] + (s.get('str', s.get('i')),)
        elif 'ie' in row:
            if 'const' in row:
                c = row['const']; n = names[c['name']]
                if n in wanted and c['us'] == []:
                    consts[row['ie']] = n
            elif 'app' in row:
                a = row['app']
                pair = (consts.get(a['fn']), consts.get(a['arg']))
                if pair in [(('Not',), target), (head, arg)]:
                    applications[row['ie']] = pair
        elif 'il' in row:
            continue
        elif 'inductive' in row:
            for k in ('types', 'ctors', 'recs'):
                counts[k] += len(row['inductive'][k])
        else:
            for k in ('thm', 'def', 'opaque', 'quot', 'axiom'):
                if k not in row:
                    continue
                v = row[k]; n = names[v['name']]; counts[k] += 1
                if k == 'axiom':
                    require(n in allow, 'Forbidden axiom '+repr(n)); axioms.add(n)
                if k == 'def' and n == target:
                    target_defs += 1
                if k == 'thm':
                    if n in required: thms.add(n)
                    if n == ('solution',): roots.append(v)
                break
            else:
                raise SystemExit('Unrecognized declaration')
require(len(roots) == 1 and target_defs == 1, 'Expected one solution and one official target definition')
require(thms == required, 'Missing key theorems')
require(axioms == allow and counts['axiom'] == 3, 'Wrong axiom set')
sol = roots[0]
require(sol['levelParams'] == [], 'Unexpected level parameters')
require(applications.get(sol['type']) == (('Not',), target), 'Wrong target')
require(applications.get(sol['value']) == (head, arg), 'Wrong proof application')
print(json.dumps(dict(meta=meta, counts=dict(counts), declarations=sum(counts.values()),
    axioms=sorted('.'.join(k) for k in axioms),
    theorem='solution', type='Not AtlasA.Stream.TCS6556',
    value='Reach285.not_TCS6556_of_v7Root Reach285.v7Root',
    selected_theorems=sorted('.'.join(k) for k in thms)), indent=2))

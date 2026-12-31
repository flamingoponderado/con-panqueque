#!/usr/bin/env python3
"""pin_subset.py PINS SLOTS: the pin stream PINS with the pins, proofs and type pins of the slots SLOTS only (a comma
list: 0 Nat.div 1 mod 2 gcd 3 land 4 lor 5 xor 6 shiftLeft 7 shiftRight 8 String 9 String.ofList 10 Char.ofNat).
The slots are positions, so every other slot keeps a record `pin`, of the type Sort 0 (which no operation's definition
is).  Names, levels and expressions that nothing needs are left out and the rest is numbered again.  A smaller stream
only costs verdicts that the runtime asks for again with the whole one (rt/ffi.c, repin).
With a + before SLOTS the proofs are left out as well: the program then marks G_PN_WANT where a set would have fit."""
import json, sys

lines = [l for l in open(sys.argv[1]).read().split('\n') if l]
light = sys.argv[2].startswith('+')
keep = {int(x) for x in sys.argv[2].lstrip('+').split(',')}
names, levels, exprs, order = {}, {}, {}, []
for l in lines:
    d = json.loads(l)
    if 'in' in d: names[d['in']] = d; order.append(('n', d['in']))
    elif 'il' in d: levels[d['il']] = d; order.append(('l', d['il']))
    elif 'ie' in d: exprs[d['ie']] = d; order.append(('e', d['ie']))
    else: order.append(('r', d))

def full(i):
    if i == 0: return ''
    d = names[i]; x = d.get('str') or d['num']
    p = full(x['pre']); return (p + '.' if p else '') + str(x.get('str', x.get('i')))

prop = [i for i, d in exprs.items() if d.get('sort') == 0]
assert prop, 'the stream has no Sort 0'
recs, slot = [], -1
for k, d in order:
    if k != 'r': continue
    if 'opaque' not in d: recs.append(d); continue
    o = d['opaque']; n = full(o['name'])
    if n == 'tc': slot = -1; recs.append(d); continue
    if n == 'pin':
        slot += 1
        if slot not in keep: o = dict(o, type=prop[0], value=prop[0]); d = {'opaque': o}
        recs.append(d); continue
    assert n in ('proof', 'tpin'), n
    if slot in keep and not (light and n == 'proof'): recs.append(d)

need = {'n': set(), 'l': set(), 'e': set()}
work = []
def use(k, i):
    if i not in need[k] and not (k in 'nl' and i == 0): need[k].add(i); work.append((k, i))
def fields(d, f):
    """d with f(kind, index) in the place of each index"""
    k = next(x for x in d if x not in ('in', 'il', 'ie')); v = d[k]; r = dict(d)
    if k in ('str', 'num'): r[k] = dict(v, pre=f('n', v['pre']))
    elif k == 'succ' or k == 'sort': r[k] = f('l', v)
    elif k in ('max', 'imax'): r[k] = [f('l', x) for x in v]
    elif k == 'param': r[k] = f('n', v)
    elif k == 'const': r[k] = dict(v, name=f('n', v['name']), us=[f('l', x) for x in v['us']])
    elif k == 'app': r[k] = dict(v, fn=f('e', v['fn']), arg=f('e', v['arg']))
    elif k in ('lam', 'forallE'): r[k] = dict(v, name=f('n', v['name']), type=f('e', v['type']), body=f('e', v['body']))
    elif k == 'letE': r[k] = dict(v, name=f('n', v['name']), type=f('e', v['type']), value=f('e', v['value']), body=f('e', v['body']))
    elif k == 'proj': r[k] = dict(v, typeName=f('n', v['typeName']), struct=f('e', v['struct']))
    elif k == 'opaque': r[k] = dict(v, name=f('n', v['name']), all=[f('n', x) for x in v['all']], levelParams=[f('n', x) for x in v['levelParams']], type=f('e', v['type']), value=f('e', v['value']))
    elif k in ('bvar', 'natVal', 'strVal', 'meta'): pass
    else: raise SystemExit('unknown record ' + k)
    return r
def mark(k, i): use(k, i); return i
for d in recs: fields(d, mark)
while work:
    k, i = work.pop(); fields({'n': names, 'l': levels, 'e': exprs}[k][i], mark)

# (one pass in the old order: every index is made before it is used)
new = {'n': {0: 0}, 'l': {0: 0}, 'e': {}}
out = []
ri = iter(recs); kept = {id(x) for x in recs}
KEY = {'n': 'in', 'l': 'il', 'e': 'ie'}
SRC = {'n': names, 'l': levels, 'e': exprs}
for k, i in order:
    if k == 'r' or i not in need[k]: continue
    new[k][i] = len(new[k]) if k in 'nl' else len(new['e'])
    out.append(dict(fields(SRC[k][i], lambda q, j: new[q][j]), **{KEY[k]: new[k][i]}))
meta = [d for d in recs if 'meta' in d]
out = meta + out + [fields(d, lambda q, j: new[q][j]) for d in recs if 'meta' not in d]
sys.stdout.write('\n'.join(json.dumps(d, sort_keys=True, separators=(',', ':'), ensure_ascii=False) for d in out) + '\n')

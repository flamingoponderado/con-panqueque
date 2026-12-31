#!/usr/bin/env python3
"""pin_splice.py PINS NEW OLD: the pin stream PINS with the first certificate of Nat.div and of Nat.mod (the step x / y, x % y
for y <= x) replaced by the compact ones of tools/pins/Short.lean, exported to NEW (toolchains where `Decidable` has one
constructor) and OLD (two constructors).  What nothing uses any more is dropped by tools/pin_subset.py."""
import json, sys
lines = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
names, back, nn = {(): 0}, {0: ()}, 0
exprs, keys, ne, nl = {}, {}, 0, {'0': 0}
J = lambda o: json.dumps(o, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
out, lev, nlv = [], {}, 0
recs = []
for d in lines:
    if 'in' in d:
        x = d.get('str') or d['num']; k = back[x['pre']] + (x.get('str', x.get('i')),); names[k] = d['in']; back[d['in']] = k; nn = max(nn, d['in'])
    elif 'il' in d: lev[J({a: b for a, b in d.items() if a != 'il'})] = d['il']; nlv = max(nlv, d['il'])
    elif 'ie' in d: exprs[d['ie']] = d; keys[J({a: b for a, b in d.items() if a != 'ie'})] = d['ie']; ne = max(ne, d['ie'])
    if 'opaque' in d: recs.append(d)
    else: out.append(d)
def name(k):
    global nn
    k = tuple(k)
    if k not in names:
        p = name(k[:-1]); nn += 1; names[k] = nn; back[nn] = k; out.append({'in': nn, 'str': {'pre': p, 'str': k[-1]}})
    return names[k]
def level(l):
    global nlv
    if l == 0: return 0
    r = {'succ': level(l[1])} if l[0] == 's' else {'max' if l[0] == 'm' else 'imax': [level(l[1]), level(l[2])]}
    k = J(r)
    if k not in lev: nlv += 1; lev[k] = nlv; out.append(dict(r, il=nlv))
    return lev[k]
anon = [d for d in exprs.values() if 'lam' in d][0]['lam']
def expr(r):
    global ne
    k = J(r)
    if k not in keys: ne += 1; keys[k] = ne; exprs[ne] = dict(r, ie=ne); out.append(exprs[ne])
    return keys[k]
def term(path):
    m = []
    for e in json.load(open(path)):
        t = e[0]
        if t == 'b': r = {'bvar': e[1]}
        elif t == 's': r = {'sort': level(e[1])}
        elif t == 'c': r = {'const': {'name': name(e[1]), 'us': [level(x) for x in e[2]]}}
        elif t == 'a': r = {'app': {'fn': m[e[1]], 'arg': m[e[2]]}}
        elif t in 'lp': r = {'lam' if t == 'l' else 'forallE': dict(anon, type=m[e[1]], body=m[e[2]])}
        elif t == 'e': r = {'letE': {'name': 0, 'nondep': False, 'type': m[e[1]], 'value': m[e[2]], 'body': m[e[3]]}}
        elif t == 'n': r = {'natVal': e[1]}
        else: raise SystemExit('unexpected ' + t)
        m.append(expr(r))
    return m[-1]
def consts(i):
    seen, w, c = set(), [i], set()
    while w:
        i = w.pop()
        if i in seen: continue
        seen.add(i); d = exprs[i]
        for k in ('app', 'lam', 'forallE', 'letE', 'proj'):
            if k in d: w += [d[k][x] for x in ('fn', 'arg', 'type', 'value', 'body', 'struct') if x in d[k]]
        if 'const' in d: c.add(back[d['const']['name']])
    return c
slot, first = -1, False
done = 0
for d in recs:
    o = d['opaque']; n = back[o['name']]
    if n == ('tc',): slot = -1
    elif n == ('pin',): slot += 1; first = True
    elif n == ('proof',) and first and slot < 2:
        first = False
        c = consts(o['type'])
        new = ('Bool', 'Reflects') in c
        i = term((sys.argv[2] if new else sys.argv[3]) + '/Short.' + ('divRecCert' if slot == 0 else 'modRecCert') + '.json')
        extra = consts(i) - c
        print('slot', slot, 'new' if new else 'old', 'constants the old proof had not:', sorted('.'.join(x) for x in extra), file=sys.stderr)
        o['type'] = o['value'] = i; done += 1
assert done == 10, done
sys.stdout.write('\n'.join(map(J, out + recs)) + '\n')

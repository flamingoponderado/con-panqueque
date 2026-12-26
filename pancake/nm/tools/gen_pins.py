#!/usr/bin/env python3
"""Generate pins/pins.ndjson, the auxiliary stream the checker reads at start-up (fe_aux, mode 1):

    pins/natop.src.ndjson   a verbatim copy of the released checker's ~/cp437/pins/pins.ndjson
                            (con-leche's pins/*.json re-encoded by ~/cp437/scripts/gen_pin_records.py)
    pins/basis.src.ndjson   con-leche's basis pins (tools/gen_basis.py)

concatenated into ONE lean4export stream whose expression indices start at XOFF and whose non-zero
name / level indices start at NOFF + 1 / LOFF + 1 (index 0 stays the anonymous name / level zero), in the
definitions and in every reference.  The ingest binds indices by position, so the auxiliary stream
lives in its own index range and its bindings stay valid during the main stream.  (XOFF must have
at most 9 digits: the ingest's number reader.)   python3 tools/gen_pins.py
"""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
P = os.path.join(HERE, '..', 'pins')
XOFF = 900000000          # FE_AUX_X in fe/3rec.pkt
NOFF = 240000000          # FE_AUX_N (names)
LOFF = 110000000          # FE_AUX_L (levels: the level reader caps indices at 2^27)
out = []
def J(o): return json.dumps(o, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
def add(path, xo, no, lo):
    nx = nn = nl = 0
    X = lambda i: i + xo
    N = lambda i: i + no if i else 0
    L = lambda i: i + lo if i else 0
    def cv(d):
        d['levelParams'] = [N(x) for x in d['levelParams']]; d['name'] = N(d['name']); d['type'] = X(d['type'])
        if 'all' in d: d['all'] = [N(x) for x in d['all']]
        if 'value' in d: d['value'] = X(d['value'])
    for line in open(path, encoding='utf-8'):
        d = json.loads(line)
        if 'meta' in d: continue
        if 'in' in d:
            nn = max(nn, d['in']); d['in'] = N(d['in'])
            k = 'str' if 'str' in d else 'num'; d[k]['pre'] = N(d[k]['pre'])
        elif 'il' in d:
            nl = max(nl, d['il']); d['il'] = L(d['il'])
            if 'param' in d: d['param'] = N(d['param'])
            elif 'succ' in d: d['succ'] = L(d['succ'])
            else:
                k = 'max' if 'max' in d else 'imax'; d[k] = [L(x) for x in d[k]]
        elif 'ie' in d:
            nx = max(nx, d['ie'] + 1); d['ie'] = X(d['ie'])
            if 'app' in d: d['app'] = {"arg": X(d['app']['arg']), "fn": X(d['app']['fn'])}
            elif 'sort' in d: d['sort'] = L(d['sort'])
            elif 'const' in d: d['const'] = {"name": N(d['const']['name']), "us": [L(x) for x in d['const']['us']]}
            elif 'lam' in d or 'forallE' in d:
                k = 'lam' if 'lam' in d else 'forallE'; b = d[k]
                b['body'] = X(b['body']); b['type'] = X(b['type']); b['name'] = N(b['name'])
            elif 'letE' in d:
                b = d['letE']; b['body'] = X(b['body']); b['type'] = X(b['type']); b['value'] = X(b['value']); b['name'] = N(b['name'])
            elif 'proj' in d:
                b = d['proj']; b['struct'] = X(b['struct']); b['typeName'] = N(b['typeName'])
            else: assert 'bvar' in d or 'natVal' in d or 'strVal' in d or 'byteArrayVal' in d, line
        elif 'inductive' in d:
            b = d['inductive']
            for c in b['ctors']: cv(c); c['induct'] = N(c['induct'])
            for r in b['recs']:
                cv(r)
                for x in r['rules']: x['ctor'] = N(x['ctor']); x['rhs'] = X(x['rhs'])
            for t in b['types']: cv(t); t['ctors'] = [N(x) for x in t['ctors']]
        else:
            (k, b), = d.items(); assert k in ('opaque', 'axiom'), line
            cv(b)
        out.append(J(d))
    return nx, nn, nl
out.append(J({"meta": {"exporter": {"name": "nm-pancake-pins", "version": "1"}, "format": {"version": "3.1.0"}}}))
nx, nn, nl = add(os.path.join(P, 'natop.src.ndjson'), XOFF, NOFF, LOFF)
add(os.path.join(P, 'basis.src.ndjson'), XOFF + nx, NOFF + nn, LOFF + nl)
open(os.path.join(P, 'pins.ndjson'), 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('pins/pins.ndjson', len(out), 'lines')

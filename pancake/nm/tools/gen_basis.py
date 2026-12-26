#!/usr/bin/env python3
"""Generate pins/basis.src.ndjson: con-leche's basis pins as one lean4export stream.

con-leche holds these pins as Lean terms (no data file):
    ConLeche/Kernel/Basis/Eq.lean, Nat.lean, Empty.lean, False.lean   the four pinned inductive blocks
    ConLeche/Kernel/Basis/Quot.lean                                    the quotient package (+ lifted forms)
    ConLeche/Kernel/StdAxioms.lean                                     Iff, Nonempty blocks' types, propext, choice
    ConLeche/Kernel/TrustAxioms.lean, TrustPins.lean                   True, Bool, Lean.reduceNat/Bool ...
The terms below are a transcription of those definitions in the same small DSL (`pi`, `lm`, `bv`,
`ap2` ... of Basis/Builder.lean), definition by definition and under the same names, so that the two
can be read side by side.  The checker (src/74_pin3_aux.pk, mode 2) reads the stream at start-up:

    inductive records, in order: Eq, Nat, Empty, False       -> the pinned blocks (basisNamesOk)
    axiom records, in the order of CV below                  -> ConstantVal pins (name, level
                                                                parameters, type), by position
    opaque records named `val`, in order                     -> reduceNatDeclPin, reduceBoolDeclPin

Cross-check: the four blocks are compared (up to the positional renaming of level parameters that
con-leche's `pinCopyOk` allows) with con-leche's vendored prelude stream
pins/leanprover-lean4-v4.37.0.prelude.ndjson, which con-leche itself checks against the same pins.

    python3 tools/gen_basis.py [CON_LECHE_DIR]      (default ~/cp-nm/deps/con-leche; writes pins/basis.src.ndjson; then run tools/gen_pins.py)
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
CL = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser('~/cp-nm/deps/con-leche')
OUT = os.path.join(HERE, '..', 'pins', 'basis.src.ndjson')

# ---------------------------------------------------------------- the DSL (Basis/Builder.lean)
Z = ('z',)
def param(n): return ('p', n)
def succ(l): return ('s', l)
def lmax(a, b): return ('m', a, b)
u, v, u1 = param('u'), param('v'), param('u_1')
def bv(i): return ('b', i)
def srt(l): return ('s', l)
prop = srt(Z)
type1 = srt(succ(Z))
def cnst(n, us=()): return ('c', n, tuple(us))
def pi(_x, ty, body): return ('fa', ty, body)
piI = pi
def piA(ty, body): return ('fa', ty, body)
def lm(_x, ty, body): return ('lam', ty, body)
lmI = lm
def app(f, a): return ('a', f, a)
def ap2(f, a, b): return app(app(f, a), b)
def ap3(f, a, b, c): return app(ap2(f, a, b), c)
def ap4(f, a, b, c, d): return app(ap3(f, a, b, c), d)
def ind(name, lps, ty): return dict(kind='ind', name=name, lps=lps, type=ty)
def ctor(name, lps, ty, nP, nF, T): return dict(kind='ctor', name=name, lps=lps, type=ty, nP=nP, nF=nF, T=T)
def rec(name, lps, ty, mI, rP, isK, rules): return dict(kind='rec', name=name, lps=lps, type=ty, mI=mI, rP=rP, isK=isK, rules=rules)
def rule(c, nf, rhs): return (c, nf, rhs)
def cv(name, lps, ty): return dict(name=name, lps=lps, type=ty)

# ---------------------------------------------------------------- Basis/Eq.lean
eqA = ind('Eq', ['u'], piI("α", srt(u), pi("a", bv(0), pi("b", bv(1), prop))))
eqReflA = ctor('Eq.refl', ['u'],
    piI("α", srt(u), pi("a", bv(0), ap3(cnst('Eq', [u]), bv(1), bv(0), bv(0)))), 2, 0, 'Eq')
eqRecMotive = pi("b", bv(1), pi("t", ap3(cnst('Eq', [u]), bv(2), bv(1), bv(0)), srt(u1)))
_eqReflMinor = ap2(bv(0), bv(1), ap2(cnst('Eq.refl', [u]), bv(2), bv(1)))
eqRecA = rec('Eq.rec', ['u_1', 'u'],
    piI("α", srt(u), piI("a", bv(0), piI("motive", eqRecMotive, pi("refl", _eqReflMinor,
        piI("b", bv(3), pi("t", ap3(cnst('Eq', [u]), bv(4), bv(3), bv(0)), ap2(bv(3), bv(1), bv(0)))))))),
    5, 4, True,
    [rule('Eq.refl', 0, lmI("α", srt(u), lm("a", bv(0), lm("motive", eqRecMotive, lm("refl", _eqReflMinor, bv(0))))))])
eqBasis = [eqA, eqReflA, eqRecA]
# ---------------------------------------------------------------- Basis/Nat.lean
natT = cnst('Nat')
natA = ind('Nat', [], type1)
natZeroA = ctor('Nat.zero', [], natT, 0, 0, 'Nat')
natSuccA = ctor('Nat.succ', [], pi("n", natT, natT), 0, 1, 'Nat')
natRecMotive = pi("t", natT, srt(u))
natRecSucc = pi("n", natT, pi("n_ih", app(bv(2), bv(0)), app(bv(3), app(cnst('Nat.succ'), bv(1)))))
_natZeroMinor = app(bv(0), cnst('Nat.zero'))
natRecA = rec('Nat.rec', ['u'],
    piI("motive", natRecMotive, pi("zero", _natZeroMinor, pi("succ", natRecSucc, pi("t", natT, app(bv(3), bv(0)))))),
    3, 3, False,
    [rule('Nat.zero', 0, lm("motive", natRecMotive, lm("zero", _natZeroMinor, lm("succ", natRecSucc, bv(1))))),
     rule('Nat.succ', 1, lm("motive", natRecMotive, lm("zero", _natZeroMinor, lm("succ", natRecSucc, lm("n", natT,
        ap2(bv(1), bv(0), ap4(cnst('Nat.rec', [u]), bv(3), bv(2), bv(1), bv(0))))))))])
natBasis = [natA, natZeroA, natSuccA, natRecA]
# ---------------------------------------------------------------- Basis/Empty.lean, Basis/False.lean
emptyA = ind('Empty', [], type1)
emptyRecA = rec('Empty.rec', ['u'],
    pi("motive", pi("t", cnst('Empty'), srt(u)), pi("t", cnst('Empty'), app(bv(1), bv(0)))), 1, 1, False, [])
emptyBasis = [emptyA, emptyRecA]
falseA = ind('False', [], prop)
falseRecA = rec('False.rec', ['u'],
    pi("motive", pi("t", cnst('False'), srt(u)), pi("t", cnst('False'), app(bv(1), bv(0)))), 1, 1, False, [])
falseBasis = [falseA, falseRecA]
# ---------------------------------------------------------------- Basis/Quot.lean
quotRel = piA(bv(0), piA(bv(1), prop))
def quotSortOf(lifted): return lmax(succ(Z), u) if lifted else u
def quotAOf(lifted):
    return cv('Quot', ['u'], piI("α", srt(u), pi("r", quotRel, srt(quotSortOf(lifted)))))
quotMkA = cv('Quot.mk', ['u'],
    piI("α", srt(u), pi("r", quotRel, pi("a", bv(1), ap2(cnst('Quot', [u]), bv(2), bv(1))))))
quotLiftF = pi("a", bv(2), bv(1))
quotLiftH = pi("a", bv(3), pi("b", bv(4), pi("a", ap2(bv(4), bv(1), bv(0)),
    ap3(cnst('Eq', [v]), bv(4), app(bv(3), bv(2)), app(bv(3), bv(1))))))
quotLiftA = cv('Quot.lift', ['u', 'v'],
    piI("α", srt(u), piI("r", quotRel, piI("β", srt(v), pi("f", quotLiftF, pi("a", quotLiftH,
        pi("a", ap2(cnst('Quot', [u]), bv(4), bv(3)), bv(3))))))))
quotIndMotive = pi("a", ap2(cnst('Quot', [u]), bv(1), bv(0)), prop)
quotIndMk = pi("a", bv(2), app(bv(1), ap3(cnst('Quot.mk', [u]), bv(3), bv(2), bv(0))))
quotIndA = cv('Quot.ind', ['u'],
    piI("α", srt(u), piI("r", quotRel, piI("β", quotIndMotive, pi("mk", quotIndMk,
        pi("q", ap2(cnst('Quot', [u]), bv(3), bv(2)), app(bv(2), bv(0))))))))
def quotSoundAOf(lifted):
    return cv('Quot.sound', ['u'],
        piI("α", srt(u), piI("r", quotRel, piI("a", bv(1), piI("b", bv(2), piA(ap2(bv(2), bv(1), bv(0)),
            ap3(cnst('Eq', [quotSortOf(lifted)]),
                ap2(cnst('Quot', [u]), bv(4), bv(3)),
                ap3(cnst('Quot.mk', [u]), bv(4), bv(3), bv(2)),
                ap3(cnst('Quot.mk', [u]), bv(4), bv(3), bv(1)))))))))
# ---------------------------------------------------------------- StdAxioms.lean
iffA = cv('Iff', [], pi("a", prop, pi("b", prop, prop)))
iffIntroA = cv('Iff.intro', [],
    pi("a", prop, pi("b", prop, pi("mp", piA(bv(1), bv(1)), pi("mpr", piA(bv(1), bv(3)),
        ap2(cnst('Iff'), bv(3), bv(2)))))))
iffRecIntro = pi("mp", pi("right", bv(2), bv(2)), pi("mpr", piA(bv(2), bv(4)),
    app(bv(2), ap4(cnst('Iff.intro'), bv(4), bv(3), bv(1), bv(0)))))
iffRecA = cv('Iff.rec', ['u'],
    pi("a", prop, pi("b", prop, pi("motive", pi("t", ap2(cnst('Iff'), bv(1), bv(0)), srt(u)),
        pi("intro", iffRecIntro, pi("t", ap2(cnst('Iff'), bv(3), bv(2)), app(bv(2), bv(0))))))))
propextA = cv('propext', [],
    pi("a", prop, pi("b", prop, piA(ap2(cnst('Iff'), bv(1), bv(0)),
        ap3(cnst('Eq', [succ(Z)]), prop, bv(2), bv(1))))))
nonemptyA = cv('Nonempty', ['u'], pi("α", srt(u), prop))
nonemptyIntroA = cv('Nonempty.intro', ['u'],
    pi("α", srt(u), pi("val", bv(0), app(cnst('Nonempty', [u]), bv(1)))))
nonemptyRecA = cv('Nonempty.rec', ['u'],
    pi("α", srt(u), pi("motive", pi("t", app(cnst('Nonempty', [u]), bv(0)), prop),
        pi("intro", pi("val", bv(1), app(bv(1), ap2(cnst('Nonempty.intro', [u]), bv(2), bv(0)))),
            pi("t", app(cnst('Nonempty', [u]), bv(2)), app(bv(2), bv(0)))))))
choiceA = cv('Classical.choice', ['u'], pi("α", srt(u), piA(app(cnst('Nonempty', [u]), bv(0)), bv(1))))
# ---------------------------------------------------------------- TrustAxioms.lean, TrustPins.lean
trueCvA = cv('True', [], srt(Z))
trueIntroCvA = cv('True.intro', [], cnst('True'))
trustCompilerA = cv('Lean.trustCompiler', [], cnst('True'))
boolCvA = cv('Bool', [], srt(succ(Z)))
def reduceElemTy(c): return cnst('Nat') if c == 'Lean.reduceNat' else cnst('Bool')
def reduceOpRaw(c): return cv(c, [], pi("n", reduceElemTy(c), reduceElemTy(c)))
def ofReduceRaw(n):
    c = 'Lean.reduceNat' if n == 'Lean.ofReduceNat' else 'Lean.reduceBool'
    t = reduceElemTy(c)
    def eqApp(x, y): return ap3(cnst('Eq', [succ(Z)]), t, x, y)
    return cv(n, [], pi("a", t, pi("b", t, pi("h", eqApp(app(cnst(c), bv(1)), bv(0)), eqApp(bv(2), bv(1))))))
reduceBoolDeclPin = lm("b", cnst('Bool'), bv(0))
reduceNatDeclPin = lm("n", cnst('Nat'), bv(0))

BLOCKS = [eqBasis, natBasis, emptyBasis, falseBasis]
# the positions are the PCV_* constants of src/74_pin0.pk
CV = [quotAOf(False), quotMkA, quotLiftA, quotIndA, quotSoundAOf(False), quotAOf(True), quotSoundAOf(True),
      iffA, iffIntroA, iffRecA, propextA, nonemptyA, nonemptyIntroA, nonemptyRecA, choiceA,
      trueCvA, trueIntroCvA, trustCompilerA, boolCvA,
      reduceOpRaw('Lean.reduceNat'), reduceOpRaw('Lean.reduceBool'),
      ofReduceRaw('Lean.ofReduceNat'), ofReduceRaw('Lean.ofReduceBool'),
      cv('Nat', [], type1)]
VALS = [reduceNatDeclPin, reduceBoolDeclPin]

# ---------------------------------------------------------------- emitter
lines, names, levels, exprs = [], {(): 0}, {Z: 0}, {}
def J(o): return json.dumps(o, separators=(',', ':'), ensure_ascii=False)
def name(s):
    n = 0
    for comp in ([] if s == '' else s.split('.')):
        k = (n, comp)
        if k not in names:
            names[k] = len(names)
            lines.append(J({"in": names[k], "str": {"pre": n, "str": comp}}))
        n = names[k]
    return n
def level(l):
    if l in levels: return levels[l]
    if l[0] == 'p': o = {"param": name(l[1])}
    elif l[0] == 's': o = {"succ": level(l[1])}
    else: o = {"max": [level(l[1]), level(l[2])]}
    levels[l] = len(levels)
    d = {"il": levels[l]}; d.update(o)
    lines.append(J(d))
    return levels[l]
def expr(e):
    if e in exprs: return exprs[e]
    t = e[0]
    if t == 'b': o = {"bvar": e[1]}
    elif t == 's': o = {"sort": level(e[1])}
    elif t == 'c':
        n = name(e[1]); o = {"const": {"name": n, "us": [level(x) for x in e[2]]}}
    elif t == 'a':
        f = expr(e[1]); a = expr(e[2]); o = {"app": {"arg": a, "fn": f}}
    elif t == 'lam':
        ty = expr(e[1]); b = expr(e[2]); o = {"lam": {"binderInfo": "default", "body": b, "name": 0, "type": ty}}
    else:
        ty = expr(e[1]); b = expr(e[2]); o = {"forallE": {"binderInfo": "default", "body": b, "name": 0, "type": ty}}
    exprs[e] = len(exprs)
    if t in ('lam', 's'):
        d = {"ie": exprs[e]}; d.update(o)
    else:
        d = dict(o); d["ie"] = exprs[e]
    lines.append(J(d))
    return exprs[e]

def emit_block(block):
    types = [c for c in block if c['kind'] == 'ind']
    ctors = [c for c in block if c['kind'] == 'ctor']
    recs = [c for c in block if c['kind'] == 'rec']
    assert len(types) == 1
    T = types[0]; tn = name(T['name'])
    # the Pi telescope of the type: nP is the constructors' numParams (0 without constructors)
    nP = ctors[0]['nP'] if ctors else 0
    npis = 0; x = T['type']
    while x[0] == 'fa': npis += 1; x = x[2]
    jc = []
    for k, c in enumerate(ctors):
        assert c['T'] == T['name'] and c['nP'] == nP
        jc.append({"cidx": k, "induct": tn, "isUnsafe": False, "levelParams": [name(p) for p in c['lps']],
                   "name": name(c['name']), "numFields": c['nF'], "numParams": c['nP'], "type": expr(c['type'])})
    jr = []
    for r in recs:
        nidx = r['mI'] - r['rP']
        nminors = len(ctors); nmot = 1
        assert r['rP'] == nP + nmot + nminors and nP + nidx == npis
        jr.append({"all": [tn], "isUnsafe": False, "k": r['isK'], "levelParams": [name(p) for p in r['lps']],
                   "name": name(r['name']), "numIndices": nidx, "numMinors": nminors, "numMotives": nmot,
                   "numParams": nP,
                   "rules": [{"ctor": name(c), "nfields": nf, "rhs": expr(rhs)} for (c, nf, rhs) in r['rules']],
                   "type": expr(r['type'])})
    jt = [{"all": [tn], "ctors": [name(c['name']) for c in ctors], "isRec": T['name'] == 'Nat', "isReflexive": False,
           "isUnsafe": False, "levelParams": [name(p) for p in T['lps']], "name": tn, "numIndices": npis - nP,
           "numNested": 0, "numParams": nP, "type": expr(T['type'])}]
    lines.append(J({"inductive": {"ctors": jc, "recs": jr, "types": jt}}))

# ---------------------------------------------------------------- cross-check against the vendored prelude
def load_stream(path):
    nm, lv, ex, blocks = {0: ''}, {0: Z}, {}, []
    for line in open(path, encoding='utf-8'):
        d = json.loads(line)
        if 'in' in d:
            if 'str' in d:
                pre = nm[d['str']['pre']]; nm[d['in']] = (pre + '.' if pre else '') + d['str']['str']
            else:
                pre = nm[d['num']['pre']]; nm[d['in']] = (pre + '.' if pre else '') + str(d['num']['i'])
        elif 'il' in d:
            if 'param' in d: lv[d['il']] = param(nm[d['param']])
            elif 'succ' in d: lv[d['il']] = succ(lv[d['succ']])
            elif 'max' in d: lv[d['il']] = lmax(lv[d['max'][0]], lv[d['max'][1]])
            else: lv[d['il']] = ('i', lv[d['imax'][0]], lv[d['imax'][1]])
        elif 'ie' in d:
            i = d['ie']
            if 'bvar' in d: ex[i] = bv(d['bvar'])
            elif 'sort' in d: ex[i] = srt(lv[d['sort']])
            elif 'const' in d: ex[i] = cnst(nm[d['const']['name']], [lv[x] for x in d['const']['us']])
            elif 'app' in d: ex[i] = app(ex[d['app']['fn']], ex[d['app']['arg']])
            elif 'lam' in d: ex[i] = ('lam', ex[d['lam']['type']], ex[d['lam']['body']])
            elif 'forallE' in d: ex[i] = ('fa', ex[d['forallE']['type']], ex[d['forallE']['body']])
            else: raise SystemExit('prelude: unexpected expression ' + line)
        elif 'inductive' in d:
            b = d['inductive']; out = []
            for t in b['types']:
                out.append(ind(nm[t['name']], [nm[p] for p in t['levelParams']], ex[t['type']]))
            for t in b['types']:
                for cn in t['ctors']:
                    c = [c for c in b['ctors'] if c['name'] == cn][0]
                    out.append(ctor(nm[c['name']], [nm[p] for p in c['levelParams']], ex[c['type']],
                                    c['numParams'], c['numFields'], nm[t['name']]))
            for r in b['recs']:
                rp = r['numParams'] + r['numMotives'] + r['numMinors']
                out.append(rec(nm[r['name']], [nm[p] for p in r['levelParams']], ex[r['type']], rp + r['numIndices'],
                               rp, r['k'], [rule(nm[x['ctor']], x['nfields'], ex[x['rhs']]) for x in r['rules']]))
            blocks.append(out)
    return blocks

def rename(e, m):
    t = e[0]
    if t == 'p': return param(m.get(e[1], e[1]))
    if t == 'z' or t == 'b': return e
    if t == 'c': return ('c', e[1], tuple(rename(x, m) for x in e[2]))
    return (t,) + tuple(rename(x, m) for x in e[1:])

def cross_check():
    path = os.path.join(CL, 'pins', 'leanprover-lean4-v4.37.0.prelude.ndjson')
    pre = {b[0]['name']: b for b in load_stream(path)}
    for pins in BLOCKS:
        blk = pre[pins[0]['name']]
        assert len(blk) == len(pins), pins[0]['name']
        for c, p in zip(blk, pins):
            # pinCopyOk: c = p.atLps c.lps
            assert c['kind'] == p['kind'] and c['name'] == p['name'] and len(c['lps']) == len(p['lps']), c['name']
            m = dict(zip(p['lps'], c['lps']))
            assert c['type'] == rename(p['type'], m), ('type', c['name'])
            if c['kind'] == 'ctor': assert (c['nP'], c['nF'], c['T']) == (p['nP'], p['nF'], p['T']), c['name']
            if c['kind'] == 'rec':
                assert (c['mI'], c['rP'], c['isK']) == (p['mI'], p['rP'], p['isK']), c['name']
                assert len(c['rules']) == len(p['rules'])
                for a, b in zip(c['rules'], p['rules']):
                    assert a[0] == b[0] and a[1] == b[1] and a[2] == rename(b[2], m), ('rule', c['name'])
    print('cross-check with', path, ': the four blocks agree')

def main():
    cross_check()
    lines.append(J({"meta": {"exporter": {"name": "nm-pancake-basis", "version": "1"}, "format": {"version": "3.1.0"}}}))
    for b in BLOCKS: emit_block(b)
    for c in CV:
        t = expr(c['type'])
        lines.append(J({"axiom": {"isUnsafe": False, "levelParams": [name(p) for p in c['lps']], "name": name(c['name']), "type": t}}))
    vn = name('val')
    for x in VALS:
        t = expr(x)
        lines.append(J({"opaque": {"all": [vn], "isUnsafe": False, "levelParams": [], "name": vn, "type": t, "value": t}}))
    open(OUT, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    print(OUT, len(lines), 'lines')

main()

#!/usr/bin/env python3
"""Generate pins/pins.ndjson: con-leche's pin dumps as one export stream.  (Supersedes gen_pins_text.py,
which knows only the eight Nat operations and hardcodes the dump list.)

The program reads this text at startup through its own (proved) front end, like the built-in
prelude, and `decodePins` (ConPanqueque/Prelude/Pins.lean) turns the parsed records into
con-leche's `NatOpPinSet`s.  Nothing proves the data equals con-leche's `natOpPinSets`: as in
con-ron's capstone, the theorem holds at whatever pin list the text decodes to.
scripts/CheckPinDumps.lean checks the equality by running con-leche's parser and `decodePins`.

Layout: the names, levels and expressions of every pin (shared across all blobs), then per pin set,
newest toolchain first (the order of con-leche's `#load_natop_pins`, read from
ConLeche/Kernel/NatOpPins.lean), opaque records (type = value = the payload) whose single-component
names mark their role:
    tc     type = the toolchain as a string literal
    pin    type = the slot's pinned value                    (one per slot, starts the slot)
    proof  type = one certificate proof                      (the slot's, in order)
    tpin   type = ty, level parameters [n]: a type pin (n, ty) (the slot's, in order)
The eleven slots come in `NatOpPinSet`'s field order: Nat.div, Nat.mod, Nat.gcd, Nat.land, Nat.lor,
Nat.xor, Nat.shiftLeft, Nat.shiftRight, String, String.ofList, Char.ofNat.  `NatOpPinSet` has no pin
field for the last one (con-leche's `pinlessOps`; the dumps hold `Sort 0`): in every file its `pin`
record carries the same expression as the String.ofList slot's `pin` record of the same set (the same
placeholder where that one is cut).  The program checks that the two agree, since its heap layout has
one cell per slot; the decoder drops the value.  Run from the repository root:
    python3 scripts/gen_pin_records.py

It also writes pins/pins.ndjson.1 .. .5: the same pin sets cut down to the operations an input defines (LEVELS).
"""
import json
import re

_SRC = open('deps/con-leche/ConLeche/Kernel/NatOpPins.lean', encoding='utf-8').read()
DUMPS = ['deps/con-leche/pins/' + f for f in
         re.findall(r'include_str "\.\./\.\./pins/([^"/]*)"', _SRC[_SRC.index('\n#load_natop_pins\n'):])]
assert DUMPS
OPS = ['Nat.div', 'Nat.mod', 'Nat.gcd', 'Nat.land', 'Nat.lor', 'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight',
       'String', 'String.ofList', 'Char.ofNat']
OUT = 'pins/pins.ndjson'

lines, names, levels, exprs = [], {}, {}, {}


def reset():
    lines.clear(); names.clear(); levels.clear(); exprs.clear()
    names[()] = 0          # key -> index; 0 is the anonymous name
    levels[('z',)] = 0     # 0 is Level.zero, implicit in the format (sort 0 below needs it)
    lines.append(json.dumps({"meta": {"exporter": {"name": "con-panqueque-pins", "version": "1.0.0"},
                                      "format": {"version": "3.1.0"}}}, separators=(',', ':')))


def name_str(pre, s):
    k = ('s', pre, s)
    if k not in names:
        names[k] = len(names)
        lines.append(json.dumps({"in": names[k], "str": {"pre": pre, "str": s}}, separators=(',', ':'),
                                ensure_ascii=False))
    return names[k]


def name_num(pre, i):
    k = ('n', pre, i)
    if k not in names:
        names[k] = len(names)
        lines.append(json.dumps({"in": names[k], "num": {"i": i, "pre": pre}}, separators=(',', ':')))
    return names[k]


def lvl(k, obj):
    if k not in levels:
        levels[k] = len(levels)
        d = {"il": levels[k]}
        d.update(obj)
        lines.append(json.dumps(d, separators=(',', ':')))
    return levels[k]


IE_FIRST = ('lam', 'proj', 'sort', 'natVal', 'strVal')


def ex(k, obj):
    """An expression line, keys in the order lean4export writes them (alphabetical: `ie` before `lam`, `proj`,
    `sort` and the literals), which the program's fast line paths match."""
    if k not in exprs:
        exprs[k] = len(exprs)
        if next(iter(obj)) in IE_FIRST:
            d = {"ie": exprs[k]}
            d.update(obj)
        else:
            d = dict(obj)
            d["ie"] = exprs[k]
        lines.append(json.dumps(d, separators=(',', ':'), ensure_ascii=False))
    return exprs[k]


def name_of_string(s):
    """A dotted name string (type pins' constants) as a name index."""
    n = 0
    for c in s.split('.'):
        n = name_str(n, c)
    return n


def blob(b):
    """Emit a blob's entries; return the root's index (expression index)."""
    loc = []  # entry i -> (sort, global index)

    def ref(r, sort):
        if r == 'anon':
            assert sort == 'n'
            return 0
        if r == 'lzero':
            assert sort == 'l'
            return 0
        s, g = loc[r]
        assert s == sort, (s, sort)
        return g
    for e in b['entries']:
        t = e[0]
        if t == 'ns':
            loc.append(('n', name_str(ref(e[1], 'n'), e[2])))
        elif t == 'nn':
            loc.append(('n', name_num(ref(e[1], 'n'), e[2])))
        elif t == 'ls':
            u = ref(e[1], 'l'); loc.append(('l', lvl(('s', u), {"succ": u})))
        elif t == 'lM':
            u, v = ref(e[1], 'l'), ref(e[2], 'l'); loc.append(('l', lvl(('m', u, v), {"max": [u, v]})))
        elif t == 'lI':
            u, v = ref(e[1], 'l'), ref(e[2], 'l'); loc.append(('l', lvl(('i', u, v), {"imax": [u, v]})))
        elif t == 'lp':
            n = ref(e[1], 'n'); loc.append(('l', lvl(('p', n), {"param": n})))
        elif t == 'b':
            loc.append(('e', ex(('b', e[1]), {"bvar": e[1]})))
        elif t == 's':
            u = ref(e[1], 'l'); loc.append(('e', ex(('s', u), {"sort": u})))
        elif t == 'c':
            n = ref(e[1], 'n'); us = [ref(u, 'l') for u in e[2]]
            loc.append(('e', ex(('c', n, tuple(us)), {"const": {"name": n, "us": us}})))
        elif t == 'a':
            f, a = ref(e[1], 'e'), ref(e[2], 'e')
            loc.append(('e', ex(('a', f, a), {"app": {"arg": a, "fn": f}})))
        elif t == 'lam':
            ty, bd = ref(e[1], 'e'), ref(e[2], 'e')
            loc.append(('e', ex(('lam', ty, bd), {"lam": {"binderInfo": "default", "body": bd, "name": 0, "type": ty}})))
        elif t == 'fa':
            ty, bd = ref(e[1], 'e'), ref(e[2], 'e')
            loc.append(('e', ex(('fa', ty, bd),
                                {"forallE": {"binderInfo": "default", "body": bd, "name": 0, "type": ty}})))
        elif t == 'ln':
            loc.append(('e', ex(('ln', e[1]), {"natVal": str(e[1])})))
        elif t == 'lstr':
            loc.append(('e', ex(('lst', e[1]), {"strVal": e[1]})))
        elif t == 'p':
            n, i, s = ref(e[1], 'n'), e[2], ref(e[3], 'e')
            loc.append(('e', ex(('p', n, i, s), {"proj": {"idx": i, "struct": s, "typeName": n}})))
        else:
            raise SystemExit('unknown entry tag %r' % (t,))
    s, g = loc[b['root']]
    assert s == 'e'
    return g


# The nested partial files, smallest first: file k covers LEVELS[0..k].  An operation a file leaves out keeps
# its place in the pin set, with a closed string literal as its pin and no proofs: the checker consults an
# operation's pins only when it checks that operation's definition, and the runtime (input_pin_level,
# pancake/ffi_checker.c) picks a file covering every operation the input names.
# String's certificates mention Nat.land and Nat.lor, so an input with String needs the whole file anyway; the
# runtime must also take the whole file for an input that names `String`, `String.ofList` or `Char.ofNat`.
LEVELS = [['Nat.shiftLeft', 'Nat.shiftRight'], ['Nat.div'], ['Nat.mod'], ['Nat.gcd'], ['Nat.land']]


def generate(keep, out):
    reset()
    records = []  # (role, type expression index, level parameter)
    for path in DUMPS:
        d = json.load(open(path))
        assert d['format'] == 'con-leche-natop-pins/4', d['format']
        ops = {o['op']: o for o in d['ops']}
        assert sorted(ops) == sorted(OPS), list(ops)
        assert ops['Char.ofNat']['pin'] == {'root': 0, 'entries': [['s', 'lzero']]}
        tc = ex(('lst', d['toolchain']), {"strVal": d['toolchain']})
        records.append(('tc', tc, None))
        pins = {}
        for op in OPS:
            if op == 'Char.ofNat':
                pins[op] = pins['String.ofList']
            else:
                pins[op] = blob(ops[op]['pin']) if op in keep else tc
            records.append(('pin', pins[op], None))
            if op not in keep:
                continue
            o = ops[op]
            for p in o['proofs']:
                records.append(('proof', blob(p), None))
            for tp in o['typePins']:
                ty = blob(tp['type'])
                records.append(('tpin', ty, name_of_string(tp['name'])))

    role = {r: name_str(0, r) for r in ['tc', 'pin', 'proof', 'tpin']}
    for r, t, lp in records:
        lines.append(json.dumps({"opaque": {"all": [role[r]], "isUnsafe": False,
                                            "levelParams": [] if lp is None else [lp], "name": role[r], "type": t,
                                            "value": t}}, separators=(',', ':')))

    open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    print(out, len(lines), 'lines,', len(records), 'records,', sum(len(l.encode()) + 1 for l in lines), 'bytes')


generate(OPS, OUT)
for k in range(len(LEVELS)):
    generate(sum(LEVELS[:k + 1], []), OUT + '.%d' % (k + 1))

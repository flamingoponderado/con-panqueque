#!/usr/bin/env python3
"""Front-end source generator: fe/NAME.pkt -> src/50_fe_NAME.pk  (run: python3 fe/gen.py [OPT=val ..]).

Pancake has no string literals and no statement macros, so the line recognisers are written with
these forms, expanded here (everything else is copied through and then read by tools/pp.py):

  @W("text")                 the u64 whose little-endian bytes are text (at most 8 bytes, zero padded)
  @LIT(q, "text", FAIL)      a statement line: the bytes at q are text, else FAIL (statements);
                             then q = q + len.  Compared 8 bytes at a time, the rest under a mask
                             (at most 3 bytes: one by one).
  @CHK(addr, "text", FAIL)   the same without advancing
  @NUM(v, q, FAIL)           a statement line: declares v, reads a decimal number of 1..9 digits
                             without a leading zero at q into v and advances q, else FAIL
  @NUMW(v, q, w, FAIL)       the same, w = the eight bytes at q (an expression)
  @SKIPNUM(q, FAIL)          the same, value not computed
  @XNEXT(i)                  a statement line: the export expression index i is taken (FE_NIE, FE_SKEW)
  @N("text")                 len, w0, w1 of a text of at most 16 bytes (three arguments)
Text escapes: \\" \\\\ \\n.   Options: NUM=loop|swar|tree (default tree); LOOP=call (default: the tail-call chain).
"""
import re, sys, os, glob
OPT = dict(a.split('=', 1) for a in sys.argv[1:] if '=' in a)
NUMMODE = OPT.get('NUM', 'tree')
here = os.path.dirname(os.path.abspath(__file__))

def unesc(s):
    return s.encode('utf-8').decode('unicode_escape').encode('latin-1')
def w64(b):
    assert len(b) <= 8, b
    return int.from_bytes(b + bytes(8 - len(b)), 'little')
A8 = '0xFFFFFFFFFFFFFFF8'
def lit(q, text, fail, adv, ind, numv=None):
    # the text is at any byte address: it is read through 8-aligned words (LDU in fe/0defs.pkt); the
    # words of a longer text share their loads, and a number that follows (@NUM on the next line, the
    # variable numv) gets its first eight bytes through the same window
    b = unesc(text); L = len(b); out = []
    if numv is None and L <= 3:
        for k in range(L): out.append(f'{ind}if (ld8 {q if k == 0 else f"({q} + {k})"}) != {b[k]} {{ {fail} }}')
    elif numv is None and L <= 8:
        m = '' if L == 8 else f' & {(1 << (8 * L)) - 1}'
        out.append(f'{ind}if ((LDU({q})){m}) != {w64(b)} {{ {fail} }}')
    else:
        uid[0] += 1; u = uid[0]
        if numv: out.append(f'{ind}var {numv} = 0;')
        out.append(f'{ind}{{ var a_{u} = {q}; var s_{u} = (a_{u} & 7) << 3; var t_{u} = 63 ^ s_{u}; a_{u} = a_{u} & {A8};')
        out.append(f'{ind}  var x_{u} = ld64 a_{u}; var y_{u} = ld64 (a_{u} + 8);')
        x, y = f'x_{u}', f'y_{u}'
        win = lambda: f'({x} >>> s_{u}) | (({y} << 1) << t_{u})'
        for o in range(0, L, 8):
            k = min(8, L - o)
            if o: out.append(f'{ind}  {y} = ld64 (a_{u} + {o + 8});')
            if k == 8: out.append(f'{ind}  if ({win()}) != {w64(b[o:o + 8])} {{ {fail} }}')
            elif numv is None: out.append(f'{ind}  if (({win()}) & {(1 << (8 * k)) - 1}) != {w64(b[o:o + 8])} {{ {fail} }}')
            else:
                out.append(f'{ind}  var z_{u} = {win()};')
                out.append(f'{ind}  if (z_{u} & {(1 << (8 * k)) - 1}) != {w64(b[o:o + 8])} {{ {fail} }}')
            x, y = y, x
        if numv:
            k = L % 8
            out.append(f'{ind}  {y} = ld64 (a_{u} + {(L + 7) // 8 * 8 + 8});')
            if k: out.append(f'{ind}  {numv} = (z_{u} >>> {8 * k}) | (({win()}) << {64 - 8 * k});')
            else: out.append(f'{ind}  {numv} = {win()};')
        out.append(f'{ind}}};')
    if adv: out.append(f'{ind}{q} = {q} + {L};')
    return out
uid = [0]
def num(v, q, fail, ind, skip=False, word=None):
    uid[0] += 1; u = uid[0]; o = []
    if skip:
        o.append(f'{ind}{{ var c_{u} = (ld8 {q}) - 49;')
        o.append(f'{ind}  if c_{u} >+ 8 {{ if c_{u} + 1 {{ {fail} }} {q} = {q} + 1; }}')
        o.append(f'{ind}  else {{ var e_{u} = {q} + 10; {q} = {q} + 1; while ((ld8 {q}) - 48) <+ 10 {{ {q} = {q} + 1; }} if {q} >=+ e_{u} {{ {fail} }} }} }};')
        return o
    if NUMMODE == 'loop':
        o.append(f'{ind}var {v} = (ld8 {q}) - 49;')
        o.append(f'{ind}if {v} >+ 8 {{ if {v} + 1 {{ {fail} }} {v} = 0; {q} = {q} + 1; }}')
        o.append(f'{ind}else {{ var e_{u} = {q} + 10; {v} = {v} + 1; {q} = {q} + 1;')
        o.append(f'{ind}  while 1 {{ var d_{u} = (ld8 {q}) - 48; if d_{u} >+ 9 {{ break; }} {v} = ({v} << 3) + ({v} << 1) + d_{u}; {q} = {q} + 1; }}')
        o.append(f'{ind}  if {q} >=+ e_{u} {{ {fail} }} }}')
        return o
    if NUMMODE == 'tree':
        # the first 8 bytes at once; the digit count by a branch tree on the non-digit flags
        A = '0x00FF00FF00FF00FF'; B = '0x0000FFFF0000FFFF'
        def leaf(k):
            if k <= 4: return f'{v} = {v} << {64 - 8 * k}; {q} = {q} + {k}; {v} = ({v} * 2561) >>> 8; {v} = (({v} & {A}) * 6553601) >>> 48;'
            return f'{v} = {v} << {64 - 8 * k}; {q} = {q} + {k}; {v} = ({v} * 2561) >>> 8; {v} = (({v} & {A}) * 6553601) >>> 16; {v} = (({v} & {B}) * 42949672960001) >>> 32;'
        if word == v: o.append(f'{ind}{v} = {v} ^ 0x3030303030303030;')
        else: o.append(f'{ind}var {v} = ({word or f"LDU({q})"}) ^ 0x3030303030303030;')
        o.append(f'{ind}{{ var m_{u} = (({v} + 0x0606060606060606) | {v}) & 0xF0F0F0F0F0F0F0F0;')
        o.append(f'{ind}  if ({v} & 255) == 0 {{ if (m_{u} & 0xFF00) == 0 {{ {fail} }} {v} = 0; {q} = {q} + 1; }} else {{')
        o.append(f'{ind}  if (m_{u} & 0xFFFFFFFF) != 0 {{')
        o.append(f'{ind}    if (m_{u} & 0xFFFF) != 0 {{ if (m_{u} & 0xFF) != 0 {{ {fail} }} {v} = {v} & 255; {q} = {q} + 1; }}')
        o.append(f'{ind}    else {{ if (m_{u} & 0xFF0000) != 0 {{ {leaf(2)} }} else {{ {leaf(3)} }} }}')
        o.append(f'{ind}  }} else {{ if m_{u} {{')
        o.append(f'{ind}    if (m_{u} & 0xFFFF00000000) != 0 {{ if (m_{u} & 0xFF00000000) != 0 {{ {leaf(4)} }} else {{ {leaf(5)} }} }}')
        o.append(f'{ind}    else {{ if (m_{u} & 0xFF000000000000) != 0 {{ {leaf(6)} }} else {{ {leaf(7)} }} }}')
        o.append(f'{ind}  }} else {{')
        o.append(f'{ind}    {v} = ({v} * 2561) >>> 8; {v} = (({v} & {A}) * 6553601) >>> 16; {v} = (({v} & {B}) * 42949672960001) >>> 32;')
        o.append(f'{ind}    {q} = {q} + 8;')
        o.append(f'{ind}    m_{u} = (ld8 {q}) - 48;')
        o.append(f'{ind}    if m_{u} <+ 10 {{ {v} = ({v} << 3) + ({v} << 1) + m_{u}; {q} = {q} + 1; if ((ld8 {q}) - 48) <+ 10 {{ {fail} }} }}')
        o.append(f'{ind}  }} }} }} }};')
        return o
    # swar: the first 8 bytes at once
    o.append(f'{ind}var {v} = (LDU({q})) ^ 0x3030303030303030;')
    o.append(f'{ind}{{ var m_{u} = (({v} + 0x0606060606060606) | {v}) & 0xF0F0F0F0F0F0F0F0;')
    o.append(f'{ind}  if m_{u} {{')
    o.append(f'{ind}    m_{u} = (((m_{u} >>> 4) + 0x0707070707070707) >>> 3) & 0x0101010101010101;')
    o.append(f'{ind}    m_{u} = ((((m_{u} & (0 - m_{u})) - 1) & 0x0101010101010101) * 0x0101010101010101) >>> 56;')
    o.append(f'{ind}    if m_{u} == 0 {{ {fail} }}')
    o.append(f'{ind}    if ({v} & 255) == 0 {{ if m_{u} != 1 {{ {fail} }} }}')
    o.append(f'{ind}    {q} = {q} + m_{u};')
    o.append(f'{ind}    {v} = {v} << ((8 - m_{u}) << 3);')
    o.append(f'{ind}    {v} = ({v} * 2561) >>> 8;')
    o.append(f'{ind}    {v} = (({v} & 0x00FF00FF00FF00FF) * 6553601) >>> 16;')
    o.append(f'{ind}    {v} = (({v} & 0x0000FFFF0000FFFF) * 42949672960001) >>> 32;')
    o.append(f'{ind}  }} else {{')
    o.append(f'{ind}    if ({v} & 255) == 0 {{ {fail} }}')
    o.append(f'{ind}    {v} = ({v} * 2561) >>> 8;')
    o.append(f'{ind}    {v} = (({v} & 0x00FF00FF00FF00FF) * 6553601) >>> 16;')
    o.append(f'{ind}    {v} = (({v} & 0x0000FFFF0000FFFF) * 42949672960001) >>> 32;')
    o.append(f'{ind}    {q} = {q} + 8;')
    o.append(f'{ind}    m_{u} = (ld8 {q}) - 48;')
    o.append(f'{ind}    if m_{u} <+ 10 {{ {v} = ({v} << 3) + ({v} << 1) + m_{u}; {q} = {q} + 1; if ((ld8 {q}) - 48) <+ 10 {{ {fail} }} }}')
    o.append(f'{ind}  }} }};')
    return o

STR = r'"((?:[^"\\]|\\.)*)"'
def process(src):
    out = []
    lines = src.split('\n'); had = False
    NUM = r'^(\s*)@NUM\(\s*(\w+)\s*,\s*(\w+)\s*,\s*(.*)\)\s*$'
    for i, line in enumerate(lines):
        m = re.match(r'^(\s*)@(LIT|CHK)\(\s*([^,]+?)\s*,\s*' + STR + r'\s*,\s*(.*)\)\s*$', line)
        if m:
            nx = re.match(NUM, lines[i + 1]) if NUMMODE == 'tree' and m.group(2) == 'LIT' else None
            had = nx is not None and nx.group(3) == m.group(3)
            out += lit(m.group(3), m.group(4), m.group(5).strip(), m.group(2) == 'LIT', m.group(1), nx.group(2) if had else None); continue
        m = re.match(NUM, line)
        if m:
            out += num(m.group(2), m.group(3), m.group(4).strip(), m.group(1), word=m.group(2) if had else None); had = False; continue
        m = re.match(r'^(\s*)@NUMW\(\s*(\w+)\s*,\s*(\w+)\s*,\s*(.*?)\s*,\s*(.*)\)\s*$', line)
        if m:
            out += num(m.group(2), m.group(3), m.group(5).strip(), m.group(1), word=m.group(4)); continue
        m = re.match(r'^(\s*)@SKIPNUM\(\s*(\w+)\s*,\s*(.*)\)\s*$', line)
        if m:
            out += num(None, m.group(2), m.group(3).strip(), m.group(1), skip=True); continue
        m = re.match(r'^(\s*)@XNEXT\((\w+)\)\s*$', line)
        if m:
            d, i = m.group(1), m.group(2)
            out += [f'{d}{{ var h = ld64 FE_NIE;', f'{d}  if {i} == h {{ st FE_NIE, {i} + 1; }}',
                    f'{d}  else {{ if {i} >+ h {{ st FE_SKEW, (ld64 FE_SKEW) + h - {i}; st FE_NIE, {i} + 1; }}',
                    f'{d}    else {{ st FE_SKEW, (ld64 FE_SKEW) + 1; }} }} }};']; continue
        line = re.sub(r'@W\(' + STR + r'\)', lambda k: str(w64(unesc(k.group(1)))), line)
        line = re.sub(r'@N\(' + STR + r'\)', lambda k: (lambda b: f'{len(b)}, {w64(b[:8])}, {w64(b[8:16])}')(unesc(k.group(1))), line)
        if re.search(r'@(LIT|CHK|NUM|NUMW|SKIPNUM|XNEXT|W|N)\b', line.split('//')[0]): sys.exit('gen.py: unexpanded form: ' + line)
        out.append(line)
    return '\n'.join(out)

for f in sorted(glob.glob(os.path.join(here, '*.pkt'))):
    name = os.path.basename(f)[:-4]
    dst = os.path.join(here, '..', 'src', f'50_fe_{name}.pk')
    text = open(f).read()
    if OPT.get('LOOP') == 'call':
        # experiment: every line function returns the next position to a loop that calls it
        text = text.replace('return fe_line(q);', 'return q;').replace('return fe_line(p);  // the line loop', 'while p { p = fe_line(p); } return 0;')
    body = process(text)
    new = f'// GENERATED by fe/gen.py from fe/{name}.pkt -- edit that file, not this one.\n' + body
    if not os.path.exists(dst) or open(dst).read() != new: open(dst, 'w').write(new)

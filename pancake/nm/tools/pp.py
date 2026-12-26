#!/usr/bin/env python3
"""Preprocessor for the hand-written Pancake sources (.pk -> .pnk).

  #define NAME expr          integer constant (Python arithmetic over earlier names; hex allowed)
  #macro  NAME(a, b) body    expression macro, one line; arguments are substituted in parentheses,
                             the expansion is wrapped in parentheses
  fun f(a, b) {              ->  fun 1 f(1 a, 1 b) {        (also `inline fun`)
  var x = e;                 ->  var 1 x = e;
  ld64 e                     ->  lds 1 e
  0x1F                       ->  31
Everything else is Pancake as the compiler reads it.  Usage: pp.py out.pnk in1.pk in2.pk ...

Event counters (measurement builds only, tools/cnt.sh): with PP_COUNT=1 in the environment a
comment `//#C name` becomes "counter name += 1" and `//#C name += expr` adds expr; the counters are
64-bit cells from GLOB + 0x100000 in order of first appearance, their names are written to
out.pnk.cnt; `//#CC stmt` is a statement of the counting build only.  Without PP_COUNT these are comments and the output is unchanged.
"""
import os, re, sys
COUNT = os.environ.get('PP_COUNT') == '1'
CNTB = (64 << 30) + 0x100000
counters = []
def count_stmt(m):
    name, add = m.group(1), m.group(2)
    if name not in counters: counters.append(name)
    a = CNTB + 8 * counters.index(name)
    return f'st {a}, (ld64 {a}) + ({add.strip() if add else 1});'

defs = {}
macros = {}
IDENT = re.compile(r'[A-Za-z_][A-Za-z_0-9]*')

def ev(expr, where):
    e = re.sub(r'[A-Za-z_][A-Za-z_0-9]*', lambda m: str(defs[m.group(0)]) if m.group(0) in defs else m.group(0), expr)
    try:
        v = eval(e, {"__builtins__": {}}, {})
    except Exception as x:
        sys.exit(f'{where}: bad constant expression {expr!r}: {x}')
    if not isinstance(v, int) or v < 0 or v >= 1 << 64:
        sys.exit(f'{where}: constant out of range: {expr!r} = {v}')
    return v

def split_args(s, i, where):
    # s[i] == '(' ; returns (args, index after ')')
    depth = 0; args = []; cur = []
    j = i
    while j < len(s):
        c = s[j]
        if c == '(':
            depth += 1
            if depth > 1: cur.append(c)
        elif c == ')':
            depth -= 1
            if depth == 0:
                a = ''.join(cur).strip()
                if a or args: args.append(a)
                return args, j + 1
            cur.append(c)
        elif c == ',' and depth == 1:
            args.append(''.join(cur).strip()); cur = []
        else:
            cur.append(c)
        j += 1
    sys.exit(f'{where}: unbalanced parentheses in macro call')

def expand(s, where, depth=0):
    if depth > 40: sys.exit(f'{where}: macro recursion')
    out = []; i = 0
    while i < len(s):
        m = IDENT.match(s, i)
        if not m:
            # skip numbers as a whole (so that 0x.. / digits are not split)
            n = re.match(r'0x[0-9A-Fa-f_]+|[0-9][0-9_]*', s[i:])
            if n:
                t = n.group(0).replace('_', '')
                out.append(str(int(t, 16)) if t.startswith('0x') else t); i += len(n.group(0)); continue
            out.append(s[i]); i += 1; continue
        name = m.group(0); i = m.end()
        if name in macros:
            k = i
            while k < len(s) and s[k] == ' ': k += 1
            if k < len(s) and s[k] == '(':
                params, body = macros[name]
                args, i = split_args(s, k, where)
                if len(args) != len(params):
                    sys.exit(f'{where}: macro {name} expects {len(params)} arguments, got {len(args)}')
                args = [expand(a, where, depth + 1) for a in args]
                mp = dict(zip(params, args))
                b = IDENT.sub(lambda q: '(' + mp[q.group(0)] + ')' if q.group(0) in mp else q.group(0), body)
                out.append('(' + expand(b, where, depth + 1) + ')'); continue
            sys.exit(f'{where}: macro {name} used without arguments')
        if name in defs:
            out.append(str(defs[name])); continue
        out.append(name)
    return ''.join(out)

def sugar(line):
    m = re.match(r'^(\s*)(inline\s+|export\s+)?fun\s+([A-Za-z_]\w*)\s*\(([^)]*)\)(.*)$', line)
    if m:
        ps = [p.strip() for p in m.group(4).split(',') if p.strip()]
        line = f"{m.group(1)}{m.group(2) or ''}fun 1 {m.group(3)}({', '.join('1 ' + p for p in ps)}){m.group(5)}"
    line = re.sub(r'\bvar\s+(?!1\s)([A-Za-z_]\w*)\s*=', r'var 1 \1 =', line)
    line = re.sub(r'\bld64\b', 'lds 1', line)
    return line

def main():
    out = []
    for fn in sys.argv[2:]:
        out.append(f'// ---- {fn}')
        for ln, line in enumerate(open(fn), 1):
            where = f'{fn}:{ln}'
            line = line.rstrip('\n')
            if COUNT and '//#CC ' in line: line = line.replace('//#CC ', '', 1)   # a raw statement of the counting build
            if COUNT and '//#C ' in line:
                line = re.sub(r'//#C\s+([A-Za-z_]\w*)(?:\s*\+=\s*([^;]*?))?\s*;?\s*$', count_stmt, line)
            code = line.split('//', 1)[0]
            s = code.strip()
            if s.startswith('#define'):
                m = re.match(r'#define\s+([A-Za-z_]\w*)\s+(.*)$', s)
                if not m: sys.exit(f'{where}: bad #define')
                if m.group(1) in defs or m.group(1) in macros: sys.exit(f'{where}: {m.group(1)} redefined')
                defs[m.group(1)] = ev(m.group(2), where)
                out.append(''); continue
            if s.startswith('#macro'):
                m = re.match(r'#macro\s+([A-Za-z_]\w*)\s*\(([^)]*)\)\s*(.*)$', s)
                if not m: sys.exit(f'{where}: bad #macro')
                if m.group(1) in defs or m.group(1) in macros: sys.exit(f'{where}: {m.group(1)} redefined')
                macros[m.group(1)] = ([p.strip() for p in m.group(2).split(',') if p.strip()], m.group(3))
                out.append(''); continue
            if s.startswith('#'): sys.exit(f'{where}: unknown directive')
            out.append(sugar(expand(code, where)).rstrip())
    open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
    if COUNT: open(sys.argv[1] + '.cnt', 'w').write('\n'.join(counters) + '\n')

main()

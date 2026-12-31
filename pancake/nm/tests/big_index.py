#!/usr/bin/env python3
"""Verdicts on files whose indices are too big for the program's tables:  tests/big_index.py [BIN]

A file that defines such an index is declined (exit 2).  One that is wrong for another reason is rejected (exit 1),
also if it uses an undefined big index.  Each file is checked with one process and with eight.
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(HERE, '../../build/nm')
META = '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.30.0"}}}'


def base(n=1, l=1, e=0):
    """def D : Type := Prop, with the given indices for the name, the level and the first expression"""
    return ['{"in":%d,"str":{"pre":0,"str":"D"}}' % n, '{"il":%d,"succ":0}' % l, '{"ie":%d,"sort":%d}' % (e, l), '{"ie":5,"sort":0}',
            '{"def":{"all":[%d],"hints":"opaque","levelParams":[],"name":%d,"safety":"safe","type":%d,"value":5}}' % (n, n, e)]


def text(lines, end='\n', meta=META):
    return '\n'.join([meta] + lines) + end


def large(last, end=''):
    """More than 16 MiB that are re-spelled (a space in each line), then a record, at which the text read so far is
    given back, then `last`."""
    b = base()
    return text(b[:4] + ['{"ie": %d,"sort":0}' % i for i in range(100, 900000)] + b[4:] + last, end)


B = base()
E = '{"in":%s,"str":{"pre":0,"str":"E"}}'
ACC, REJ, DEC = 0, 1, 2
# with as many spaces between them as LEFT and a line's end are long, LEFT starts where the re-spelled line 1 ends
HALF, LEFT = '{"meta":{"a":', '{"in":1000000000000000,"z":0}}}'
CASES = [
    ('in order', text(B), ACC),
    ('largest name', text(base(n=239999998)), ACC),
    ('largest level', text(base(l=134217727)), ACC),
    ('largest expression', text(base(e=999999999)), ACC),
    *[('name %d' % n, text(base(n=n)), DEC) for n in (239999999, 240000000, 10**9, 10**14, 10**20)],
    *[('level %d' % n, text(base(l=n)), DEC) for n in (134217728, 10**9, 10**14, 10**20)],
    *[('expression %d' % n, text(base(e=n)), DEC) for n in (10**9, 10**14, 10**20)],
    ('index at the end of the line', text(['{"bvar":0,"ie":10000000000}'] + B), DEC),
    ('other spelling', text(['{ "str" : {"str":"E","pre":0} , "in" : 1000000000000000 }'] + B), DEC),
    ('last line without end', text(B + ['{"ie":1000000000000000,"sort":0}'], ''), DEC),
    ('undefined expression', text(B[:3] + ['{"app":{"arg":10000000000,"fn":0},"ie":9}'] + B[3:]), REJ),
    ('undefined name', text(['{"in":2,"str":{"pre":1000000000000000,"str":"E"}}'] + B), REJ),
    ('undefined type', text(B[:4] + [B[4].replace('"type":0', '"type":10000000000')]), REJ),
    ('index taken', text(B[:1] + [E % 1] + B[1:]), REJ),
    ('leading zero', text([E % '0000000000000000002'] + B), REJ),
    ('negative', text([E % '-10000000000000000'] + B), REJ),
    ('fraction', text([E % '10000000000000000.5'] + B), REJ),
    ('index in a string', text([r'{"in":2,"str":{"pre":7,"str":"\"ie\":10000000000}"}}'] + B), REJ),
    # the re-spelling refuses line 2; what it left of line 1 looks like a definition there
    ('left by the re-spelling', text(['{"in":2,'] + B, meta=HALF + ' ' * (len(LEFT) + 1) + LEFT), REJ),
    # past the first 16 MiB the text that was read is given back
    ('large', large([], '\n'), ACC),
    ('large, level', large(['{"il":134217728,"succ":0}']), DEC),
    ('large, expression', large(['{"ie":1000000000,"sort":0}']), DEC),
    ('large, name', large([E % 10**15]), DEC),
    ('large, undefined', large(['{"app":{"arg":10000000000,"fn":0},"ie":9}']), REJ),
    ('large, index taken', large(['{"ie": 100,"sort":0}']), REJ),
]


def main():
    bad = 0
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 't.ndjson')
        for name, t, want in CASES:
            with open(f, 'w') as o:
                o.write(t)
            for jobs in ('1', '8'):
                env = dict(os.environ, NM_JOBS=jobs)
                env.setdefault('NM_PINS', os.path.join(HERE, '../pins/pins.ndjson'))
                r = subprocess.run([BIN, f], env=env, capture_output=True, text=True, timeout=120)
                if r.returncode != want:
                    bad += 1
                    print(f'FAILED: {name} (NM_JOBS={jobs}): exit {r.returncode}, not {want}: {r.stdout.strip()}')
    print(f'{len(CASES)} files, {bad} wrong verdicts')
    sys.exit(bad != 0)


main()

"""Generate rational endpoint proposals. Lean independently accepts or rejects each row."""
import argparse
import itertools
import math
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCALE = 10**12
PI = (Q("3.14159265358979323846"), Q("3.14159265358979323847"))


def outward(lo, hi):
    return (Q(math.floor(lo*SCALE), SCALE), Q(math.ceil(hi*SCALE), SCALE))


def point(x):
    return (x, x)


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def minus(a, b):
    return a[0]-b[1], a[1]-b[0]


def times(a, b):
    assert min(a[0], b[0]) >= 0
    return a[0]*b[0], a[1]*b[1]


def over(a, b):
    assert a[0] >= 0 and b[0] > 0
    return a[0]/b[1], a[1]/b[0]


def atan_bound(b):
    def poly(x, stop):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(stop))
    return outward(poly(b[0], 10), poly(b[1], 9))


def exp_bound(b):
    def poly(x):
        return sum((x/4)**i/math.factorial(i) for i in range(14))
    err = Q(15, 14*math.factorial(14))
    assert 0 <= b[0] <= b[1] <= 4 and poly(b[0]) > err
    return outward((poly(b[0])-err)**4, (poly(b[1])+err)**4)


def literal(q):
    return str(q.numerator) if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def pair(b):
    return '⟨' + ', '.join(map(literal,b)) + '⟩'


def row(g, o, w):
    beta_floor = math.isqrt(math.floor((o*o-(g/2)**2)*SCALE**2))
    beta = Q(beta_floor,SCALE), Q(beta_floor+1,SCALE)
    d = times(beta,point(12-w))
    k = over(point(g),beta)
    h = over(times(k,d),point(2))
    s = plus(point(2*g*w),h)
    base = atan_bound(over(h,d))
    out = atan_bound(over(s,d))
    half_pi = over(PI,point(2))
    boxes = [beta,base,out,exp_bound(times(k,minus(half_pi,base))),
             exp_bound(times(k,minus(half_pi,out))), exp_bound(times(k,plus(half_pi,base)))]
    return '⟨⟨' + ', '.join(map(literal,(g,o,w))) + '⟩,\n  ' + ',\n  '.join(map(pair,boxes)) + '⟩'


def source():
    text = ['import Watermelon.Thresholds', '', '/-! Generated rational proposals for the published 3 × 3 × 3 grid. Regenerate with scripts/certificates.py. -/',
            'namespace Watermelon.Grid', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '']
    names = []
    for i,(g,o,w) in enumerate(itertools.product(map(Q,['.04','.08','.12']),
                map(Q,['.16','.20','.24']),map(Q,['.5','1','2']))):
        name = f'row{i:02d}'
        names.append(name)
        text.append(f'def {name} : Row := {row(g,o,w)}\n')
    text += ['def rows : List Row := ['+', '.join(names)+']','end Watermelon.Grid','']
    return '\n'.join(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = ROOT/'Watermelon'/'GridData.lean'
    proposed = source()
    if args.check:
        if path.read_text() != proposed:
            raise SystemExit('GridData.lean differs from the generator output.')
    else:
        path.write_text(proposed)

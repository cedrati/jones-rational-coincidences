"""Compare formula (1) with Lasker arXiv:2309.10819 Lemma 6.1 / Cor 6.2 / Thm 1.1."""
from fractions import Fraction as F
from math import gcd
import sympy as sp

q = sp.symbols('q')

def qint(c):
    return sum(q**i for i in range(c))

def neg_cf(x):
    # x = c1 - 1/(c2 - 1/(...)), ci>=2 (x>1)
    out = []
    while True:
        c = -((-x.numerator) // x.denominator)  # ceil
        if x == c:
            out.append(c); return out
        out.append(c)
        x = 1 / (c - x)

def S_ours(a, s):
    cs = neg_cf(F(a, s) + 1)
    M = sp.eye(2)
    for c in cs:
        M = M * sp.Matrix([[qint(c), -q**(c-1)], [1, 0]])
    R, S = sp.expand(M[0, 0]), sp.expand(M[1, 0])
    return sp.Poly(R, q), sp.Poly(S, q)

def reg_cf(x):
    out = []
    while True:
        a = x.numerator // x.denominator
        out.append(a)
        if x == a: return out
        x = 1 / (x - a)

def mgo(x):
    """MGO q-rational for x>0 via regular CF with even length (rational function)."""
    a = reg_cf(x)
    if len(a) % 2 == 1:
        a[-1] -= 1; a.append(1)
    # evaluate from the bottom
    n = len(a)
    val = None
    for i in range(n - 1, -1, -1):
        if i % 2 == 0:
            base = qint(a[i])
            v = base if val is None else base + q**a[i] / val
        else:
            base = qint(a[i]).subs(q, 1/q)
            v = base if val is None else base + q**(-a[i]) / val
        val = v
    return sp.cancel(sp.together(val))

def normalised_numden(expr):
    num, den = sp.fraction(sp.cancel(expr))
    num, den = sp.Poly(num, q), sp.Poly(den, q)
    # remove common q powers
    def low(p):
        return min(m[0] for m in p.monoms())
    k = min(low(num), low(den))
    num = sp.Poly(sp.expand(num.as_expr() / q**k), q)
    den = sp.Poly(sp.expand(den.as_expr() / q**k), q)
    # sign: make den(1)>0
    if den.eval(1) < 0:
        num, den = -num, -den
    return num, den

def depth(x):
    # Stern-Brocot depth with D(1/2)=0, D(0/1)=D(1/1)=-1 ; for x>0 : sum of partial quotients - 2
    return sum(reg_cf(x)) - 2

def thomae(x):
    return F(1, x.denominator)

def d1(p):
    return p.diff(q).eval(1)

rows = []
for s in range(2, 16):
    for a in range(1, s):
        if gcd(a, s) != 1: continue
        R, S = S_ours(a, s)
        N = S.degree()
        astar = pow(a, -1, s)
        lhs1 = 2 * d1(S)
        rhs1 = N * s + astar - a
        assert lhs1 == rhs1, (a, s)
        assert N == sum(reg_cf(F(s, a))) - 1
        # Lasker on x = a/s (a = numerator, b = s)
        x = F(a, s)
        num, den = normalised_numden(mgo(x))
        assert num.eval(1) == a and den.eval(1) == s, (a, s, num, den)
        # compare our S with MGO denominator of a/s
        sameS = sp.expand(den.as_expr() - S.as_expr()) == 0
        D = depth(x)
        # Thm 1.1
        der = sp.diff(mgo(x), q).subs(q, 1)
        thm11 = F(1, 2) * (x * x - x + 1 - thomae(x) ** 2)
        ok11 = sp.Rational(thm11.numerator, thm11.denominator) == sp.nsimplify(der)
        lem61 = F(D * (s + astar - a), 2)
        ok61 = lem61 == d1(num)
        cor62 = F(1 - a * a + s * astar + s * s * (1 - D), 2 * a)
        ok62 = cor62 == d1(den)
        rows.append((a, s, N, D, astar, int(d1(den)), str(cor62), sameS, ok11, ok61, ok62))

bad = [r for r in rows if not (r[-1] and r[-2] and r[-3])]
print("tested", len(rows), "fractions; formula (1) verified for all")
print("S_ours == MGO denominator of a/s :", all(r[7] for r in rows))
print("Thm1.1 ok:", all(r[8] for r in rows), " Lem6.1 ok:", all(r[9] for r in rows), " Cor6.2 ok:", all(r[10] for r in rows))
for r in rows[:12] + bad[:15]:
    print(r)

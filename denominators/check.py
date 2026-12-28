"""Exact checks for the note on denominators of q-deformed rationals. Python 3, no library.   python3 check.py
S(a/s) is computed from the published definition: x = c1 - 1/(c2 - ...), c_i >= 2, x = a/s + 1."""
from math import gcd


def add(x, y):
    n = max(len(x), len(y))
    return [(x[i] if i < len(x) else 0) + (y[i] if i < len(y) else 0) for i in range(n)]


def denominator(a, s):
    r, t, c = a + s, s, []
    while t:
        k = -(-r // t)
        assert k >= 2
        c.append(k)
        r, t = t, k * t - r
    R, S = [1], []
    for k in reversed(c):                       # (R, S) -> ([k] R - q^(k-1) S, R)
        P = []
        for i in range(k):
            P = add(P, [0] * i + R)
        P = add(P, [0] * (k - 1) + [-v for v in S])
        while P[-1] == 0:
            P.pop()
        R, S = P, R
    return tuple(S)


assert denominator(2, 5) == (1, 1, 2, 1)                                  # S(7/5), printed in the paper
assert denominator(5, 24) == denominator(11, 24) == (1, 2, 3, 4, 4, 4, 3, 2, 1)   # printed in the paper
assert denominator(2, 7) == (1, 1, 2, 2, 1)                               # the figure

n = 0
for s in range(2, 400):
    for a in range(1, s):
        if gcd(a, s) == 1:
            S = denominator(a, s)
            assert sum(S) == s
            assert (2 * sum(i * v for i, v in enumerate(S)) - (pow(a, -1, s) - a)) % s == 0
            assert S[-1] == 1 and 2 * sum(i * v for i, v in enumerate(S)) == (len(S) - 1) * s + pow(a, -1, s) - a
            n += 1
print("Lemma 2 and Theorem 5: exact for the %d fractions with s < 400" % n)

pairs = other = 0
for s in range(2, 260):
    seen = {}
    for a in range(1, s):
        if gcd(a, s) == 1:
            seen.setdefault(denominator(a, s), []).append(a)
    for L in seen.values():
        for i, b in enumerate(L):
            for a in L[:i]:
                pairs += 1
                assert (a - b) * (a * b + 1) % s == 0
                other += (a * b + 1) % s != 0
print("Theorem 1: exact for the %d pairs a < b < s < 260 with the same denominator" % pairs)
print("Among them, %d pairs with ab + 1 not a multiple of s (s is then composite)" % other)
assert 8 * -1 == (1 - 3) * (1 * 3 + 1) and denominator(1, 8) != denominator(3, 8)
print("Not sufficient: s = 8, a = 1, b = 3")

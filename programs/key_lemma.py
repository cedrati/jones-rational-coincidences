"""The third move: an instance of the Key Lemma 6.3(1) of the paper, with two blocks (PROOF.md, last section). Needs sympy."""
from laurent import *
U = [(6, 4), (2, 7, 3, 2, 4)]
V = [(4, 6), (2, 3, 2, 6, 5)]
D = {-1: 1, 1: -1}                                     # d = i D, with D = 1/u - u
def J(C):                                              # (1 d) C (1 0)^T
    return pl(C[0], mu(D, C[2], -1))
def K(C):                                              # (1 d) C (1 -d)^T
    return pl(pl(J(C), mu(D, C[1])), mu(mu(D, D), C[3]))
def alpha(C):                                          # (1 0) C (1 0)^T
    return pl(C[0], {})
CU, CV = [product(s) for s in U], [product(s) for s in V]
one = all(J(CU[j]) == J(CV[j]) for j in (0, 1))
two = all(pl(mu(K(CU[j]), alpha(CU[l])), {}) == pl(mu(K(CV[j]), alpha(CV[l])), {}) for j, l in ((0, 1), (1, 0)))
print("Key Lemma 6.3(1), first condition, both blocks, exactly:", one)
print("Key Lemma 6.3(1), second condition, both pairs, exactly:", two)
assert one and two
for d in range(-9, 10):
    g, h = U[0] + (d,) + U[1], V[0] + (d,) + V[1]
    (p, q), (r, s) = fraction(g), fraction(h)
    same = q % p == s % p or q * s % p == 1
    assert p == r == abs(4761 * d - 3818) and J(product(g)) == J(product(h)) and not same
    if d in (-1, 0, 1, 2, 3):
        print("  d = %2d: %d/%d and %d/%d, %s" % (d, p, q % p, r, s % p, "knots" if p % 2 else "links with two components"))
print("numerator |4761 d - 3818|: odd exactly when d is odd. Same polynomial and different fractions for d from -9 to 9.")
print("255 * 196 = 1 modulo 943:", 255 * 196 % 943 == 1)

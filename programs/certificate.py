"""Certificate for the pivot rule (PROOF.md, step 3). Python 3, no library.

States: the pairs (c : d) modulo l, up to a factor. Letter S: (c : d) -> (d : -c). Letter T: (c : d) -> (c : c + d).
A word in S and T moves the state. We count, modulo 2, how often it uses a marked step.
PSL2(Z) = < S, T | S^2 = (S T)^3 = 1 >. From every state, S S and S T S T S T come back to the state and use an even number
of marked steps. So the parity depends only on the matrix. On the words that keep the state (0 : 1), that is on Gamma0(l),
the parity of a product is the sum of the parities. The order of the pieces does not matter."""
MARKED = {23: {("T", (1, 11)), ("T", (1, 21))}, 41: {("T", (1, 12)), ("T", (1, 16))}}
def norm(c, d, l):
    c %= l; d %= l
    return (0, 1) if c == 0 else (1, d * pow(c, -1, l) % l)
def step(x, letter, l):
    c, d = x
    return norm(d, -c, l) if letter == "S" else norm(c, c + d, l)
def walk(x, word, l):
    parity = 0
    for letter in word:
        parity ^= (letter, x) in MARKED[l]
        x = step(x, letter, l)
    return x, parity
def word(a, b, c, d):
    """A word in S, T, t = T^-1 for the matrix, up to sign (Euclid)."""
    w = ""
    while c:
        q = a // c
        w += ("T" * q if q >= 0 else "t" * -q) + "S"
        a, b, c, d = c, d, q * c - a, q * d - b
    n = a * b
    return w + ("T" * n if n >= 0 else "t" * -n)
def parity(m, l):
    w = word(*m)
    x = (1, 0, 0, 1)                                   # the word gives back the matrix, up to sign
    for k in w:
        a, b, c, d = x
        x = (b, -a, d, -c) if k == "S" else (a, a + b, c, c + d) if k == "T" else (a, b - a, c, d - c)
    assert x in (m, tuple(-v for v in m))
    w = w.replace("t", "T" * (l - 1))                  # T^l comes back to every state; its parity is checked below
    end, p = walk((0, 1), w, l)
    assert end == (0, 1)
    return p
for l in (23, 41):
    states = [(0, 1)] + [(1, x) for x in range(l)]
    assert all(walk(x, "SS", l) == (x, 0) for x in states)
    assert all(walk(x, "ST" * 3, l) == (x, 0) for x in states)
    assert all(walk(x, "T" * l, l) == (x, 0) for x in states)
    assert walk((0, 1), "T", l) == ((0, 1), 0)         # the twist does not count
    out = {}
    for q in (173, 278, 196, 255):
        s = pow(q, -1, 943)
        out[q] = parity((q, (q * s - 1) // 943, 943, s), l)
    print("l = %d: marked steps %s, parity of each fraction 943/q: %s" % (l, sorted(MARKED[l]), out))
    assert out[173] == out[278] != out[196] == out[255]
print("The two knots have different parities, for 23 and for 41.")

# Control: random words, compared with the word given by Euclid for the same matrix; and random moves on pieces.
import random
rng = random.Random(1)
def matrix(seq):                                       # S T^n1 S T^n2 ... S
    a, b, c, d = 0, -1, 1, 0
    for n in seq:
        b, d = b + n * a, d + n * c
        a, b, c, d = b, -a, d, -c
    return a, b, c, d
def direct(seq, l):
    return walk((0, 1), "S" + "".join("T" * (n % l) + "S" for n in seq), l)
def join(p, d):
    return sum(((x,) + y for x, y in zip(d, p[1:])), p[0])
tests = moves = 0
while tests < 3000 or moves < 300:
    l = rng.choice((23, 41))
    seq = tuple(rng.randint(-6, 6) for _ in range(rng.randint(1, 7)))
    end, p = direct(seq, l)
    if end != (0, 1):
        continue
    assert matrix(seq)[2] % l == 0 and parity(matrix(seq), l) == p
    tests += 1
    pieces = [seq, tuple(-n for n in seq[::-1]), seq + (rng.randint(-3, 3),) + seq]
    pieces = [rng.choice(pieces) for _ in range(rng.randint(2, 4))]
    d = [rng.randint(-3, 3) for _ in pieces[1:]]
    assert direct(join(pieces, d), l) == direct(join(pieces[::-1], d[::-1]), l)
    moves += 1
print("controls: %d words and %d moves agree" % (tests, moves))

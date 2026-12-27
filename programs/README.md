# Programs

All the computations are exact. The outputs are in [`output/`](output/).

| Program | What it checks | Needs |
| --- | --- | --- |
| [`certificate.py`](certificate.py) | Step 3: the marked steps and the parities, then some random controls | Python 3 only |
| [`check_knots.py`](check_knots.py) | Step 1: same polynomial, and no third knot. Step 2: the factors of $\alpha$. Step 4: the knots of determinant 23 and 41, and the algebra of the four kinds of blocks | sympy |
| [`zero_blocks.py`](zero_blocks.py) | Step 2: pieces with $\alpha = 0$ | sympy |
| [`key_lemma.py`](key_lemma.py) | Last section: the two hypotheses of the Key Lemma 6.3(1) | sympy |
| [`laurent.py`](laurent.py) | The matrices $B_n$, used by the others | sympy |

```bash
cd programs
python3 certificate.py
python3 check_knots.py
```

Each program takes a few seconds. The random controls are only controls: the proof uses the exhaustive checks.

# The coincidences up to determinant 20,000

*Status: a computation, not a proof. Polynomials are compared at random points modulo a large prime, 2^61 − 1, not coefficient by coefficient.*

| Determinant | Rational knots, up to mirror image | Groups of knots with the same Jones polynomial |
| --- | --- | --- |
| below 900 | 41,514 | 223, as in the paper |
| 900 to 4,999 | 1,228,291 | 3,703 |
| 5,000 to 19,999 | 19,008,757 | 28,046 |

**Data.** `coincidences.txt.gz`: one group per line, `p q1 q2 ...`. A sign $-$ before $q$ means that the mirror image must be taken.

**Do the two moves explain them?** Below 900, yes: our search finds moves for the 223 groups, as the authors say. From 900 to 4,999, a longer search explains 3,623 groups. The other 80 are in [`not_explained_5000.txt`](not_explained_5000.txt). **Only one of them, 943, is proved to escape.** For the others, a larger search could still find a move.

**Programs.** `census.c` lists the candidates, and `same_jones.cpp` keeps the true coincidences.

```bash
gcc -O3 census.c -o census && ./census 3 5000 > candidates.txt      # less than one second
g++ -O3 -std=c++17 same_jones.cpp -o same_jones && ./same_jones 0 < candidates.txt
```

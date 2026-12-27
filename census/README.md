# The coincidences up to determinant 20,000

*Status: a computation, not a proof. The programs compare polynomials at a few points modulo a large prime, not coefficient by coefficient. Afterwards, the equalities found were all confirmed with exact polynomials ([note B](../twins/CONJECTURE.md#4-the-census-exact-rules)).*

| Determinant | Rational knots, up to mirror image | Groups of knots with the same Jones polynomial |
| --- | --- | --- |
| below 900 | 41,514 | 223, as in the paper |
| 900 to 4,999 | 1,228,291 | 3,703 |
| 5,000 to 19,999 | 19,008,757 | 28,046 |

**Data.** `coincidences.txt.gz`: one group per line, `p q1 q2 ...`. A sign $-$ before $q$ means that the mirror image must be taken.

**Do the two moves explain them?** Below 900, yes: our search finds moves for the 223 groups, as the authors say. From 900 to 4,999, a longer search explains 3,623 groups. The other 80 are in [`not_explained_5000.txt`](not_explained_5000.txt). **All of them escape**: 943 by a proof checked by Lean, the 79 others by a computation on top of theorems checked by Lean ([note C](../twins/OBSTRUCTION.md), [note E](../twins/FINER.md)).

**Programs.** `census.c` lists the candidates, and `same_jones.cpp` keeps the true coincidences. `census2.cpp` is a second census, written separately with another formula and another prime: it finds the same 32,793 pairs. The exact rules, and why no pair can be missed if the programs are correct, are in [note B](../twins/CONJECTURE.md#4-the-census-exact-rules).

```bash
gcc -O3 census.c -o census && ./census 3 5000 > candidates.txt      # less than one second
g++ -O3 -std=c++17 same_jones.cpp -o same_jones && ./same_jones 0 < candidates.txt
g++ -O3 -march=native -std=c++17 census2.cpp -o census2 && ./census2 3 20000 > pairs.txt      # about 40 seconds
```

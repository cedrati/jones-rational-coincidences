# Twin rational knots: five notes

*What could replace the two moves, and which knots escape them? The notes are separate, because their status is different.*

| Note | Status |
| --- | --- |
| **A. [A divisibility rule](THEOREM.md)** ([français](THEOREM.fr.md)): if $p/q$ and $p/q'$ have the same Jones polynomial, then $p$ divides $(q'-q)(qq'-1)$ | **Theorem**, written proof. Not claimed to be new |
| **B. [One brick and two moves](CONJECTURE.md)** ([français](CONJECTURE.fr.md)): they would give all the twins | **Conjecture**. 32,792 pairs out of 32,793 are constructed; one is open |
| **C. [Groups that the two moves cannot join](OBSTRUCTION.md)** ([français](OBSTRUCTION.fr.md)) | **Theorems checked by Lean, and a computation**: 928 groups below 20,000 |
| **D. [No torsion](TORSION.md)** ([français](TORSION.fr.md)): the test of note C loses nothing in the group that it uses | **Theorem**, written proof. Probably close to known results |
| **E. [A finer test](FINER.md)** ([français](FINER.fr.md)) | **Theorem checked by Lean, and a computation**: 37 more groups, and a complete answer below 5,000 |

Read by AI only: see [who checked what](../REVIEWS.md).

## Check it yourself

```bash
python3 verify.py constructions.txt.gz            # all the constructions, exact, about 4 minutes
python3 verify.py constructions.txt.gz 0 5000     # only the first 5,000
python3 verify.py constructions.txt.gz selftest   # damaged constructions must be refused
python3 homcheck.py                               # why 943 needs a flip; needs numpy
python3 homcheck_first.py                         # the same, by another program
```

| File | Content |
| --- | --- |
| `constructions.txt.gz` | One pair per line: `p q1 q2 ok flips tree`. In a tree, `L` is a leaf (a brick), `J` a join, `F` a flip, and `<x\|y>` gives the two matrices |
| `verify.py` | The exact checker |
| `search.cpp` | The program that found the constructions. It is not trusted: `verify.py` checks its results |
| `homcheck.py`, `homcheck_first.py` | The homology test of note B, section 3 |
| `journal.txt` | The output of all the checks |
| [`obstruction/`](obstruction/) | Programs and results of note C: `sh run.sh` |
| [`finer/`](finer/) | Programs and results of note E: `sh run_finer.sh` |

To search again for one pair: `g++ -O3 -march=native -std=c++17 search.cpp -o search`, then `echo "943 173 196" | ONLY=1 FAC=30 TREE=1 ./search 4 6`. A larger `FAC` allows larger pieces.

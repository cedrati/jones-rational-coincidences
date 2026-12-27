# Note C. Groups of twins that the two moves cannot join

*[Longer version, in French, with all the proofs](OBSTRUCTION.fr.md)* · *Olivier Cedrati and Claude (Anthropic), 27 December 2026.*

**Status.** The theorems are checked by Lean. The list of the groups comes from an exact computation, and it also uses the [census](CONJECTURE.md#4-the-census-exact-rules). Read by AI only. The notation is that of [note A](THEOREM.md) and [note B](CONJECTURE.md).

## 1. The idea

Note B shows that the pair 943 is not obtained by any join without a flip. The same test can be used for all pairs of twins. The two moves of Lawrence and Rosenstein are themselves joins without a flip. So **a pair that is blocked by this test escapes the two moves.**

## 2. The theorems

A pair $(g,h)$ is **simple** if it is a join, with one ratio $\kappa$, of bricks and of compatible pairs whose first term has trace $0$, $\pm1$ or $\pm2$.

| Statement | In Lean |
| --- | --- |
| Move 2 (Theorem 6.8 of the paper) gives a simple pair, for the four kinds of blocks | `move2_linked` |
| Move 1 (Theorem 7.10) gives a simple pair, with the second word read backwards | `move1_linked` |
| Simple pairs are stable by exchange, by reversal, and by powers of $T$ | `Linked.swap`, `Linked.bw`, `Linked.pow` |
| **Theorem 11.** If a move joins two knots, then two fixed matrices of these knots form a simple pair, in one of two orientations, up to a power of $T$ | `orientations`, `Move.joined` |
| The two terms of a simple pair, the second one reversed, have the same class in the group $H$ of note B | `Linked.sameClass` |
| **Chains.** If no pair between two parts of a group is simple, no chain of moves goes from one part to the other | `no_chain` |

So if the classes are different **in both orientations**, no move joins the two knots.

## 3. The test

Let $X$ be the finite set of the classes of $\Gamma_t$. A **weight** is a function $s$ on $X$ with $s(xS)=-s(x)$, and with sum zero along every cycle of $T$. The sum of a word is the sum of the weights along its path in $X$.

> **Criterion** (`criterion`, `weight_eq`). For a simple pair, every weight gives the same sum to the first word and to the second word read backwards.

So **one weight with two different sums is enough to block an orientation**. The program [`obstruction.cpp`](obstruction/obstruction.cpp) decides if there is one, with integers only. Then [`weights.py`](obstruction/weights.py) builds a weight for each blocked pair, in both orientations, and checks the two conditions and the two sums.

*A surprise.* Below 9,000, these weights have only two nonzero values in 532 cases out of 546. So the obstruction is nearly always a count of the passages on **one marked edge**. For 943, see [the Lean proof](../lean/README.md).

## 4. The results

A group of twins is **not connected** if it falls into several pieces when we keep only the pairs that are not blocked.

| Determinant | Groups of twins | Not connected |
| --- | --- | --- |
| below 900 | 223 | **0** |
| 900 to 4,999 | 3,703 | **77** |
| 5,000 to 19,999 | 28,046 | **851** |

- Below 900 there is none. This agrees with the check of Lawrence and Rosenstein.
- From 900 to 4,999, our earlier search for moves could not explain 80 groups. The 77 are among them.

So, if the programs and the census are correct, Conjecture 7.13 fails for at least **928 groups** below 20,000. The smallest is 943, the only one that is completely checked by Lean. [Note E](FINER.md) adds 37 groups.

## 5. The checks

- **True moves.** 40,000 random moves, 20,000 of each type, made only from the rules of the paper: the test blocks none of them.
- **Constructions.** 27,405 pairs have an explicit construction without a flip: none is blocked.
- **A second program**, with another method: 150 cases out of 150 agree.
- **To reproduce:** `cd obstruction && sh run.sh`, about two minutes. It stops at the first difference.

**What this depends on.** The equality of the polynomials is checked exactly. A group could only be connected by a twin that is missing from the census: two independent programs find the same list.

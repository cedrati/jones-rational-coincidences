# Note E. A finer test, and the 80 groups below 5,000

*[Longer version, in French](FINER.fr.md)* · *Olivier Cedrati and Claude (Anthropic), 27 December 2026.*

**Status.** The main theorem is checked by Lean. The lists come from an exact computation, and they also use [note C](OBSTRUCTION.md) and the [census](CONJECTURE.md#4-the-census-exact-rules). Read by AI only.

## 1. The idea

The test of note C replaces the group $G_\kappa$, which is hard to describe, by the larger group $\Gamma_t$. So it forgets a part of the polynomial. We can keep more: give to the variable $u$ a value $u_0$ in a small finite field. The elements $x$ of $\Gamma_t$ for which the matrices of $x$ and of $T^txT^{-t}$ are still conjugate by $D$, after this substitution, form a smaller group $\Gamma'$. It still contains $G_\kappa$.

> **Theorem E1** (`Linked.sameSmall`). The obstruction of note C is still valid with $\Gamma'$ in place of $\Gamma_t$, for every value $u_0$.

## 2. The results

We use the field with 17 elements and $u_0=3$.

| | Test of note C | Finer test |
| --- | --- | --- |
| Blocked pairs, out of 32,793 | 1,015 | **1,052** |
| Groups not connected, below 900 | 0 | 0 |
| Groups not connected, 900 to 4,999 | 77 | **80** |
| Groups not connected, 5,000 to 19,999 | 851 | **885** |

**Below 5,000, the table is complete.** There are 3,926 groups of twins. For 3,846 of them, a search found moves of Lawrence and Rosenstein that connect the group. The other 80 are exactly those that the finer test blocks. These two computations are independent: one looks for moves, the other shows that there are none.

In total, Conjecture 7.13 would fail for at least **965 groups** below 20,000. Above 5,000 this is only a lower bound.

*A regularity without explanation:* the 37 new pairs all have a determinant divisible by 27.

## 3. The checks

- A second program, written separately, agrees on the 37 new pairs and on 10 control pairs.
- 40,000 true moves, tested at another point: none is blocked.
- `cd finer && sh run_finer.sh` reproduces the 37 pairs, the pairs below 5,000 and the true moves.

## 4. An error, and its correction

Our first computation used the field with 13 elements and $u_0=2$. ChatGPT noticed that the representation degenerates there, so our proof failed. The property that we claimed is even false at that point: for the pair 2295, 16 elements out of 300 taken at random contradict it. The new proof does not need this property, and Lean checked it, for degenerate points too. All the 37 pairs were also computed again at a regular point, with the same result.

## 5. What this does not say

- The test does not find a third move.
- "Not blocked" does not mean "connected by moves".
- The explicit weights of note C were not built for these 37 pairs.

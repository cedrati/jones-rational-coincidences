# Two knots that the two moves do not explain

*[Version française](README.fr.md)*

**In one sentence.** In 2021, Ruth Lawrence and Ori Rosenstein conjectured that two moves explain every case where two rational knots have the same Jones polynomial. We give two knots for which this is false.

<p align="center"><img src="figures/knots.svg" alt="Drawings of the rational knots 943/173 and 943/196, with 18 crossings each, and their common Jones polynomial" width="860"></p>

| | |
| --- | --- |
| **Result** | A counterexample to Conjecture 7.13 of [*Jones rational coincidences*](https://arxiv.org/abs/2105.13897) (arXiv, version 1) |
| **Proof** | [**Checked by Lean**](lean/README.md), against both moves and for chains of any length. Also [written, step by step](PROOF.md) |
| **Not only one pair** | Below 5,000, [80 groups of knots](twins/FINER.md) escape the two moves (a computation, on top of theorems checked by Lean) |
| **A second result** | [One direction of a conjecture of 2025](denominators/README.md) on the denominators of q-deformed fractions, also **checked by Lean** |
| **New: a third result** | [A knot and a fraction with the same polynomial](golden/README.md), whenever $a^2+a\equiv1 \pmod s$, the equation of the golden ratio. Proved, with its converse, and **checked by Lean** |
| **Reviews** | By AI only: [who checked what](REVIEWS.md). **No human has reviewed it yet** |
| **Not checked by Lean** | Two theorems that we quote: the formula of the paper for the Jones polynomial, and Schubert's theorem |
| **Not read** | The journal version of the paper, and the thesis that it cites, could state the conjecture in another way |

## The question

**A knot** is a closed loop of string. To tell knots apart, mathematicians compute quantities that do not change when we move the string. The **Jones polynomial** (1984) is a famous one. It is like a fingerprint. But sometimes two different knots have the same fingerprint.

**Rational knots** are the simplest large family. Each one comes from a fraction, such as 943/173. The fraction tells how to twist the strands: in the picture, 943/173 gives 5 twists, then 2, then 4, then 1, 1, 2 and 3.

When do two rational knots have the same Jones polynomial? Lawrence and Rosenstein found two moves that change the knot and keep the polynomial.

<p align="center"><img src="figures/moves.svg" alt="Move 1 puts the pieces in the opposite order. Move 2 replaces a sequence n by n star in every block" width="860"></p>

They checked that these moves explain all the cases below determinant 900 (the determinant is the top number of the fraction). They conjectured that it is always so. **The first pair that escapes, in our search, is just above: 943.**

## Why no move works

<p align="center"><img src="figures/plan.svg" alt="Plan of the proof: a single move would be needed; move 1 is excluded by a parity, move 2 by the absence of a small knot" width="860"></p>

The key is a game that anyone can play by hand. Write each knot as a list of numbers: 6, 2, 6, 3, 2, 4 for the first one, and 5, 6, 2, 2, 4, 4 for the second one. Each number is a run of steps to the right on a ruler with 23 positions. Between two runs, a fixed rule tells where to start again. Two of the steps are marked. Count how often you use them.

<p align="center"><img src="figures/parity.svg" alt="The walks of the two knots on 23 positions. The first uses marked steps once, the second twice" width="860"></p>

This is the argument of the [written proof](PROOF.md), for move 1. The Lean proof uses a similar count, on two larger graphs, that no move of the two types can change.

If move 1 joined the two knots, the two lists would be made of the same pieces, in opposite orders, and each piece would be a closed walk. Then the two counts would be both odd or both even. They are not. The [proof](PROOF.md) explains each word of this argument, and excludes move 2 in another way.

## Check it yourself

```bash
python3 programs/certificate.py      # the parities; no library needed, 3 seconds
python3 programs/check_knots.py      # the two knots, and move 2; needs sympy
```

| File | What it does |
| --- | --- |
| [`PROOF.md`](PROOF.md) | The proof, in four steps |
| [`programs/`](programs/README.md) | Exact checks, and their output |
| [`lean/`](lean/README.md) | The counterexample, and the note on denominators, checked by Lean |
| [`twins/`](twins/README.md) | Five notes: what could replace the two moves, and which knots escape them |
| [`denominators/`](denominators/README.md) | The note on q-deformed fractions, and its checks |
| [`census/`](census/README.md) | All the coincidences up to determinant 20,000 (a computation, not a proof) |
| [`REVIEWS.md`](REVIEWS.md) | What was checked, by whom, and what was corrected |

## What could replace the two moves?

We went on, and wrote [five notes](twins/README.md). Their status is different. The main points:

- **A theorem.** If the knots $p/q$ and $p/q'$ have the same Jones polynomial, then $p$ divides $(q'-q)(qq'-1)$. So when $p$ is prime, two different rational knots never have the same polynomial. [Read note A](twins/THEOREM.md). We do not claim that it is new.
- **A conjecture.** All the cases would come from one brick (a piece and the same piece read backwards) and two moves: *join* two pieces, and *flip* one of the two knots. This works for 32,792 pairs out of 32,793 below 20,000. One pair is open: 13671/2180 and 13671/3575. [Read note B](twins/CONJECTURE.md).
- **How many pairs escape?** The same kind of obstruction can be computed for every pair. Below 5,000, there are 3,926 groups of knots with the same polynomial. The two moves explain 3,846 of them, and 80 escape. Below 20,000, at least 965 escape. [Read note C](twins/OBSTRUCTION.md) and [note E](twins/FINER.md).

<p align="center"><img src="figures/factors.svg" alt="A prime number is one block and goes into one factor: the knots are the same. 943 is 23 times 41: 23 divides 196 minus 173, and 41 divides 173 times 196 minus 1, so two different knots are possible" width="860"></p>

## The same idea for another conjecture

The Jones polynomials of rational knots belong to a larger family: the polynomials of **q-deformed fractions**, introduced by Morier-Genoud and Ovsienko. Each fraction $a/p$ gets a polynomial as denominator. In 2025, five authors [conjectured](https://arxiv.org/abs/2403.08446) when two of these denominators are equal, for a prime $p$. They proved one direction. We prove the other one, by looking at the slope of the polynomial at $q=1$.

<p align="center"><img src="figures/slope.svg" alt="The polynomial of 2/7: height 7 and slope 15 at q = 1. Twice the slope is 30, with remainder 2 modulo 7. The inverse of 2 is 4, and 4 minus 2 is also 2" width="860"></p>

<p align="center"><img src="figures/chain.svg" alt="Same polynomial, same slope, same remainder; so p divides a product of two factors, and a prime number divides one of them" width="860"></p>

The proof is short, and Lean checks it from the published definition. The formula for the slope was already known (J. Lasker). We found no earlier proof of the conjecture, in a limited search. [Read the note](denominators/README.md).

## A knot and a fraction with the same polynomial

The two families above are usually compared with themselves: knots with knots, fractions with fractions. Here they meet. When $a^2+a\equiv1 \pmod s$, the Jones polynomial of the knot $s/q$, $q=-a$, **is** the quantum denominator of the fraction $(a-1)/s$, up to a power of $u$ (both up to the usual unit and change of variable). The condition says that $a$ behaves like $1/\varphi$, the inverse of the golden ratio, modulo $s$. The first case, $s=5$, is the figure-eight knot and the fraction $1/5$.

<p align="center"><img src="figures/golden.svg" alt="A 2 by 2 matrix: the Jones polynomial of the knot sits on the diagonal, the quantum denominator of a fraction on the anti-diagonal. When a squared plus a is 1 modulo s, they agree. Example s = 11, a = 3: the coefficients 1 2 2 2 2 1 1 are the same on both sides." width="860"></p>

Why: the condition makes the matrix of the fraction a "golden" matrix, and the representation keeps a hermitian form (Squier, 1984) that moves the polynomial from the diagonal to the anti-diagonal. The converse holds too: if the two polynomials agree up to $\pm u^k$, then $a^2+a\equiv1$. Both are **checked by Lean**. The ingredients are classical; we did not find the statement itself, in a limited search, and do not claim that it is new. [Read the note](golden/README.md). Five more infinite families of the same form are also proved and checked by Lean; in them, a small torus link appears as a remainder ([§6 of the note](golden/README.md#6-more-families-with-a-knot-as-remainder)). And the golden theorem is the simplest case of an identity true for every fraction, also checked by Lean ([§7](golden/README.md#7-one-identity-for-every-fraction-and-the-golden-case-inside-it)).

## What this does not say

- The two moves are correct theorems. Only the claim that they are *enough* is false.
- The two knots come from a third move, but this move is not ours: it follows from a lemma in the same paper (Lemma 6.3). The two published moves do not use all the cases of this lemma.
- We do not know a proved complete list of moves. Note B gives only a conjecture.
- We found no earlier counterexample in a limited search. This is not a proof that there is none.

## Cite and reuse

**Keywords:** knot theory · Jones polynomial · rational knots · two-bridge knots · continued fractions · q-deformed rationals · modular group · counterexample · Lean 4 · Mathlib · formal verification · AI-assisted research

By **Olivier Cedrati**, 2026, with Claude (Anthropic). See [`CITATION.cff`](CITATION.cff). Code and Lean proof: [Apache 2.0](LICENSE). Text, figures and data: [CC BY 4.0](LICENSE-TEXT.md).

The question came from [Homometry](https://github.com/cedrati/Homometry), a study of different sets with the same distances: the same kind of question, for points on a line. Other projects on the same question, two different objects with the same fingerprint: [Cedra](https://github.com/cedrati/cedra) (quasicrystals with the same diffraction) and [Ableton Studio MCP](https://github.com/cedrati/ableton-studio-mcp) (the Cedra rotations, in music).

**Research in progress:** the notes that followed, on composite numbers, are in [`research/`](research/README.md). They are a work in progress, not reviewed. Among them: two different rational knots with the same Jones polynomial have lens spaces with the same homotopy type but not the same shape (proved on paper, with a lemma checked by Lean), and almost all coincidences of q-deformed denominators come from three moves on continued fractions (computed).


**Found a mistake?** Please [open an issue](https://github.com/cedrati/jones-rational-coincidences/issues), in English or French.

**Contact:** Olivier Cedrati, [olivier@cedrati.fr](mailto:olivier@cedrati.fr)

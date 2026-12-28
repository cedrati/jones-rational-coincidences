# What Lean checks

Five results (the golden theorem comes with five more families and a general identity): the counterexample 943 (first part), [the denominators of q-deformed fractions](#the-denominators-of-q-deformed-fractions), [note A on twin knots](#note-a-twin-knots), [the golden theorem](#the-golden-theorem), and [an arithmetic lemma on lens spaces](#lens-spaces-work-in-progress) (work in progress).

# The counterexample

Lean 4.37.0 and Mathlib. No `sorry`, no `native_decide`, no added axiom. The output of the compilation, with `#print axioms`, is in [`compilation.log`](compilation.log).

## The statement

[`Counterexample.lean`](Counterexample.lean), theorem `counterexample`:

1. the sequence [6, 2, 6, 3, 2, 4] presents the knot 943/173, and [5, 6, 2, 2, 4, 4] presents 943/196;
2. they have the same polynomial `J`;
3. no sequence presents both knots: they are different;
4. **no chain of moves** of Theorems 7.10 and 6.8 leads from one knot to the other, in both directions, with chains and sequences of any length.

No list of knots is assumed. Lean proves that every sequence of the chain still presents 943/173.

## The idea

- **A constraint.** A move keeps the trace of a matrix. This gives an equation modulo 943 with only four solutions: our two knots, each written in two ways.
- **A counter.** Each knot walks on a graph where **one edge is marked**. Count $+1$ when the walk takes it in one direction, $-1$ in the other. No move can change this count.
- **Two different counts**, in the two orientations that must be examined:

| Orientation | Size of the graph | Count for 943/173 | Count for 943/196 |
| --- | --- | --- | --- |
| $t=-1/41$ | 1,722 | 0 | 1 |
| $t=-2/23$ | 552 | 1 | −1 |

## The files

| File | Content |
| --- | --- |
| [`Obstruction.lean`](Obstruction.lean) | The two moves on sequences, and Theorem 5 of [note B](../twins/CONJECTURE.md) |
| [`Orientations.lean`](Orientations.lean) | The four orientations, and the version for smaller groups |
| [`Criterion.lean`](Criterion.lean) | A weight on a graph gives an invariant; chains of moves |
| [`Pair943.lean`](Pair943.lean) | The two counts, and `no_chain_943` |
| [`Counterexample.lean`](Counterexample.lean) | The final statement, and two examples of the paper found again: Example 6.6 (move 1), and the first coincidence of its list, 49/22 and 49/36, up to mirror image (move 2) |
| [`Paper.lean`](Paper.lean) | The link with the formulas of the paper: `J` is exactly the matrix expression of Theorem 4.2, and the condition on the pieces is exactly Definition 7.7 |
| [`Parity.lean`](Parity.lean) | The first proof, by a parity, for move 1 only. `Orientations.lean` still uses one of its theorems |

## What Lean does not say

- That the matrix expression of Theorem 4.2 of the paper is the Jones polynomial of the knot, up to a unit. This is their theorem.
- When two fractions give the same knot. This is Schubert's theorem (Theorem 4.1 of the paper).
- That the type `Move` is a faithful reading of Theorems 7.10 and 6.8. Please check it: it is short, in `Criterion.lean`.
- Anything about the journal version of the paper, or the thesis, which we have not read.

## The denominators of q-deformed fractions

This is [another result](../denominators/README.md), independent of the counterexample.

| File | Content |
| --- | --- |
| [`Arithmetic.lean`](Arithmetic.lean) | The matrices, the slope at $q=1$ and the divisibility |
| [`Published.lean`](Published.lean) | The definition printed in arXiv:2403.08446, the proof that it gives exactly one polynomial for each rational, and the theorems `general`, `conjecture_1_2` and `prime_power` |
| [`Exact.lean`](Exact.lean) | The exact slope: `exact_slope` and `equal_den` (Theorem 5 and Corollary 6 of the note) |

Same axioms, no `sorry`. The output, the versions and the SHA-256 of the files are in [`compilation_denominators.log`](compilation_denominators.log). Lean does not say that `hj`, `Mneg`, `col` and `IsDen` are a faithful reading of the paper: please compare them. The "if" part of the conjecture is not in these files.

## Note A: twin knots

[`NoteA.lean`](NoteA.lean) proves Theorem 1 of [note A](../twins/THEOREM.md): if two continued fractions give $p/q$ and $p/q'$ with $p\neq0$, and their matrix expressions $J$ are equal up to $\pm u^k$, then $p$ divides $(q'-q)(qq'-1)$ (`theorem_1`, `divisibility`). It also proves the arithmetic part of corollaries 1 and 4. As above, that $J$ is the Jones polynomial is Theorem 4.2 of the paper, and Schubert's theorem is not in Lean.

## The golden theorem

[The golden note](../golden/README.md): if $`a^2+a\equiv1 \pmod s`$, the Jones polynomial of the knot $`s/(-a)`$ is the quantum denominator of $`(a-1)/s`$, up to a power of $`u`$ (exactly: $`J(\gamma_a)=u^{-1}\Sigma(\gamma_{a-1})`$); and conversely.

| File | Content |
| --- | --- |
| [`Presentation.lean`](Presentation.lean) | $\rho$ depends only on the matrix: a normal form for words in $S$ and $T$, and the presentation $S^4=1$, $(ST)^3=S^2$ of $\mathrm{SL}_2(\mathbb Z)$ (`rep_congr`, `exists_word`) |
| [`Doree.lean`](Doree.lean) | The quantum golden relation $K+Q=I$ and the vector identity |
| [`Twisted.lean`](Twisted.lean) | Every matrix $`\begin{pmatrix}a&b\cr c&a+1\end{pmatrix}`$ of determinant 1 is $`gU\bar g^{-1}`$ (Euclidean descent) |
| [`Mech.lean`](Mech.lean) | The identity $\mathrm{tr}(\rho(\gamma)Z)J(\gamma)=N_6\Sigma(\gamma\bar\gamma)$ for every word (§7 of the note): `univ_laurent`, `univ_laurent_top`; families F4 and F5: `F4_main`, `F5_main`. Output in [`compilation_Mech.log`](compilation_Mech.log) |
| [`F3.lean`](F3.lean) | Families F1, F2, F3, with the same form (§6 of the note): `F1_main`, `F2_main`, `F3_main`, and the vector identities `F1_vec`, `F2_vec`, `F3_vec`. Output in [`compilation_F3.log`](compilation_F3.log) |
| [`Golden.lean`](Golden.lean) | Bar, unitarity, `golden_T`, `golden_any`, `golden_converse`, examples $s=5$, $11$, and $7$ (impossible) |

Same axioms, no `sorry`, no `native_decide`. Output, versions and SHA-256 in [`compilation_golden.log`](compilation_golden.log). The mirror case of the converse is only computed.

## Lens spaces (work in progress)

[`Lens.lean`](Lens.lean) proves an arithmetic lemma used in [research/6-lens-spaces](../research/6-lens-spaces/REPORT.md): if $p$ is odd, $q$ is prime to $p$ and $p$ divides $(r-q)(qr-1)$, then $qr$ is a square modulo $p$ (`square_of_dvd`, `isSquare_zmod`, `square_of_trace`).

With Theorem 1 of [note A](../twins/THEOREM.md) and two classical classifications (Whitehead, Reidemeister–Brody), it gives: two different rational knots with the same Jones polynomial have double branched covers that are homotopy equivalent but not homeomorphic. **The lemma and Theorem 1 of note A are checked by Lean** (`NoteA.lean`). Whitehead and Reidemeister–Brody are not. Same axioms, no `sorry`; output in [`compilation_lens.log`](compilation_lens.log).

## To run it

In a project with Mathlib at the version given in [`lakefile.lean`](lakefile.lean):

```bash
cd lean && lake exe cache get && lake build
```

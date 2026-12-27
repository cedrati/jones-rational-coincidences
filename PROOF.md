# The proof

*Olivier Cedrati and Claude (Anthropic). 27 December 2026.*
*Status: written proof with exact computer checks. The parity argument of step 3 is checked by Lean. Reviewed by AI only ([details](REVIEWS.md)).*

*This is the first proof. A second proof, against both moves at the same time, is [completely checked by Lean](lean/README.md).*

> **Theorem.** The rational knots $K_{943/173}$ and $K_{943/196}$ are different, also up to mirror image. They have the same Jones polynomial. No sequence of moves of Theorems 7.10 and 6.8 of [Lawrence and Rosenstein](https://arxiv.org/abs/2105.13897) leads from one to the other. So Conjecture 7.13 of that paper is false.

We use the numbering of version 1 on arXiv. The two templates act on a whole sequence that presents the knot: this is how we read the conjecture.

<p align="center"><img src="figures/plan.svg" alt="Plan of the proof" width="800"></p>

**Contents.** [The tools](#the-tools) · [Step 1](#step-1-the-two-knots-are-alone): the two knots are alone · [Step 2](#step-2-what-move-1-would-need): what move 1 would need · [Step 3](#step-3-a-parity-excludes-move-1): a parity excludes move 1 · [Step 4](#step-4-move-2-is-excluded): move 2 is excluded · [Where the two knots come from](#where-the-two-knots-come-from)

## The tools

**From a sequence to a knot.** A sequence of integers $(n_k, \ldots, n_1)$ gives the fraction $n_k - 1/(n_{k-1} - 1/(\cdots - 1/n_1))$, and the fraction $p/q$ gives a knot $K_{p/q}$ when $p$ is odd. Many sequences give the same knot. By Schubert's theorem, $K_{p/q} = K_{p/q'}$ exactly when $q' \equiv q$ or $q' \equiv q^{-1}$ modulo $p$.

**From a sequence to a polynomial.** The paper uses the matrices

$$B_n = \begin{pmatrix} [n] & i u^{-n} \cr i u^{n} & 0 \end{pmatrix}, \qquad [n] = \frac{u^{n} - u^{-n}}{u - u^{-1}}, \qquad d = i(u^{-1} - u).$$

For the product $C$ of the matrices of a sequence, two numbers matter:

- $J(C) = (1\ d)\thinspace C\thinspace (1\ 0)^{T}$ is the Jones polynomial of the knot, up to sign and a power of $u$;
- $\alpha(C)$ is the upper left entry of $C$.

At $u = 1$, both give the numerator of the fraction, up to sign. We write $f'$ for $f$ with $u$ replaced by $1/u$, and we say "up to a unit" for "up to sign and a power of $u$".

**A better basis.** Write $B_n = L\thinspace \mathrm{diag}(u^{n}, u^{-n})\thinspace R$, with fixed matrices $L$ and $R$, and put $E = RL$. Then $E^{2} = -1$. To a sequence with product $C$ we attach $X = R\thinspace C\thinspace L$, a product $E Z_1 E Z_2 \cdots E$ where each $Z_i$ is diagonal. A computation gives exactly

$$X_{12} = \frac{\alpha}{id}, \qquad X_{21} = \frac{(d^{2} - 1)\thinspace\alpha'}{id}, \qquad X_{11} = \frac{J'}{id}, \qquad X_{22} = -\frac{J}{id}.$$

To join two sequences with a twist $n$ between them, multiply: $X\thinspace Z_n\thinspace Y$, with $Z_n = \mathrm{diag}(u^{n}, u^{-n})$.

**A shadow with integers.** We also attach to the sequence the word $S\thinspace T^{n_k} S \cdots S\thinspace T^{n_1} S$ in the group $\mathrm{PSL}_2(\mathbb{Z})$ of integer matrices of determinant 1, up to sign, with

$$S = \begin{pmatrix} 0 & -1 \cr 1 & 0 \end{pmatrix}, \qquad T = \begin{pmatrix} 1 & 1 \cr 0 & 1 \end{pmatrix}.$$

Its lower left entry is the numerator $p$, up to sign. The relations $S^{2} = (ST)^{3} = 1$ of this group also hold for the matrices $B_n$, up to sign. So $X$ depends, up to sign, only on the element of $\mathrm{PSL}_2(\mathbb{Z})$.

**Several sequences for one knot.** Two sequences for the same knot differ by twists at the two ends, which change $\alpha$ by a unit, and maybe by a reversal ($q$ becomes $q^{-1}$), which changes $\alpha$ into $\alpha'$.

## Step 1. The two knots are alone

Exact computations ([`check_knots.py`](programs/check_knots.py)) show:

- the two Jones polynomials are equal, and are not symmetric under $t \mapsto 1/t$, so mirror images do not enter;
- among all $q$ modulo 943, only 173, 196, 255 and 278 give this polynomial.

Since $173 \cdot 278 \equiv 196 \cdot 255 \equiv 1$ modulo 943, these four numbers make two knots. They are different, because 196 is neither 173 nor 278. The determinant can be read on the Jones polynomial. So no other rational knot has this polynomial. (A later theorem, [note A](twins/THEOREM.md), gives "at most two knots" without this search.)

The moves keep the Jones polynomial. So a sequence of moves that starts from one of the two knots stays in this pair. **If the two knots are joined by a sequence of moves, they are joined by a single move.**

(Equality up to a unit is enough everywhere: $V(1) = 1$ and $V'(1) = 0$ fix the unit.)

## Step 2. What move 1 would need

**The fingerprint of 943 = 23 × 41.** With $x = u^{2}$, and up to a unit,

$$\alpha_{173} = r\thinspace s, \qquad \alpha_{196} = r\thinspace s' \ \text{ or } \ r'\thinspace s,$$

where

$$r = x^{8} + 2x^{7} + 3x^{6} + 4x^{5} + 4x^{4} + 3x^{3} + 3x^{2} + 2x + 1,$$

$$s = x^{9} + 2x^{8} + 4x^{7} + 6x^{6} + 8x^{5} + 7x^{4} + 6x^{3} + 4x^{2} + 2x + 1.$$

Both are irreducible, $r(1) = 23$ and $s(1) = 41$. The four polynomials $r, r', s, s'$ are different up to units.

**The rule of move 1** (Theorem 7.10). The sequence is cut into pieces $n_0, n_1, \ldots, n_k$, with twists between them, and the pieces are put in the opposite order. A piece $n_i$ may be replaced by $n_i^{\ast}$ everywhere, which does not change $\alpha_i$ up to sign. The pieces must satisfy $n_0 \sim n_1 \sim \cdots \sim n_k$. The paper defines $\sim$ only for pieces with $\alpha \neq 0$ (Definition 7.7), and there it means that the ratio $\theta = \alpha_i/\alpha_i'$ is the same for all pieces.

<details>
<summary><b>What about pieces with α = 0?</b></summary>

Suppose that we allow them too, as long as **every two** pieces form a pivoting pair. This is what the proof of the template needs (Lemma 6.3(2), condition for all $j \neq l$). By Lemma 7.6, such a piece is $\pm B_0 B_n B_0$, and $B_a B_0 B_n B_0 B_b = B_{a+n+b}$: it only adds $n$ to the twists around it. At an end of the sequence, it is a twist at the end, which does not change the knot. So we can remove these pieces, one after the other, from both sides of the move. The pieces that remain have $\alpha \neq 0$ and form pivoting pairs, so they have the same ratio. If at most one piece remains, the two knots are the same.

It is not enough that each piece forms a pivoting pair with the next one. With a piece $\alpha = 0$ in the middle, the two others can have different ratios, but then the Jones polynomial changes in general. Example: $(1, 1, 0, 0, 0, 0, -4, -3)$ and its reversal by blocks give $3/2$ and $4/3$. So this is not a move of the paper. See [`zero_blocks.py`](programs/zero_blocks.py).

</details>

**The consequence.** Because the ratio is common, there is one diagonal matrix $D$ with $X_i = D^{-1} X_i^{T} D$ for all the pieces $X_i$. The twists satisfy this too. So the new word is $g_2 = D^{-1} g_1^{T} D$, and

$$\alpha(g_2) = \theta \thinspace \alpha(g_1)'.$$

With the two values of $\alpha$ above, $\theta$ must be, up to a unit, one of $r/r'$, $r'/r$, $s/s'$, $s'/s$. Take $\theta = r/r'$. Then $\alpha_i\thinspace r' = \alpha_i'\thinspace r$ up to a unit, and $r$, $r'$ have no common factor. So $r$ divides $\alpha_i$, by the lemma of Gauss. At $u = 1$, the numerator of piece number $i$ is a multiple of $r(1) = 23$. The other cases are the same, with 23 or 41.

> **Conclusion of step 2.** If move 1 joins the two knots, then the numerators of **all** the pieces are multiples of 23, or they are **all** multiples of 41.

The pieces can be as long as we want: there is no bound. So a search cannot finish the proof. We need an invariant.

## Step 3. A parity excludes move 1

**The walk.** Take $\ell = 23$ or $41$. A *state* is a pair $(c : d)$ of numbers modulo $\ell$, not both 0, up to a common factor. It is the lower row of a matrix. There are $\ell + 1$ states: $(1 : x)$ for $x = 0, \ldots, \ell - 1$, and one more, $(0 : 1)$, the *home*.

- The letter $T$ sends $(1 : x)$ to $(1 : x + 1)$: one step to the right. It keeps the home.
- The letter $S$ sends $(c : d)$ to $(d : -c)$. So it exchanges the home and $(1 : 0)$, and sends $(1 : x)$ to $(1 : -1/x)$ for the others.

A word starts at the home and moves along its letters. It comes back to the home exactly when the lower left entry of its matrix is a multiple of $\ell$. **By step 2, all the pieces are closed walks from the home**, for one of the two values of $\ell$.

**The marked steps.** We mark two steps of $T$ and count how many times a word uses them, modulo 2.

| $\ell$ | Marked steps, from $(1 : x)$ to $(1 : x + 1)$ |
| --- | --- |
| 23 | $x = 11$ and $x = 21$ |
| 41 | $x = 12$ and $x = 16$ |

**The parity depends only on the matrix.** From every state, the words $SS$ and $STSTST$ come back to this state, and use an even number of marked steps. This is a finite check: 24 states for 23, and 42 for 41. Since $\mathrm{PSL}_2(\mathbb{Z}) = \langle S, T \mid S^{2} = (ST)^{3} = 1 \rangle$, two words with the same matrix, up to sign, have the same parity from every state.

**The order does not matter.** For closed walks from the home, the parity of a product is the sum of the parities. The twist $T$ keeps the home and uses no marked step, so its parity is 0. This has two consequences:

- twists at the two ends do not matter, so each fraction $p/q$ has one parity;
- the same pieces and twists, in the opposite order, give the same parity.

So if move 1 joined the two knots, a fraction of the first one and a fraction of the second one would have the same parity. But here are the parities:

| | 943/173 | 943/278 | 943/196 | 943/255 |
| --- | --- | --- | --- | --- |
| Knot | first | first | second | second |
| Parity for 23 | **1** | **1** | 0 | 0 |
| Parity for 41 | 0 | 0 | **1** | **1** |

This is a contradiction, for 23 and for 41. **Move 1 is excluded.** ∎

<p align="center"><img src="figures/parity.svg" alt="The walks of 943/173 and 943/196 on 23 positions" width="800"></p>

*How to read the figure.* The first knot is the word of $(6, 2, 6, 3, 2, 4)$. The first $S$ goes from the home to position 0. Six steps lead to 6. The next $S$ sends 6 to $-1/6$, which is 19 modulo 23, because $6 \cdot 19 = 114 = 5 \cdot 23 - 1$. And so on. The last run leads to 0, and the last $S$ goes back home.

*Checks.* [`certificate.py`](programs/certificate.py) checks this step without any library. [Lean](lean/README.md) checks it too, with pieces of any size and any number.

## Step 4. Move 2 is excluded

**The rule of move 2** (Theorem 6.8). All the blocks are built from one sequence $n$. A block is $n$ or its reversal, then a number $m_j$, then $-n$ or its reversal. The move replaces $n$ by $n^{\ast}$ (reversed, with the signs changed) in every block.

Let $Q$ be the matrix $X$ of the sequence $n$. By the formulas above, $Q_{11}$ is $J_n'$ and $Q_{22}$ is $-J_n$, up to the factor $id$, where $J_n$ is the Jones polynomial of the knot given by $n$. The sequence $n^{\ast}$ gives $Q^{-1}$, up to sign. A direct computation with the four kinds of blocks shows two things:

- the new block is $V = D^{-1}\thinspace U\thinspace D$, with the same $D = \mathrm{diag}(1, J_n/J_n')$ for all the blocks;
- $J_n'$ divides $\alpha(U)$. More exactly, $\alpha(U) = \pm J_n'\thinspace(u^{\mp m} a - u^{\pm m} b)/(id)$, where $a$ and $b$ are $\pm\alpha_n$ or $\pm\alpha_n'$. The bracket is 0 at $u = \pm 1$, so the quotient is a Laurent polynomial.

Both properties pass to the whole sequence, twists included. So $J_n'$ divides $\alpha(g_1)$, and $\alpha(g_2) = \alpha(g_1)\thinspace J_n/J_n'$, up to a unit. By step 2, $\alpha(g_1)$ has only two irreducible factors. So there are three cases.

| $J_n'$ is, up to a unit | Then | Why it is impossible |
| --- | --- | --- |
| 1 | $\alpha(g_2) = \alpha(g_1)$ | the two values of $\alpha$ are different |
| the whole of $\alpha(g_1)$ | $\alpha(g_2) = \alpha(g_1)'$ | same reason, with the reversed sequence |
| one of the two factors | $n$ gives a knot of determinant 23 or 41 whose Jones polynomial is $r$, $r'$, $s$ or $s'$ | **no such knot exists** |

The last line is a finite check: there are 22 fractions with numerator 23 and 40 with numerator 41. **Move 2 is excluded.** ∎

With step 1, this proves the theorem.

## Where the two knots come from

The Key Lemma 6.3(1) of the paper says when the blocks $U_0, \ldots, U_k$ of a sequence can be replaced by other blocks $V_0, \ldots, V_k$. Take two blocks:

| | First knot | Second knot |
| --- | --- | --- |
| Block 0 | $U_0 = (6, 4)$ | $V_0 = (4, 6)$ |
| Block 1 | $U_1 = (2, 7, 3, 2, 4)$ | $V_1 = (2, 3, 2, 6, 5)$ |

Block 0 is reversed. Block 1 is replaced by another sequence with the same Jones polynomial: $U_1$ and $V_1$ are themselves a coincidence, with determinant 207. The two hypotheses of the lemma hold exactly ([`key_lemma.py`](programs/key_lemma.py)). So for **every** integer $d$, the sequences $(U_0, d, U_1)$ and $(V_0, d, V_1)$ have the same Jones polynomial. The numerator is $\lvert 4761\thinspace d - 3818 \rvert$, which is odd exactly when $d$ is odd: then we have knots. For even $d$ we have links with two components.

For $d = 1$ we get $943/173$ and $943/255$, that is our two knots.

So the conjecture fails because the two templates do not use all the cases of the authors' own lemma. This section explains the example, but the proof does not need it. We do not know if the Key Lemma gives all the coincidences. [Note B](twins/CONJECTURE.md) proposes another description, as a conjecture.

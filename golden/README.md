# A knot and a fraction with the same polynomial: the golden family

*[Version française](README.fr.md)* · *Olivier Cedrati and Claude (Anthropic), 28 December 2026.*

**Status: a theorem, with a written proof, checked by Lean end to end, with its converse. Read by AI only, not yet by a specialist.** We did not find it in the literature, in a limited search: this does not prove that it is new.

## In plain words

A rational knot has a polynomial, its **Jones polynomial**. A fraction has another one, its **quantum denominator** (Morier-Genoud and Ovsienko). They are known to be linked through the numerator and denominator of the same fraction (§5). Here, they are **the same polynomial**, every time a simple condition holds: the condition of the golden ratio.

<p align="center"><img src="../figures/golden.svg" alt="A 2 by 2 matrix: the Jones polynomial of the knot sits on the diagonal, the quantum denominator of a fraction on the anti-diagonal. When a squared plus a is 1 modulo s, they agree. Example s = 11, a = 3: the coefficients 1 2 2 2 2 1 1 are the same on both sides." width="860"></p>

The golden ratio $\varphi=1.618\ldots$ satisfies $\varphi^2=\varphi+1$, so its inverse $x=1/\varphi$ satisfies $x^2+x=1$. Our condition $a^2+a\equiv1 \pmod s$ says that **$a$ plays the role of $1/\varphi$ modulo $s$**.

## 1. The setting

We use the notation of [the Lean files](../lean/README.md). [Note A](../twins/THEOREM.md) uses a conjugate form of the same representation.

- **The matrices.** $`\rho`$ sends the generators of $`\mathrm{SL}_2(\mathbb Z)`$ to $`\rho(S)=\begin{pmatrix}0&-1\cr 1&0\end{pmatrix}`$ and $`\rho(T)=\begin{pmatrix}u&1\cr 0&u^{-1}\end{pmatrix}`$, with entries in $`\mathbb Z[u,u^{-1}]`$.
- **The fraction $`a/s`$** gives the integer matrix $`\gamma_a=\begin{pmatrix}a&b\cr s&a^\ast\end{pmatrix}`$, where $`a^\ast`$ is the inverse of $`a`$ modulo $`s`$, taken between $`0`$ and $`s`$.
- **The Jones side.** $J(\gamma)=\mathrm{tr}\thinspace\rho(\gamma T)-u\thinspace\mathrm{tr}\thinspace\rho(\gamma)$. For $\gamma=\gamma_a$, this is the Jones polynomial of the rational knot $s/q$ with $q=-a$, up to a unit and a change of variable, by Theorem 4.2 of Lawrence and Rosenstein (the formula is matched in [`lean/Paper.lean`](../lean/Paper.lean)).
- **The fraction side.** $\Sigma(\gamma)$ is the lower left entry of $\rho(\gamma)$. For $\gamma=\gamma_a$, $\Sigma(\gamma_a)=u^{-N}S_{a/s}(u^2)$, where $S_{a/s}$ is the quantum denominator and $N$ its degree.

## 2. The theorem

> **Theorem.** Let $s\ge2$ and $0<a<s$ with $a^2+a\equiv1 \pmod s$. Then
> $$J(\gamma_a)=u^{-1}\thinspace\Sigma(\gamma_{a-1}).$$
> In words: the Jones polynomial of the knot $s/q$, $q=-a$, is the quantum denominator of the fraction $(a-1)/s$: exactly $J(\gamma_a)=u^{-1-N}S_{(a-1)/s}(u^2)$, with $N$ the degree of $S_{(a-1)/s}$.

> **Converse.** If $J(\gamma_a)=\pm u^k\thinspace\Sigma(\gamma_{a-1})$ for some sign and some integer $k$, then $a^2+a\equiv1 \pmod s$.

**Example, $s=5$, $a=2$.** The knot is the figure-eight knot. $J=u^3+u+u^{-1}+u^{-3}+u^{-5}$, and $\Sigma(\gamma_1)=u^4+u^2+1+u^{-2}+u^{-4}$, which is $1+q+q^2+q^3+q^4$, the quantum denominator of $1/5$.

**Example, $s=11$, $a=3$** (the figure). The coefficients are $1,2,2,2,2,1,1$ on both sides.

**Which $s$?** Those with a golden root modulo $s$: $5, 11, 19, 29, 31, 41, 55, 59, 61, 71, 79, 89, 95,\ldots$ These are exactly the $s$ whose prime factors are $\equiv\pm1 \pmod 5$, with at most one factor $5$: the numbers written $t^2+tr-r^2$ with $t,r$ coprime.

## 3. Why: the golden ratio, really

The proof has four steps. Steps 1 and 2 are classical facts.

1. **A golden matrix.** $`a^2+a\equiv1`$ means $`a^\ast\equiv a+1`$, so $`\gamma_a=\begin{pmatrix}a&b\cr s&a+1\end{pmatrix}`$. Composed with a reflection, this matrix satisfies $`x^2+x-1=0`$: its eigenvalues are $`1/\varphi`$ and $`-\varphi`$.
2. **Only one golden matrix, up to symmetry.** Every such matrix is $gU\bar g^{-1}$ with $U=ST$, where the bar is the conjugation by $\mathrm{diag}(1,-1)$. This is the Latimer–MacDuffee theorem, because the ring $\mathbb Z[\varphi]$ has class number 1 and a unit of norm $-1$; we prove it directly by a Euclidean descent.
3. **A quantum golden relation.** Two explicit matrices $K$ and $Q=\rho(U\bar U)$ satisfy $K+Q=I$. At $u=1$, this is $F+F^2=I$: the golden relation itself.
4. **Unitarity.** The representation preserves a hermitian form (Squier, 1984). This moves the polynomial from the diagonal to the anti-diagonal of the matrix. With the classical identity $\gamma_a\bar\gamma_a=-\gamma_{a-1}T^{-1}$, we get the vector identity
```math
\rho(\gamma_a)\begin{pmatrix}1\cr -\delta\end{pmatrix}=e_1+u^{-1}\rho(\gamma_{a-1})\thinspace e_1,\qquad \delta=u-u^{-1}.
```
Its second line is the theorem. Its first line gives a bonus on numerators.

**The converse** uses the argument of note A, with the bar $u\mapsto u^{-1}$ and no derivative. $\bar J-J$ is $\delta$ times the trace of $\gamma_a$, and $\bar\Sigma-\Sigma$ is $\delta$ times a polynomial equal to $(a-1)-(a-1)^\ast$ at $u=1$ (`Sig_bar`). Setting $u=1$ in the quotients gives $a+a^\ast\equiv(a-1)-(a-1)^\ast$ modulo $s$; multiplying by $a(a-1)$ gives $a^2+a\equiv1$. No normalisation is needed.

## 4. What is proved, and how

| Statement | Status |
| --- | --- |
| The theorem, for every $s$ and $a$, and for any word representing the matrices | **Checked by Lean**: `golden_T`, `golden_any` in [`lean/Golden.lean`](../lean/Golden.lean) |
| The converse, with a unit $\pm u^k$ | **Checked by Lean**: `golden_converse` |
| $\rho$ depends only on the matrix (presentation $S^4=1$, $(ST)^3=S^2$ of $`\mathrm{SL}_2(\mathbb Z)`$) | **Checked by Lean**: [`lean/Presentation.lean`](../lean/Presentation.lean) |
| The lemmas of steps 2 to 4 | **Checked by Lean**: [`lean/Doree.lean`](../lean/Doree.lean), [`lean/Twisted.lean`](../lean/Twisted.lean) |
| Examples $s=5$, $s=11$, and $s=7$, $a=3$ where the equality is impossible | **Checked by Lean** |
| $J$ is the Jones polynomial | Theorem 4.2 of Lawrence and Rosenstein; only the match of formulas is in Lean |
| The converse in the mirror case ($J\sim\Sigma'$) | **Computed** only |
| All 789 golden couples $(s,a)$ with $s<3000$ | **Computed** exactly (audit); the first program covered $s<1500$ and random $s$ up to $4\cdot10^6$ |
| Random $s$ up to about $10^{12}$ | **Computed** modulo the prime $2^{61}-1$ at random points, not exactly (audit) |

Axioms: `propext`, `Classical.choice`, `Quot.sound` only. Output and SHA-256 in [`lean/compilation_golden.log`](../lean/compilation_golden.log).

## 5. What was already known

- **The condition.** $a(a+1)\equiv1$ also means that the knots $s/a$ and $s/(a+1)$ are the same knot (Schubert). So $J_a=J_{a+1}$ is classical. What we did not find is the **crossed** equality: a Jones polynomial equal to the quantum denominator of another fraction.
- **The ingredients** are classical: Latimer–MacDuffee, Squier's unitarity of the Burau representation, and the formula $J=qR+(1-q)S$ (Morier-Genoud and Ovsienko, Prop. A.1, used by Kogiso et al. and Wakui), which writes the Jones polynomial with the numerator and denominator of the same fraction.
- **A remark, not a result.** For every $\gamma$, $J(\gamma)=\Sigma(\gamma U^{-1})-\Sigma(\gamma\bar U)$. It is close to Wakui's formula, and we do not claim it.
- **The literature search** (about twenty papers, see [research/8-golden](../research/8-golden/)) found neither the theorem nor its converse.

## 6. More families, with a knot as remainder

*Added on 28 December 2026. Status: **proved and checked by Lean**, except where stated. Read by AI only.*

The census below $s=3000$ has 777 pairs (knot, fraction) where a Jones polynomial coincides with a quantum denominator; 382 are not golden. Five infinite families are now proved, with the **same form** as the golden theorem: $J(\gamma_a)=u^{-1}\Sigma(\gamma_b)$, exactly.

| Family | $s$ | $a$ (knot side) | $b$ (fraction side) | Range |
| --- | --- | --- | --- | --- |
| F1 | $n^3+2n^2+n+1$ | $n^2+n+1$ | $n^2$ | $n\ge2$ |
| F2 | $n^3-2n^2+n-1$ | $n^2-2n$ | $n^2-n-1$ | $n\ge3$ |
| F3 | $p^2mn-1$, with $m=k+1$, $n=k+p+1$ | $n(pm-1)$ | $a+p$ | $p\ge2$, $k\ge1$ |
| F4 | $n^3x+n^3-n^2x^2+n^2x+2n^2-2nx^2-nx+n-x^2-x+1$ | $(n-x)(nx+n+x+2)$ | $a-n-1$ | $0\le x\le n-1$ |
| F5 | $q^5+4q^4+5q^3+4q^2+4q+1$ | $q^4+4q^3+4q^2+2q+3$ | $a+q+1$ | $q\ge2$ |

Examples: F1 with $n=2$ gives $s=19$, $a=7$, $b=4$; F3 with $p=3$, $k=1$ gives $s=89$, $a=25$, $b=28$; F4 with $n=3$, $x=1$ gives $s=65$, $a=18$, $b=14$; F5 with $q=2$ gives $s=161$, $a=71$, $b=74$. **F4 contains F1**: it is the case $x=n-1$.

**The remainder is a knot or a link.** In each case the proof gives a vector identity of the same shape as in §3,
```math
\rho(\gamma_a)\begin{pmatrix}1\cr -\delta\end{pmatrix}=\lambda\,e_1+u^{-1}\rho(\gamma_b)\thinspace e_1 .
```
For the golden family, $\lambda=1$. For the five families, $\lambda$ is, up to a power of $u$ and a mirror image, the Jones polynomial of the **torus link** $T(2,m)$ (the chain of $m$ half-twists between two strands), with $m=n+1$ (F1 and F4), $n-1$ (F2), $p$ (F3) and $q+1$ (F5). Since $T(2,1)$ is the trivial knot, the golden family and these five have the same shape: **an exact coincidence, with a torus knot or link as remainder**.

| Statement | Status |
| --- | --- |
| The vector identity, for all integer values of the parameters | **Checked by Lean**: `F3_vec`, `F1_vec`, `F2_vec` in [`lean/F3.lean`](../lean/F3.lean); `F4_vec`, `F5_vec` in [`lean/Mech.lean`](../lean/Mech.lean) |
| $J(\gamma_a)=u^{-1}\Sigma(\gamma_b)$, for any words representing the matrices | **Checked by Lean**: `F1_main` to `F5_main`, in the ranges of the table |
| $\lambda$ is the Jones polynomial of $T(2,m)$ | **Proved** by a one-line computation, not in Lean; **computed** in 38 cases for F3 |
| The families match the continued fractions $[p,k,1,k+p-1,1,p-1]\leftrightarrow[p,k+p+1,k,1,p-1]$ (F3), $[n,1,n,n]\leftrightarrow[n+2,n-1,n+1]$ (F1), $[n,n-2,1,n-2]\leftrightarrow[n-1,n+1,n-2]$ (F2), $[n,1,x,n-1-x,1,n]\leftrightarrow[n+1,n-1-x,1,x,n+1]$ (F4), $[q,q+1,1,q,q-1,q+2]\leftrightarrow[q,q+3,q-1,q,q+2]$ (F5) | **Computed** (sympy and numerically) |
| 330 instances of F3 (all with $s<20{,}000$, and random ones up to $s\approx4\cdot10^{10}$), with another word for each matrix | **Computed**, exactly |

Axioms: `propext`, `Classical.choice`, `Quot.sound` only. Output in [`lean/compilation_F3.log`](../lean/compilation_F3.log) and [`lean/compilation_Mech.log`](../lean/compilation_Mech.log). Working notes: [research/10-families](../research/10-families/REPORT.md) and [research/11-identity](../research/11-identity/REPORT.md).

**What this does not say.**
- **The proof is a computation, not an explanation.** It treats powers such as $u^p$ and $u^k$ as independent variables and checks an identity of rational functions. We did not find a mechanism like the golden relation $K+Q=I$ for these families, and the identity of §7 does not give them.
- **F3 does not contain the golden family.** They overlap only for $p=2$ ($s=31, 59, 95,\ldots$). For these $s$, both identities hold, with two different fractions on the right.
- **Most of the census is still unexplained.** Counted by polynomial instead of by pair, there are 767 classes below 3,000: 395 golden, 92 non-golden in F1 to F5, and 280 outside. Of these 280, 31 have a torus remainder and 249 do not (**computed**).
- **Novelty:** a light search only.

## 7. One identity for every fraction, and the golden case inside it

*Added on 28 December 2026. Status: **the identity is checked by Lean**; its consequences are written proofs. Read by AI only.*

The golden theorem is the simplest case of an identity that holds for **every** matrix $\gamma$ of $\mathrm{SL}_2(\mathbb Z)$, so for every fraction. Put
```math
Z=\begin{pmatrix}1&-\delta\cr -\delta&-1\end{pmatrix},\qquad N_6=\delta^2+1=u^2-1+u^{-2},\qquad P(\gamma)=\frac{\mathrm{tr}\,(\rho(\gamma)Z)}{N_6}.
```

> **Identity.** For every $\gamma$ in $\mathrm{SL}_2(\mathbb Z)$,
> $$P(\gamma)\thinspace J(\gamma)=\Sigma(\gamma\bar\gamma).$$

In words: **the Jones polynomial, times a simple factor $P$, is a quantum denominator**, that of $\gamma\bar\gamma$, up to a sign and a power of $u$. When $a^\ast=a$, that is $a^2\equiv1$, both sides are zero and the identity says nothing.

**Why.** $Z$ is the quantum version of the reflection $\mathrm{diag}(1,-1)$: unitarity gives $Z\rho(\gamma)Z^{-1}=\rho(\bar\gamma)$, and $Z^2=N_6I$. So $K=\rho(\gamma)Z$ satisfies $K^2=N_6\thinspace\rho(\gamma\bar\gamma)$ and $\det K=-N_6$. The rule of Cayley–Hamilton for 2 × 2 matrices, $K^2=\mathrm{tr}(K)K-\det(K)I$, applied to $e_1$, is the identity: the second coordinate of $Ke_1$ is $J(\gamma)$, because $Ze_1$ is the vector $(1,-\delta)$ of §3.

**What $P$ is.** A Laurent polynomial with integer coefficients, unchanged by $u\leftrightarrow u^{-1}$, with $P=a-a^\ast$ at $u=1$. (Symmetry: $\mathrm{tr}(\rho(\bar\gamma)Z)=\mathrm{tr}(Z\rho(\gamma))$. Integrality: $\mathrm{tr}(K)^2=N_6(\mathrm{tr}\thinspace\rho(\gamma\bar\gamma)-2)$, and $u^2N_6=u^4-u^2+1$ is irreducible.)

**The golden case is exactly $P=-1$.**
- If $P=-1$, then $a-a^\ast=-1$, so $a^2+a\equiv1$.
- Conversely, if $a^\ast=a+1$, step 2 of §3 gives $\gamma=gU\bar g^{-1}$; $P$ does not change under this operation, and $P(U)=-1$.
- Then the identity reads $J(\gamma_a)=-\Sigma(\gamma_a\bar\gamma_a)=u^{-1}\Sigma(\gamma_{a-1})$: this is the golden theorem again. The relation $K+Q=I$ of §3 is Cayley–Hamilton with $P=-1$.

| Statement | Status |
| --- | --- |
| $\mathrm{tr}(\rho(\gamma)Z)\thinspace J(\gamma)=N_6\thinspace\Sigma(\gamma\bar\gamma)$, for every word | **Checked by Lean**: `univ_laurent` in [`lean/Mech.lean`](../lean/Mech.lean) (and `univ_laurent_top` for the numerators) |
| $P$ is an integer Laurent polynomial, symmetric, equal to $a-a^\ast$ at $u=1$ | **Proved** on paper; **computed** in 148 cases |
| Golden if and only if $P=-1$ | **Proved** on paper, with step 2 of §3 (checked by Lean) |

**What was already known.** The matrix $Z$ and the extension of the quantum action to determinant $-1$ are in Jouteur [J], in another normalisation, with the symmetry of the traces in determinant $-1$ and the positivity of their coefficients, up to sign and a power of $q$. She also quantises the equation $x^2+x-1=0$. Jouteur, Paris-Romaskevich and Thomas [JPT] obtain the Jones polynomial of the same fraction with such a matrix. We did not find the identity itself in a light search; its proof is short, and we do not claim that it is new.

**A limit (proved on paper).** This identity alone gives a coincidence with the same $s$ only when $a-a^\ast=\pm1$ modulo $s$, that is, for the golden family and its mirror form. It does not give F1 to F5. Another idea is needed.

## 8. Open questions

- **One mechanism for the torus remainders?** We do not know a common reason for F1 to F5. A regularity is observed (**computed**, 2,062 exact pairs out of 2,062 below 3,000): when the remainder is the torus link $T(2,m)$ with $\lvert m\rvert\ge2$, then $s\equiv\pm1 \pmod m$. (That $m=\pm(a-b)$ is automatic: set $u=1$.)
- **The mirror converse**, and a version for links.

## References

- **[KMRWY]** T. Kogiso, K. Miyamoto, X. Ren, M. Wakui, K. Yanagawa, *Arithmetic on q-deformed rational numbers*, Arnold Math. J. 11(3), 2025. [arXiv:2403.08446](https://arxiv.org/abs/2403.08446)
- **[J]** P. Jouteur, *Symmetries of the q-deformed real projective line*, 2025. [arXiv:2503.02122](https://arxiv.org/abs/2503.02122)
- **[JPT]** P. Jouteur, O. Paris-Romaskevich, A. Thomas, *Nuancing the uniqueness of q-rationals*, 2026. [arXiv:2607.22308](https://arxiv.org/abs/2607.22308)
- **[LR]** R. Lawrence, O. Rosenstein, *Jones rational coincidences*, J. Knot Theory Ramifications 34(3), 2025. [arXiv:2105.13897](https://arxiv.org/abs/2105.13897)
- **[MO]** S. Morier-Genoud, V. Ovsienko, *q-deformed rationals and q-continued fractions*, 2020. [arXiv:1812.00170](https://arxiv.org/abs/1812.00170)
- **[S]** C. Squier, *The Burau representation is unitary*, Proc. AMS 90(2), 1984.
- **[W]** M. Wakui, [arXiv:2209.07724](https://arxiv.org/abs/2209.07724)

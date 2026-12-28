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
| $\rho$ depends only on the matrix (presentation $S^4=1$, $(ST)^3=S^2$ of $\mathrm{SL}_2(\mathbb Z)$) | **Checked by Lean**: [`lean/Presentation.lean`](../lean/Presentation.lean) |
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

## 6. Open questions

- **Other mixed coincidences.** Below $s=3000$, the census has 777 classes of coincidences between a Jones polynomial and a quantum denominator; 382 are not golden (classes, not couples $(s,a)$). 130 of them extend to one-parameter families; three are tested on long ranges (F1, F2, F3), and F3 contains a golden subfamily ($p=2$: $s=31, 59, 95,\ldots$). A general theorem may exist.
- **The mirror converse**, and a version for links.

## References

- **[KMRWY]** T. Kogiso, K. Miyamoto, X. Ren, M. Wakui, K. Yanagawa, *Arithmetic on q-deformed rational numbers*, Arnold Math. J. 11(3), 2025. [arXiv:2403.08446](https://arxiv.org/abs/2403.08446)
- **[LR]** R. Lawrence, O. Rosenstein, *Jones rational coincidences*, J. Knot Theory Ramifications 34(3), 2025. [arXiv:2105.13897](https://arxiv.org/abs/2105.13897)
- **[MO]** S. Morier-Genoud, V. Ovsienko, *q-deformed rationals and q-continued fractions*, 2020. [arXiv:1812.00170](https://arxiv.org/abs/1812.00170)
- **[S]** C. Squier, *The Burau representation is unitary*, Proc. AMS 90(2), 1984.
- **[W]** M. Wakui, [arXiv:2209.07724](https://arxiv.org/abs/2209.07724)

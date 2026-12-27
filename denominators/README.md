# When do two q-deformed fractions have the same denominator?

*[Version française](README.fr.md)* · *Olivier Cedrati and Claude (Anthropic), 27 December 2026.*

**Status: a theorem, with a written proof, and checked by Lean. Read by AI only.** It answers the open direction of a conjecture published in 2025. The main formula was already known. We found no earlier proof of the conjecture, in a limited search.

## In plain words

Mathematicians attach a polynomial $S(q)$ to each fraction. When $q=1$, it gives back the denominator. For $2/7$, it is $1+q+2q^2+2q^3+q^4$, and $1+1+2+2+1=7$.

Can two fractions with the same denominator have the same polynomial? Yes: $2/7$ and $3/7$ do. The conjecture says exactly when, if the denominator is a prime number.

The key is the **slope** of the polynomial at $q=1$. It remembers the fraction.

<p align="center"><img src="../figures/slope.svg" alt="The polynomial of 2/7: height 7 and slope 15 at q = 1. Twice the slope is 30, with remainder 2 modulo 7. The inverse of 2 is 4, and 4 minus 2 is also 2" width="860"></p>

So two equal polynomials have the same slope, and this leaves very few possibilities.

<p align="center"><img src="../figures/chain.svg" alt="Same polynomial, same slope, same remainder; so p divides a product of two factors, and a prime number divides one of them" width="860"></p>

## 1. The question

Morier-Genoud and Ovsienko [MO] attach to each rational $x$ a quotient of polynomials, with denominator $S_x(q)$. We use the definition of Kogiso, Miyamoto, Ren, Wakui and Yanagawa ([KMRWY], Section 2).

- **If $x>1$**, write $x=c_1-1/(c_2-1/(\cdots-1/c_l))$ with every $c_i\ge2$. There is only one way. Multiply the matrices

$$M(c)=\begin{pmatrix}1+q+\cdots+q^{c-1}&-q^{c-1} \cr 1&0\end{pmatrix}$$

  for $c=c_1,\dots,c_l$, in this order. The first column of the product contains the numerator $R_x$ (top) and the denominator $S_x$ (bottom).
- **For the other rationals**, $S_x=S_{x+n}$ for any integer $n$ with $x+n>1$. For $0<a/s<1$, we compute $S$ from $a/s+1$.

**Conjecture ([KMRWY], Conjecture 1.2).** Let $p$ be an odd prime, and $a,b$ integers prime to $p$. The polynomials of $a/p$ and $b/p$ are equal if and only if $ab\equiv-1$ or $a\equiv b$ modulo $p$.

The "if" part is a theorem of the same paper (Theorem 3.5). The "only if" part was left open.

## 2. The theorem

> **Theorem 1.** Let $s\ge1$, and let $a,b$ be prime to $s$. If $a/s$ and $b/s$ have the same polynomial $S$, then $s$ divides $(a-b)(ab+1)$.

> **Lemma 2.** Let $S$ be the polynomial of $a/s$. Then $2\thinspace S'(1)\equiv a^{-1}-a$ modulo $s$, where $a^{-1}$ is the inverse of $a$ modulo $s$.

*Proof of the lemma.* Let

$$Z=\begin{pmatrix}1&-1 \cr 1&0\end{pmatrix}.$$

1. At $q=1$, a direct computation gives $2M(c)'=(c-1)M(c)+M(c)Z-ZM(c)$.
2. If two matrices satisfy this relation with the integers $m$ and $n$ in place of $c-1$, their product satisfies it with $m+n$. This is the rule for the derivative of a product.
3. So the product $M$ of all the matrices satisfies $2M'=kM+MZ-ZM$, with $k$ an integer.
4. At $q=1$, $M$ has determinant 1. Its first column is $(a+ns,\thinspace s)$. Let $d$ be its lower right entry. Then $ad\equiv1$ modulo $s$.
5. The lower left entry of the relation is $2S'(1)=ks+s+d-(a+ns)$. Modulo $s$, this is $a^{-1}-a$. ∎

*Proof of the theorem.* Equal polynomials have equal slopes. So $a^{-1}-a\equiv b^{-1}-b$ modulo $s$. Multiply by $ab$: this gives $(a-b)(ab+1)\equiv0$. ∎

## 3. Prime denominators

> **Corollary 3.** The "only if" part of the conjecture is true.

*Proof.* A prime that divides $(a-b)(ab+1)$ divides one of the two factors. ∎

## 4. Some prime powers

> **Corollary 4.** Let $s=\ell^e$, with $\ell$ prime and $\ell\equiv3$ modulo 4. If $a/s$ and $b/s$ have the same polynomial, then $ab\equiv-1$ or $a\equiv b$ modulo $s$.

*Proof.* If $\ell$ divided both factors, then $a^2\equiv-1$ modulo $\ell$. This is impossible when $\ell\equiv3$ modulo 4. So $\ell^e$ divides one of the two factors. ∎

Theorem 3.5 of [KMRWY] gives the converse for every denominator. So the description is complete for these prime powers too.

## 5. Other denominators

The rule is necessary, not sufficient.

- **It allows more pairs.** [KMRWY] shows that $5/24$ and $11/24$ have the same polynomial. Here $(5-11)(5\cdot11+1)=-6\cdot56$: the factor 3 of 24 goes into the first number, and the factor 8 into the second.
- **It does not create them.** 8 divides $(1-3)(1\cdot3+1)=-8$, but $1/8$ and $3/8$ have different polynomials.

**Open questions.** Which pairs allowed by the rule really have the same polynomial, for a composite denominator? Lasker also computes the second derivative at $q=1$: does it give another condition? We have not studied it.

## 6. What is proved, and how

| Statement | Status |
| --- | --- |
| Lemma 2, Theorem 1, Corollaries 3 and 4 | Proved above, and checked by Lean |
| The definition of Section 1 gives exactly one polynomial for each rational | Checked by Lean |
| The "if" part of the conjecture | Theorem of [KMRWY]. We did not redo it in Lean |
| 48,517 fractions with $s<400$, and 10,655 pairs with $s<260$ | Computed ([`check.py`](check.py)). This is a check, not a proof |

- [`Arithmetic.lean`](../lean/Arithmetic.lean): the matrices, the slope and the divisibility.
- [`Published.lean`](../lean/Published.lean): the published definition, and the final statements `general`, `conjecture_1_2` and `prime_power`. A value printed in the paper, for $7/5$, is found again as a test.
- [`compilation_denominators.log`](../lean/compilation_denominators.log): versions, commands, and SHA-256 of the two files.

Lean checks the proofs. It cannot check that our definitions are those of the paper. Please compare them: `hj`, `Mneg`, `col` and `IsDen`, at the start of `Published.lean`.

## 7. What was already known

- **The slope.** Lemma 2 follows from the formulas of J. Lasker for the derivatives at $q=1$ ([L], Lemma 6.1 and Corollary 6.2). Our proof is direct, but the formula is not new.
- **The conjecture.** We looked for papers that cite [KMRWY] or [L]. We found no proof of the conjecture, and no use of the slope for it. The search was limited: this does not prove that there is none.

**The link with knots.** The same family of polynomials gives the Jones polynomials of rational knots. [Note A](../twins/THEOREM.md) proves a similar rule for them, with $ab-1$ in place of $ab+1$.

## References

- **[KMRWY]** T. Kogiso, K. Miyamoto, X. Ren, M. Wakui, K. Yanagawa, *Arithmetic on q-deformed rational numbers*, Arnold Mathematical Journal 11(3), 2025. [arXiv:2403.08446](https://arxiv.org/abs/2403.08446)
- **[L]** J. Lasker, *The first and second derivatives of the q-rationals*, Journal of Algebra 666, 2025. [arXiv:2309.10819](https://arxiv.org/abs/2309.10819)
- **[MO]** S. Morier-Genoud, V. Ovsienko, *q-deformed rationals and q-continued fractions*, 2020. [arXiv:1812.00170](https://arxiv.org/abs/1812.00170)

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

**Counting.** For a prime $p$, the polynomials of $1/p,\dots,(p-1)/p$ take exactly $(p+1)/2$ different values if $p\equiv1$ modulo 4, and $(p-1)/2$ if $p\equiv3$ modulo 4. [KMRWY] shows that this count is equivalent to the conjecture (their (2.12)). So it now holds. Example: 9 values for 17, 11 values for 23.

## 5. A stronger rule: the exact slope

Lemma 2 gives a remainder. In fact the slope is known exactly.

> **Theorem 5.** Let $0<a<s$, with $a$ prime to $s$. Let $N$ be the degree of the polynomial $S$ of $a/s$, and $a^\ast$ the inverse of $a$ modulo $s$, taken between 1 and $s-1$. Then $S$ has leading coefficient 1, and
> $$2\thinspace S'(1)=N\thinspace s+a^\ast-a.$$

> **Corollary 6.** If $a/s$ and $b/s$ have the same polynomial ($0<a,b<s$), then they have the same degree, and $a^\ast-a=b^\ast-b$ exactly, as integers.

*Example.* For $2/7$: $N=4$ and $a^\ast=4$, so $2S'(1)=28+4-2=30$, and indeed $S'(1)=15$.

*Proof of Theorem 5.* Write $x=a/s+1=c_1-1/(c_2-\cdots)$, and let $K$ be the list of the digits after the first one. Then $S$ is the numerator of the fraction given by $K$. Three facts, proved by induction on $K$:

1. this numerator has leading coefficient 1 and degree $N=\sum_{i\ge2}(c_i-1)$;
2. the relation of Lemma 2 holds with $k=N$;
3. at $q=1$, the product matrix of $K$ has entries between fixed bounds, so its lower left entry is $s-a$ and its upper right entry is $a^\ast-s$.

Put these together. ∎

**Corollary 6 is strictly stronger than Theorem 1.** For $s=72$, the fractions $47/72$ and $11/72$ satisfy Theorem 1 and have the same degree 12, but $a^\ast-a$ is $-24$ for one and $48$ for the other. Below $s=3000$, among the 932,679 pairs allowed by Theorem 1 (counted up to the known symmetries), Corollary 6 excludes 890,755, that is 95.5 % (computed).

## 6. Other denominators

The rule is necessary, not sufficient.

- **It allows more pairs.** [KMRWY] shows that $5/24$ and $11/24$ have the same polynomial. Here $(5-11)(5\cdot11+1)=-6\cdot56$: the factor 3 of 24 goes into the first number, and the factor 8 into the second.
- **It does not create them.** 8 divides $(1-3)(1\cdot3+1)=-8$, but $1/8$ and $3/8$ have different polynomials.

**Observations (computed, not proved).**

- **Derivatives.** Below $s=12000$, two polynomials are equal exactly when they have the same degree and the same first four derivatives at $q=1$, in a suitable form. Three are not enough: $1115/3196$ and $1251/3196$ have the same degree and the same first three derivatives, but different polynomials.
- **Congruence laws.** Below $s=12000$, with $q$ prime: $3q$ has coincidences that the conjecture does not predict exactly when $q\equiv\pm1$ modulo 9; $5q$ exactly when $q\equiv\pm1$ modulo 25; $4q$ exactly when $q\equiv\pm1$ modulo 16, except $q=17$. No power of 2 has such coincidences.

**Open questions.** A complete rule for composite denominators. A proof of these laws.

## 7. What is proved, and how

| Statement | Status |
| --- | --- |
| Lemma 2, Theorem 1, Corollaries 3 and 4, Theorem 5, Corollary 6 | Proved above, and checked by Lean |
| The counting in Section 4 | Follows from Corollary 3 and [KMRWY]. Checked for all primes below 2000 |
| The definition of Section 1 gives exactly one polynomial for each rational | Checked by Lean |
| The "if" part of the conjecture | Theorem of [KMRWY]. We did not redo it in Lean |
| 48,517 fractions with $s<400$, and 10,655 pairs with $s<260$; Theorem 5 on the same 48,517 fractions | Computed ([`check.py`](check.py)). This is a check, not a proof |

- [`Arithmetic.lean`](../lean/Arithmetic.lean): the matrices, the slope and the divisibility.
- [`Published.lean`](../lean/Published.lean): the published definition, and the final statements `general`, `conjecture_1_2` and `prime_power`. A value printed in the paper, for $7/5$, is found again as a test.
- [`Exact.lean`](../lean/Exact.lean): Theorem 5 (`exact_slope`) and Corollary 6 (`equal_den`).
- [`compilation_denominators.log`](../lean/compilation_denominators.log): versions, commands, and SHA-256 of the three files.

Lean checks the proofs. It cannot check that our definitions are those of the paper. Please compare them: `hj`, `Mneg`, `col` and `IsDen`, at the start of `Published.lean`.

## 8. What was already known

- **The slope.** Theorem 5 is, up to conventions, Lemma 6.1 of J. Lasker [L], in the arXiv version. There it is stated for the numerator. Read for the denominator, with the depth equal to our degree $N$, it is exactly Theorem 5. So the formula is not new. Our contribution is a direct proof, checked by Lean, and its use for the conjecture. We could not reconcile Corollary 6.2 of [L] with our computations: for $1/3$ it gives $3/2$, while $S'(1)=3$. We did not read the journal version, which may differ.
- **The conjecture.** We looked for papers that cite [KMRWY] or [L]. We found no proof of the conjecture, and no use of the slope for it. The search was limited: this does not prove that there is none.

**The link with knots.** The same family of polynomials gives the Jones polynomials of rational knots. [Note A](../twins/THEOREM.md) proves a similar rule for them, with $ab-1$ in place of $ab+1$.

## References

- **[KMRWY]** T. Kogiso, K. Miyamoto, X. Ren, M. Wakui, K. Yanagawa, *Arithmetic on q-deformed rational numbers*, Arnold Mathematical Journal 11(3), 2025. [arXiv:2403.08446](https://arxiv.org/abs/2403.08446)
- **[L]** J. Lasker, *The first and second derivatives of the q-rationals*, Journal of Algebra 666, 2025. [arXiv:2309.10819](https://arxiv.org/abs/2309.10819)
- **[MO]** S. Morier-Genoud, V. Ovsienko, *q-deformed rationals and q-continued fractions*, 2020. [arXiv:1812.00170](https://arxiv.org/abs/1812.00170)

# Note B. One brick and two moves: a conjecture on twin rational knots

*[Version française](CONJECTURE.fr.md)* · *Olivier Cedrati and Claude (Anthropic), 27 December 2026.*

**Status: a conjecture, supported by computations. Only the statements called "lemma" or "theorem" are proved. Read by AI only.** The notation is that of [note A](THEOREM.md).

Lawrence and Rosenstein ([arXiv:2105.13897](https://arxiv.org/abs/2105.13897), Conjecture 7.13) proposed two moves to obtain all twins. The pair 943/173 and 943/196 shows that [they are not enough](../PROOF.md). Here is what could replace them.

## 1. Compatible pairs

A **compatible pair** of ratio $`\kappa\in K`$, $`\kappa\ne0`$, is a pair $`(x,y)`$ of elements of $`\mathrm{SL}_2(\mathbb Z)`$, up to sign, with

$$\rho(y)=\pm D^{-1}\rho(x)D,\qquad D=\begin{pmatrix}1&0 \cr 0&\kappa\end{pmatrix}.$$

> **Lemma 2.** Let $x,y$ have nonzero lower left entries. The pair $(x,y)$ is compatible if and only if $\rho(x)$ and $\rho(y)$ have the same diagonal, up to sign. In this case $\kappa\kappa'=1$.

*Proof.* We work in the field $K=\mathbb Q(u)$. Conjugation by $D$ does not change the diagonal: this is one direction. For the other, change the sign of $y$ if needed, and write

$$\rho(x)=\begin{pmatrix}a&b_x \cr Nb_x'&a'\end{pmatrix},\qquad\rho(y)=\begin{pmatrix}a&b_y \cr Nb_y'&a'\end{pmatrix}.$$

- **The entry $b_x$ is not zero, so the quotient makes sense.** If $b_x=0$, then $aa'=1$. Both $J(x)=-\delta a'$ and $J(x)'=\delta a$ are Laurent polynomials, by (B), and their product is $-\delta^2$, which has a double zero at $u=1$. The exchange of $u$ and $u^{-1}$ keeps the order of the zero at $u=1$. So each of the two has a simple zero there, and $J(x)$ is zero at $u=1$. This is impossible, because its value there is the lower left entry of $x$. In the same way $b_y\ne0$.
- **The ratio.** The determinants are 1, so $Nb_xb_x'=aa'-1=Nb_yb_y'$. Since $N\ne0$ in $K$, we get $b_xb_x'=b_yb_y'$. Put $\kappa=b_y/b_x$. The prime sign is a field automorphism, so $\kappa'=b_y'/b_x'=b_x/b_y=\kappa^{-1}$.
- **Conclusion.** The matrix $D^{-1}\rho(x)D$ has the same diagonal as $\rho(x)$, the upper right entry $\kappa b_x=b_y$, and the lower left entry $\kappa^{-1}Nb_x'=N\kappa'b_x'=Nb_y'$. It is $\rho(y)$. ∎

With steps 1 to 3 of note A, two rational knots have the same Jones polynomial exactly when their matrices form a compatible pair, after an adjustment of $h$ into $hT^k$.

## 2. The brick and the two moves

The operation $\tau$ exchanges the two diagonal entries:

$$\begin{pmatrix}a&b \cr c&d\end{pmatrix}^\tau=\begin{pmatrix}d&b \cr c&a\end{pmatrix}.$$

It fixes $S$ and $T$ and reverses products: $(xy)^\tau=y^\tau x^\tau$. So it reads the word backwards. Also, $\rho(x^\tau)$ has the same diagonal as $\rho(x)$. Indeed, there is a map on matrices that reverses products and fixes $\rho(S)$ and $\rho(T)$: transpose, then conjugate by a diagonal matrix. It sends $\rho(x)$ to $\rho(x^\tau)$ and keeps the diagonal.

- **The brick**: $(x,x^\tau)$. We always allow powers of $T$ on the left and on the right, as long as the pair stays compatible. The pair $(T,T)$ is a special case.
- **Join**: from $(x_1,y_1)$ and $(x_2,y_2)$ with the *same* ratio $\kappa$, go to $(x_1x_2,\thinspace y_1y_2)$.
- **Flip**: from $(x,y)$, go to $(x,y^\tau)$. In general the ratio changes, and this allows new joins.

These moves give only compatible pairs: the same conjugation for "join", and Lemma 2 for "flip".

> **Conjecture.** Every pair of twin rational knots is obtained from the brick by a finite number of joins and flips.

**Example.** For 1457/222 and 1457/253: join the bricks 52/9 and 13/2, flip, then join with the brick 658/559.

The pieces can be **larger than the final knot**. So we know no bound for the search: not finding a construction does not refute the conjecture.

## 3. Why the flip is needed

Let $`G=\mathrm{SL}_2(\mathbb Z)`$. Fix $`\kappa`$ with $`\kappa\kappa'=1`$. Let $`G_\kappa`$ be the set of $`x\in G`$ for which there is $`\varphi(x)\in G`$ with $`\rho(\varphi(x))=D^{-1}\rho(x)D`$.

**The map $\varphi$ is well defined.** If $\rho(z)=1$, then $J(z)=-\delta$ is zero at $u=1$. So $z=\pm T^k$ by (B), and then $z=1$ by looking at $\rho$. So $\rho$ is injective, $\varphi(x)$ is unique, $G_\kappa$ is a group and $\varphi$ respects products. Since $\rho(T)$ is diagonal, $\varphi(T)=T$.

> **Lemma 3.** There is a rational number $t$ such that $\varphi(x)=T^txT^{-t}$ for all $x\in G_\kappa$. Here $T^t$ is the matrix with rows $(1,t)$ and $(0,1)$.

*Proof.*

**Step 1, one element.** Conjugation keeps the trace of $\rho(x)$. By (A), $\varphi(x)$ and $x$ have the same trace. The same is true for $xT$, because $\varphi(xT)=\varphi(x)T$. Since $\mathrm{tr}(xT)-\mathrm{tr}(x)=c$, the entry $c$ is kept. Let $x$ have rows $(a,b)$ and $(c,d)$, with $c\ne0$, and write the upper left entry of $\varphi(x)$ as $a+tc$. This defines a rational number $t=t_x$. The trace gives $d-tc$ in the lower right corner, and the determinant gives the last entry. On the other hand,

$$T^txT^{-t}=\begin{pmatrix}a+tc&\ast \cr c&d-tc\end{pmatrix}$$

has the same determinant. So it is $\varphi(x)$.

**Step 2, the same $`t`$ for all.** For $`i=1,2`$ let $`x_i`$ have rows $`(a_i,b_i)`$ and $`(c_i,d_i)`$, with $`c_i\ne0`$, and put $`t_i=t_{x_i}`$. Let $`E`$ be the matrix with rows $`(0,1)`$ and $`(0,0)`$, so that $`T^n=1+nE`$. Then

$$\mathrm{tr}(x_1T^nx_2)=\mathrm{tr}(x_1x_2)+n\thinspace\mathrm{tr}(Ex_2x_1).$$

The trace of $EM$ is the lower left entry of $M$, and that of $x_2x_1$ is $c_2a_1+d_2c_1$. So

$$\mathrm{tr}(x_1T^nx_2)=\mathrm{tr}(x_1x_2)+n\thinspace(c_2a_1+d_2c_1).$$

For $\varphi(x_1)$ and $\varphi(x_2)$, replace $a_1$ by $a_1+t_1c_1$ and $d_2$ by $d_2-t_2c_2$. The coefficient of $n$ becomes

$$c_2(a_1+t_1c_1)+(d_2-t_2c_2)c_1=(c_2a_1+d_2c_1)+(t_1-t_2)\thinspace c_1c_2.$$

But $\varphi(x_1)T^n\varphi(x_2)=\varphi(x_1T^nx_2)$ has the same trace as $x_1T^nx_2$, for every integer $n$. So the coefficients of $n$ are equal: $(t_1-t_2)c_1c_2=0$, and $t_1=t_2$.

**Step 3, the elements with $c=0$.** They are the $\pm T^k$. Both $\varphi$ and the conjugation by $T^t$ fix them. ∎

**The group $\Gamma_t$.** Let $\Gamma_t$ be the set of $x\in G$ such that $T^txT^{-t}\in G$. It is a subgroup of finite index in $G$, and it contains $G_\kappa$ by Lemma 3.

> **Lemma 4.** The formula $\psi(x)=(T^txT^{-t})^\tau$ defines a bijection of $\Gamma_t$ to itself. It is its own inverse, it reverses products, and $\psi(x)$ has the same trace as $x$.

*Proof.* Let $x\in\Gamma_t$. Then $T^txT^{-t}\in G$, so $\psi(x)\in G$. Since $\tau$ fixes $T^t$ and reverses products, also for rational matrices, $\psi(x)=T^{-t}x^\tau T^t$. So $T^t\psi(x)T^{-t}=x^\tau\in G$, that is $\psi(x)\in\Gamma_t$. Then $\psi(\psi(x))=(T^t\psi(x)T^{-t})^\tau=(x^\tau)^\tau=x$. The conjugation keeps the order of products and $\tau$ reverses it. Both keep the trace. ∎

**The homology.** Let $P$ be the set of $x\in\Gamma_t$ of trace $0$, $\pm1$ or $\pm2$. These are $\pm1$, the elliptic elements and the parabolic elements. Let $H$ be the quotient of the abelianization of $\Gamma_t$ by the classes of the elements of $P$.

**The proof below uses only this algebraic definition.** The geometric meaning is not needed, but here it is. $\Gamma_t$ acts on the half-plane completed by its cusps. The elements of $P$ are exactly those that fix a point there: trace $0,\pm1$ for a point inside, $\pm2$ for a cusp, and $\pm1$ everywhere. Armstrong's theorem says that the fundamental group of the quotient is obtained by killing these elements. So $H=H_1(X_t;\mathbb Z)$, where $X_t$ is the compactified surface.

**The map $\psi$ acts on $H$.** A bijection of $\Gamma_t$ that reverses products gives an automorphism of the abelianization, where the order of the factors does not matter. By Lemma 4, $\psi$ keeps the trace, so $\psi(P)=P$. So it acts on the quotient $H$.

> **Theorem 5.** Let $(g,h)$ be a join of pairs of the same ratio $\kappa$, where each factor is
> - either a brick, maybe with powers of $T$,
> - or a compatible pair whose first term has trace $0$, $\pm1$ or $\pm2$.
>
> Then $g$ and $h^\tau$ have the same class in $H$.

*Proof.* All the first terms $x_i$ are in $G_\kappa$, so in $\Gamma_t$, with the same $t$. We show that $\psi(x_i)$ and $x_i$ have the same class.

- **Trace $0$, $\pm1$, $\pm2$:** $x_i$ and $\psi(x_i)$ are in $P$, so their class is zero. This includes the case $c=0$.
- **A brick with $c\ne0$:** $\varphi(x)=\pm T^{i}x^\tau T^j$. The upper left entry of $\rho$ is multiplied by $\pm u^{i+j}$. It is not zero, because $J(x)\ne0$, and it must stay the same. So $i+j=0$. Then $\psi(x)=\varphi(x)^\tau=\pm T^{-i}xT^{i}$, which has the class of $x$, because $T\in\Gamma_t$ and the class of $-1$ is zero.

Since $h=\pm\varphi(g)$, the class of $h^\tau$ is the class of $\psi(g)$, that is the sum of the classes of the $\psi(x_i)$. This is the sum of the classes of the $x_i$, which is the class of $g$. ∎

**The scope.** Theorem 5 is only about these factors. It is false for a join of arbitrary compatible pairs: the pair 943 is itself compatible, and its classes are different. So this is not a classification of the joins of constant ratio.

**The case of 943.** By note A, there is only this pair to study, with two orientations: the second knot can be written 943/196 or 943/255, because $196\cdot255\equiv1$ modulo 943.

| Orientation | Value of $t$, up to sign | Index of $\Gamma_t$ | Genus | Classes of $g$ and $h^\tau$ |
| --- | --- | --- | --- | --- |
| 173 → 196 | 1/41 | 1722 | 123 | different |
| 173 → 255 | 2/23 | 552 | 35 | different |

So 943 is not obtained by any join without a flip, of any length, even if we add the bricks of trace $0$, $\pm1$, $\pm2$.

**What the program computes.** The group $`\mathrm{SL}_2(\mathbb Z)/\pm1`$ has the presentation $`S^2=(ST)^3=1`$. We list the cosets of $`\Gamma_t`$ in $`G`$, and put one unknown for each pair (coset, generator $`S`$ or $`T`$). For each starting coset, the relations $`S^2`$ and $`(ST)^3`$ give one equation: this is the method of Reidemeister and Schreier. We add one equation for each cusp: the sum along each cycle of $`T`$ is zero. The elliptic points are covered by the same equations, because $`2`$ and $`3`$ are invertible modulo the chosen prime. A solution is a homomorphism from $`H`$ to a finite field. The classes of $`g`$ and $`h^\tau`$ are different as soon as one solution separates them, and then they are also different over the integers.

**Checks.** The genus agrees with the Riemann–Hurwitz formula, computed apart. Two programs written separately, [`homcheck.py`](homcheck.py) (modulo 10007) and [`homcheck_first.py`](homcheck_first.py) (modulo 32749), give the same indices, genera and conclusions. They follow the same method.

## 4. The census: exact rules

Here is what is listed, so that anyone can also check the **absences**.

1. **The knots.** All odd $p$ with $3\le p<20000$, and all $q$ with $1\le q<p$ and $\gcd(p,q)=1$.
2. **One representative.** The values $q$, $q^{-1}$, $-q$, $-q^{-1}$ modulo $p$ give the same knot or its mirror image. We keep the smallest. This gives 20,278,562 knots, up to mirror image.
3. **The comparison.** Two knots with the same $p$ are twins if their polynomials are equal up to a unit $\pm u^k$, directly or after taking the mirror image of one of them. It is enough to compare for the same $p$, because $p$ is the absolute value of $J$ at $u=1$.
4. **The notation.** A line `p q1 -q2` means: $p/q_1$ and the mirror image of $p/q_2$.
5. **The count.** A group of $n$ knots counts for $n(n-1)/2$ pairs. There are 31,972 groups and 32,793 pairs.

**Why no twin can be missed, if the program is correct.** The polynomials are compared by their value at a point, modulo a large prime. Two equal polynomials always have the same value: this test can create a false twin, never lose a true one. Two points need a check, which the programs now do:

- **Division by zero.** The comparison up to a unit uses a quotient. The programs stop or report if a value is zero. There is no such case.
- **The range of exponents.** The knot is given by a word $ST^{a_1}ST^{a_2}\cdots S$. Each entry of $\rho(S)$ has degree at most 1, in $u$ and in $u^{-1}$, and $\rho(T^a)$ has degree $\lvert a\rvert$. Let $D$ be the sum of the $\lvert a_i\rvert$ plus the number of letters $S$. Then the exponents of $J$ are between $-D-1$ and $D+1$, and the shift between two polynomials is at most $2D+2$. The largest value that we met is $D=19991$, so the shift is at most 39,984. The table goes up to 200,000.

**Two independent programs.**

| | [`census.c`](../census/census.c) and [`same_jones.cpp`](../census/same_jones.cpp) | [`census2.cpp`](../census/census2.cpp) |
| --- | --- | --- |
| Formula | Kauffman bracket, then matrices | matrices of note A |
| Prime | $2^{61}-1$ | $2^{64}-59$ |
| First filter | none | Theorem 1 |
| Knots, up to mirror image | 20,278,562 | 20,278,562 |
| Pairs found | 32,793 | 32,793 |

The two lists are identical. Below 900, we find the 223 groups of the paper of Lawrence and Rosenstein.

**What about false twins?** The 32,793 equalities are confirmed with exact polynomials with integer coefficients: 32,792 by their construction, and 13671 by a direct comparison.

## 5. The constructions

- **Below 5,000**: 4,034 pairs out of 4,034 are constructed.
- **From 5,000 to 19,999**: 28,758 pairs out of 28,759.

The program [`search.cpp`](search.cpp) *finds* the constructions, with values modulo $2^{61}-1$. Then [`verify.py`](verify.py) checks each one with integers and exact polynomials only. Complete run: 32,792 trees accepted, with 85,353 leaves, 52,561 joins and 6,410 flips ([`journal.txt`](journal.txt)). To check that it can also refuse, we gave it 1,722 trees damaged on purpose: all are refused. This is experimental evidence, not a proof.

**The case that resists: 13671/2180 and 13671/3575**, with $13671=3^2\cdot7^2\cdot31$. There are three possible reasons: a search that is too short, a missing brick, or a limit of the conjecture. We cannot decide yet.

## 6. What is open

1. Prove or refute the conjecture.
2. Construct 13671, or show that it cannot be constructed.
3. Bound the size of the pieces. Then the question could be decided pair by pair.

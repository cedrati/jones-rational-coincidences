# Note A. A divisibility rule for twin rational knots

*[Version française](THEOREM.fr.md)* · *Olivier Cedrati and Claude (Anthropic), 27 December 2026.*

**Status: a theorem, with a complete written proof. Theorem 1 and the arithmetic part of corollaries 1 and 4 are checked by Lean (28 December 2026, [`lean/NoteA.lean`](../lean/NoteA.lean), `theorem_1`); the link between the matrix expression and the Jones polynomial is Theorem 4.2 of Lawrence and Rosenstein, and Schubert's theorem is not in Lean. Read by AI only. We do not claim that it is new.**

Two different rational knots are **twins** if they have the same Jones polynomial, up to a unit $\pm u^k$. We count a knot and its mirror image as different. By Schubert's theorem, $p/q$ and $p/q'$ give the same knot exactly when $q'\equiv q$ or $qq'\equiv1$ modulo $p$. The mirror image of $p/q$ is $p/(-q)$.

**Assumptions, for the whole note:** $p\ge3$ is odd and the fractions are reduced, that is $\gcd(p,q)=\gcd(p,q')=1$. The inverses $q^{-1}$ and $q'^{-1}$ are taken modulo $p$.

> **Theorem 1.** If $p/q$ and $p/q'$ have the same Jones polynomial, then $p$ divides $(q'-q)(qq'-1)$.

> **Corollaries.**
> 1. If $p$ is prime, the Jones polynomial determines the rational knot.
> 2. The same holds if $p=\ell^e$, where $\ell$ is a prime that does not divide $q^2-1$.
> 3. If $p$ is squarefree with $w$ prime factors, at most $2^{w-1}$ rational knots share one polynomial.
> 4. If the Jones polynomial of a rational knot is symmetric (unchanged, up to a unit, by $u\leftrightarrow u^{-1}$), the knot is equal to its mirror image.

In corollaries 1 to 3, "the rational knot" means: among rational knots.

## 1. The setting

Let $K=\mathbb Q(u)$. The prime sign is the field automorphism of $K$ that exchanges $u$ and $u^{-1}$. So $(xy)'=x'y'$, $(x/y)'=x'/y'$ and $x''=x$. Put $\delta=u-u^{-1}$ and $N=u^2-1+u^{-2}=\delta^2+1$. Then $\delta'=-\delta$ and $N'=N$.

Let

$$S=\begin{pmatrix}0&-1 \cr 1&0\end{pmatrix},\qquad T=\begin{pmatrix}1&1 \cr 0&1\end{pmatrix},\qquad \rho(S)=\delta^{-1}\begin{pmatrix}1&1 \cr -N&-1\end{pmatrix},\qquad \rho(T)=\begin{pmatrix}u&0 \cr 0&u^{-1}\end{pmatrix}.$$

**This defines a representation of the group $\mathrm{SL}_2(\mathbb Z)$.** The group has the presentation $S^4=1$, $(ST)^3=S^2$. The matrix $\rho(S)$ has trace $0$ and determinant $\delta^{-2}(N-1)=1$, so $\rho(S)^2=-1$. The matrix $\rho(S)\rho(T)$ has determinant 1 and trace $\delta^{-1}(u-u^{-1})=1$, so its cube is $-1$.

**The shape of the matrices.** For every $x$,

$$\rho(x)=\begin{pmatrix}a&b \cr Nb'&a'\end{pmatrix},\qquad a,b\in K.$$

This is true for $T$ and its inverse. For $S$ we have $a=b=\delta^{-1}$, so $a'=-\delta^{-1}$ and $Nb'=-N\delta^{-1}$. A product of two matrices of this shape has this shape, because $N'=N$.

**The polynomial.** Put $J(x)=-\delta a'$. The knot $p/q$ corresponds to

$$g=\begin{pmatrix}-q&\ast \cr p&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z),$$

and $J(g)$ is its Jones polynomial, up to a unit $\pm u^k$. This is the matrix $X$ of [the proof for 943](../PROOF.md#the-tools).

> **Lemma.** Let $x\in\mathrm{SL}_2(\mathbb Z)$, with lower left entry $c$.
> - **(A)** $\mathrm{tr}\thinspace\rho(x)$ is a Laurent polynomial in $u$, and its value at $u=1$ is $\mathrm{tr}\thinspace x$.
> - **(B)** $J(x)=\mathrm{tr}\thinspace\rho(xT)-u\thinspace\mathrm{tr}\thinspace\rho(x)$. It is a Laurent polynomial, and its value at $u=1$ is $c$.

*Proof.* (A) By Fricke, the trace of a word in two matrices $X,Y$ of determinant 1 is a polynomial with integer coefficients in the traces of $X$, $Y$ and $XY$. For $\rho(S),\rho(T)$ these three traces are $0$, $u+u^{-1}$ and $1$. At $u=1$ they are $0,2,1$, as for $S,T,ST$. (B) The right side is $ua+u^{-1}a'-ua-ua'=-\delta a'$. At $u=1$ it is $\mathrm{tr}(xT)-\mathrm{tr}(x)=c$, by (A). ∎

## 2. Proof of Theorem 1

Let $g,h$ be the matrices of $p/q$ and $p/q'$, with $J(h)=\pm u^kJ(g)$.

1. **The sign.** At $u=1$, (B) gives $p=\pm p$ with $p>0$. So the sign is $+$.
2. **The adjustment.** Multiplying $h$ on the right by $T^k$ multiplies the entry $a'$ by $u^{-k}$. So $h_1=hT^k$ has the same $a'$ as $g$.
3. **The other entry.** Since $a=(a')'$, it is the same too. The equality of the Jones polynomials does not give this directly: the shape of the matrices does.
4. **The traces.** So $\rho(h_1)$ and $\rho(g)$ have the same trace and, by (A), $h_1$ and $g$ have the same trace.
5. **Modulo $p$.** We have $\mathrm{tr}\thinspace h_1=\mathrm{tr}\thinspace h+kp$. The determinant of $g$ gives $-qd\equiv1$, so $\mathrm{tr}\thinspace g\equiv-(q+q^{-1})$, and the same for $h$. So $q'+q'^{-1}\equiv q+q^{-1}$.
6. **The factors.** Multiply by $qq'$: this gives $(q'-q)(qq'-1)\equiv0$ modulo $p$. ∎

## 3. Proof of the corollaries

1. A prime that divides a product divides one of the factors.
2. If $\ell$ divided both factors, then $q'\equiv q$ and $qq'\equiv1$, so $q^2\equiv1$ modulo $\ell$, which is excluded. So $\ell^e$ divides one of the two.
3. Modulo each prime factor, $q'$ is $q$ or $q^{-1}$. If these two values differ for $m\ge1$ of the factors, there are $2^m$ solutions, and the inversion of $q'$ groups them in pairs, without a fixed point: $2^{m-1}$ possible knots. If $m=0$, there is only one.
4. Apply the theorem to $p/q$ and $p/(-q)$: $p$ divides $(-2q)(-q^2-1)$. Since $p$ is odd and prime to $q$, it divides $q^2+1$. So $q\cdot(-q)\equiv1$: it is the same knot. ∎

**For 943 = 23 × 41**, corollary 3 gives at most two knots: 943/173 and 943/196. This can replace the exhaustive search in [step 1 of the proof](../PROOF.md#step-1-the-two-knots-are-alone).

**There is no converse.** The rule gives candidates, not twins.

## 4. What was already known

Jabuka, Robins and Wang ([*When are two Dedekind sums equal?*](https://arxiv.org/abs/1103.0370), 2011) prove the same divisibility when two Dedekind sums are equal. **So the arithmetic statement is already published.** A formula of Mullins links these sums to the Jones polynomial, but it also uses the signature of the knot, which this polynomial does not determine in general. We did not check this path.

We present Theorem 1 as a direct proof for Jones polynomials, and we do not claim that it is new.

**Corollary 4 was already known.** X. Ren and K. Yanagawa ([*Transposes in the q-deformed modular group and their applications to q-deformed rational numbers*](https://arxiv.org/abs/2502.02974), 2025, Theorem 4.12) prove that the Jones polynomial of $p/q$ is symmetric exactly when $q^2\equiv-1$ modulo $p$. By Schubert's theorem, this is the condition for the knot to be equal to its mirror image. We found their paper after writing this note.

The denominators of q-deformed fractions follow a similar rule: see [the note on denominators](../denominators/README.md).

## 5. A numerical check

There is no exception among the 32,793 pairs of twins with $p<20000$. This list ([`census.c`](../census/census.c)) does not use Theorem 1. The check illustrates the theorem; it does not prove it.

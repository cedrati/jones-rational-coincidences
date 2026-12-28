# Dérivées supérieures en q = 1 et dénominateurs composés

*Agent « derivees », 28 déc. 2026. Statuts : **PROUVÉ** (preuve écrite ci-dessous), **CALCULÉ** (vérifié en arithmétique exacte, ce n'est pas une preuve), **CONJECTURÉ**. Les résultats négatifs sont gardés. Je ne revendique aucune nouveauté : la recherche bibliographique a été limitée à Lasker [L], Ovsienko [O] et Jabuka–Robins–Wang [JRW].*

Notations : $s\ge2$, $0<a<s$ avec $\gcd(a,s)=1$, et $a^*\in[1,s-1]$ l'inverse de $a$ modulo $s$. On pose $b=(aa^*-1)/s$. $S=S_{a/s}$ est le polynôme de KMRWY (comme dans `census.cpp`). $1+a/s=[[c_1,\dots,c_l]]$ est la fraction continue négative, avec $c_i\ge2$ et $c_1=2$.

Sommes de Dedekind : $\bar B_k$ est le polynôme de Bernoulli périodisé, avec $\bar B_1(0)=0$. On pose $s_{p,q}(h,k)=\sum_{n=1}^{k-1}\bar B_p(n/k)\bar B_q(hn/k)$. En particulier $s_{1,3}(h,k)$ est la somme d'Apostol $s_3(h,k)$, et $s_{3,1}(a,s)=s_{1,3}(a^*,s)$.

## 1. Le bon objet : le polynôme centré

On pose $N=\deg S$ et $\Sigma_a(u)=u^{-N}S(u^2)$. On développe $\Sigma_a(e^h)=\sum_k\sigma_k h^k/k!$, ce qui donne $\sigma_k=\sum_j c_j(2j-N)^k$. On a $S_a=S_b\iff(N,\Sigma)$ égaux. Les $\sigma_k$ impairs changent de signe sous $a\mapsto -a$ et sous $a\mapsto a^*$ (renversement), et les $\sigma_k$ pairs sont invariants.

**P1 (PROUVÉ).** $S(0)=1$, $S$ est unitaire et $N=\sum_{i\ge2}(c_i-1)$.
*Preuve.* Soit $R_j$ le numérateur de $[[c_j,\dots,c_l]]$, avec $R_{l+1}=1$ et $R_{l+2}=0$. Alors $R_j=[c_j]_qR_{j+1}-q^{c_j-1}R_{j+2}$, et $S=R_2$. Par récurrence descendante, $R_j$ a pour terme constant 1 (car $c_j\ge2$). Il a pour degré $d_j=\sum_{i\ge j}(c_i-1)$, avec coefficient dominant 1, car $c_j-1+d_{j+1}>c_j-1+d_{j+2}$. ∎
CALCULÉ (27 317 fractions) : $N$ est la somme des quotients partiels réguliers de $s/a$, moins 1. C'est donc la profondeur de Stern–Brocot de $a/s$ (au sens de [L]) plus 1.

**P2 (PROUVÉ).** $\Sigma_a(u)=\rho_u(\gamma_a)_{21}$, avec $\gamma_a=\begin{pmatrix}a&b\\ s&a^*\end{pmatrix}$ et $\rho_u$ la représentation de $SL_2(\mathbb Z)$ donnée par $S\mapsto\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ et $T\mapsto\begin{pmatrix}u&1\\0&u^{-1}\end{pmatrix}$.
*Preuve.* C'est bien une représentation : $\rho(S)^2=-I$, et $\rho(S)\rho(T)$ a trace 1 et déterminant 1, donc $(\rho(S)\rho(T))^3=-I$. Ce sont les relations de $SL_2(\mathbb Z)$. Un calcul direct donne $\rho(T^cS)=u^{1-c}PM(c)(u^2)P^{-1}$, avec $P=\mathrm{diag}(1,u^{-1})$. D'où $\rho(g)_{21}=u^{-k-1}S(u^2)$ pour $g=\prod T^{c_i}S$, avec $k=\sum(c_i-1)=N+1$. Enfin $\gamma_a=T^{-1}gT$ (première colonne $(a,s)$, coin $a^*$, voir P3), et $\rho(T^mgT^n)_{21}=u^{n-m}\rho(g)_{21}$. ∎ Le même énoncé a aussi été CALCULÉ pour $s<40$.

## 2. Formules exactes (tâche 1)

**F0 (PROUVÉ).** $S(1)=s$.

**F1 (PROUVÉ).** $\sigma_1=a^*-a$, c'est-à-dire
$$2S'(1)=N\,s+a^*-a\qquad(a,a^*\in[1,s-1]).$$
*Preuve.* Par le lemme 2 du README (prouvé, et vérifié en Lean), $2S'(1)=ks+s+d-(a+s)$, avec $k=N+1$ et $d=M(1)_{22}=-C'$. Ici $C'$ est le dénominateur de $[[c_1..c_{l-1}]]$. Les dénominateurs $Q_j=c_jQ_{j-1}-Q_{j-2}$ croissent strictement, donc $1\le C'\le s-1$. Le déterminant donne $C'\equiv-a^*$, donc $C'=s-a^*$. ∎
Remarque : je n'ai pas réussi à faire coïncider la lecture littérale du corollaire 6.2 de [L] avec notre normalisation (0 sur 4353). C'est probablement une différence de convention, et je ne l'ai pas tranchée. [L] ne donne pas $S''$ ; sa conclusion laisse « les dérivées supérieures des numérateurs et dénominateurs » ouvertes.

**F2.**
$$\sigma_2=60\,s^2\,s_{2,2}(a,s)+\frac{(a^*-a)^2+2}{s}+\frac{5s^2-11s}{3},\qquad S''(1)=\frac{\sigma_2+2N\sigma_1+N^2s}{4}-S'(1).$$
Statut : **CALCULÉ** (7 088 fractions, exact). Il est **PROUVÉ sous la forme E ci-dessous**. Le passage de E à $s_{2,2}$ utilise l'identité R2, qui est seulement CALCULÉE.

*Preuve de la forme E.*
1. Le développement de $\rho_{e^h}(\gamma)$ commence par $\gamma+h(\gamma S-S\gamma)$. En effet, $\rho_1(\gamma)\gamma^{-1}$ est un cocycle. Il vaut 0 en $S$ et $TST^{-1}-S$ en $T$. C'est donc le cobord $\gamma S\gamma^{-1}-S$.
2. Donc $\psi=e^{hS}\rho\, e^{-hS}=\gamma+\tfrac{h^2}2\psi_2+O(h^3)$. Ainsi $d(\gamma)=\psi_2(\gamma)\gamma^{-1}$ est un cocycle à valeurs dans $\mathfrak{sl}_2$, avec $d(S)=0$ et $d(T)=\begin{pmatrix}1&1\\2&-1\end{pmatrix}$ (calcul symbolique).
3. **Lemme r.** Pour $C>0$ : $d(\gamma)_{21}=f(A,C,D):=\frac{2D^3-5DC^2}{3C}+\frac{2A}{C}+80C^2s_{1,3}(D,C)$.
   *Preuve.* On fait une récurrence sur $C$.
   - Cas $C=1$ : alors $\gamma=T^AST^D$ et $f(0,1,0)=0=d(S)_{21}$.
   - Translations : $d(T\gamma)_{21}=d(\gamma)_{21}+2$ et $d(\gamma T)_{21}=d(\gamma)_{21}+2CD+2D^2-C^2$. La fonction $f$ vérifie les mêmes relations, car $s_{1,3}$ est périodique en $D$. On se ramène ainsi à $0<D<C$.
   - Pas $S$ : $d(\gamma S)=d(\gamma)$, et $\gamma S$ a pour coin $D<C$. L'égalité $f(B,D,-C)=f(A,C,D)$ équivaut, via $AD-BC=1$, à $C^2s_{1,3}(D,C)+D^2s_{1,3}(C,D)=\frac{5C^2D^2-C^4-D^4-3}{120CD}$. C'est la réciprocité d'Apostol (1950) pour $p=3$ (vérifiée aussi numériquement). ∎
   Le lemme r a aussi été CALCULÉ sur 276 matrices aléatoires.
4. Algèbre linéaire. On écrit $d(\gamma)=\begin{pmatrix}p&q\\r&-p\end{pmatrix}$. Les relations $d(-\gamma^{-1})=-\gamma^{-1}d\gamma$ et $d(S\gamma)=Sd\,S^{-1}$ donnent :
   $$\sigma_2=-2s-2b+\tfrac a2 f(a,s,a^*)-\tfrac1{2a}f(-a^*,s,-a)-\tfrac{s^2}{2a}f(-s,a,b).\quad(\mathrm E)$$
   ∎ (E a aussi été CALCULÉ sur 2 455 fractions.)

**R2 (CALCULÉ, 2 459 couples, non prouvé ici).**
$$s_{3,1}(c,x)=-s_{3,1}(x,c)-\frac{s_{1,3}(x,c)}{x^2}+\frac{3}{2x}s_{2,2}(x,c)+\frac{x^2c^3/24-c^4/40-x^4/120-1/120}{x^3c^3}.$$
Cette identité transforme E en F2. Elle est vraisemblablement un cas des réciprocités générales de Carlitz, Mikolás ou Hall–Wilson–Zagier, mais je n'ai pas vérifié dans la littérature. *Résultat négatif :* il n'y a pas de réciprocité à deux termes de la forme $C^2s_{2,2}(D,C)+D^2s_{2,2}(C,D)=$ polynôme$/CD$.

**F3 (CALCULÉ, 7 088 fractions).**
$$\sigma_3=240\,s\,[s_{1,3}(a,s)-s_{3,1}(a,s)]+180\,\sigma_1\,s\,s_{2,2}(a,s)+\frac{\sigma_1^3}{s^2}+\sigma_1\Big(5s-11+\frac6{s^2}\Big).$$
*Négatif :* pour $\sigma_4$, l'ansatz avec les sommes de poids 6 ($s_{1,5}+s_{5,1}$, $s_{3,3}$, $s_{2,4}+s_{4,2}$), $s_{2,2}^2$ et les produits n'a pas d'ajustement exact.

## 3. Ce que signifient les égalités (tâche 2)

- **$S'(1)$ exact.** On a $2S'(1)=Ns+\sigma_1$, avec $|\sigma_1|<s$. L'égalité de $S'(1)$ dans une même classe mod $s$ signifie donc : soit $(N,\,a^*-a)$ égaux, soit $(N\pm1,\ \sigma_1\mp s)$. Le second cas représente 14 383 des 56 307 couples « même $S'$ » pour $s<3000$. La vraie information de $S$ au premier ordre est le couple (profondeur, entier $a^*-a$).
- **$S''$.** Une fois $(N,\sigma_1)$ fixé, l'égalité de $\sigma_2$ équivaut à $s_{2,2}(a,s)=s_{2,2}(b,s)$ (via R2). C'est une somme de Dedekind de poids 4, **pas** la somme classique $s(a,s)$. Dans les 6 318 couples d'égalité de $S$ avec $s<3000$, vérifiés exactement polynôme par polynôme, on a toujours le même $N$, le même $a^*-a$ et le même $s_{2,2}$. En revanche, les sommes classiques $s(a,s)$ et $s(b,s)$ ne sont **jamais** égales, ni opposées (0 sur 6 318). Le théorème de [JRW], « $s(a_1,b)=s(a_2,b)\Rightarrow b\mid(a_1a_2-1)(a_1-a_2)$ », concerne donc un autre invariant. Il ressemble plutôt à la note A (Jones, $ab-1$) qu'à $S$ ($ab+1$).
- **$S'''$.** Une fois les invariants précédents fixés, l'égalité de $\sigma_3$ équivaut à celle de la partie antisymétrique $s_{1,3}(a,s)-s_{3,1}(a,s)$ (via F3).
- *Négatif :* $\sigma_2 \bmod p$ n'est pas un polynôme de degré $\le4$ en $a,a^{-1}$ (premiers $17\le p\le59$). Il n'y a donc pas d'analogue simple, modulo $s$, du lemme 2 au second ordre. Via F2, on a seulement $180s^3s_{2,2}\equiv-3\sigma_1^2-6 \pmod s$, ce qui n'ajoute rien à $\sigma_1$.

## 4. Nouvelles conditions nécessaires (tâche 4)

**Théorème (PROUVÉ, par P1 et F1).** Si $S_{a/s}=S_{b/s}$, alors :
- (i) $N_a=N_b$ : les sommes des quotients partiels de $s/a$ et $s/b$ sont égales. L'énoncé prouvé porte sur $\sum_{i\ge2}(c_i-1)$ ; l'égalité avec les quotients partiels est CALCULÉE.
- (ii) $a^*-a=b^*-b$ **dans $\mathbb Z$**, avec des représentants dans $[1,s-1]$.

La condition (ii) implique $s\mid(a-b)(ab+1)$, et elle est strictement plus forte. Exemple : pour $s=72$, $(a,b)=(47,11)$, on a $72\mid(a-b)(ab+1)$ et $N=12$ des deux côtés, mais $\sigma_1=-24$ contre $48$. La condition (i) seule élimine $1/8$ contre $3/8$ ($N=4$ contre $7$, $\sigma_1=0$ des deux côtés).

**(iii) (PROUVÉ sous la forme E, CALCULÉ sous la forme $s_{2,2}$).** Si $S_{a/s}=S_{b/s}$, alors $E(a,s)=E(b,s)$, et donc (via R2) $s_{2,2}(a,s)=s_{2,2}(b,s)$. Plus petit couple qui passe (i) et (ii) mais pas (iii) : $s=77$, $(8,15)$.

## 5. Données (tâche 3)

Calculs avec `dcensus.cpp` : invariants exacts en int128, égalité de $S$ par hachage. Les couples sont pris dans une même classe de $a^{-1}-a$ mod $s$, avec un représentant par paire $\{a,-1/a\}$.

| $s$ | autorisés | même $N$ | même $\sigma_1$ | même $(N,\sigma_1)$ | $+\sigma_2$ | $+\sigma_3$ | $+\sigma_4$ | même $S$ |
|---|---|---|---|---|---|---|---|---|
| <3000 | 932 679 | 46 250 | 577 465 | 41 924 | 6 400 | 6 318 | 6 318 | 6 318 |
| 3000–9000 | 9 071 669 | 355 511 | 5 683 377 | 324 921 | 26 534 | 26 036 | 26 026 | 26 026 |
| 9000–12000 | 8 528 758 | 302 092 | 5 361 386 | 276 584 | 17 040 | 16 798 | 16 790 | 16 790 |

Pour $\sigma_5$ et $\sigma_6$, aucune différence. CALCULÉ : pour $s<12000$, $S_a=S_b\iff(N,\sigma_1,\dots,\sigma_4)$ égaux. CONJECTURÉ : rien. Aucun ordre fini n'est prouvé suffire, et je ne sais pas si cela reste vrai plus loin.

- **Plus petit $s$ où $S'(1)$ et $S''(1)$ (définition du census) sont égaux mais $S$ diffère :** $s=303$, $(224,22)$. Les degrés diffèrent ($N=21$ contre $20$), et $\sigma_1=-201$ contre $102$ diffèrent de $s$.
- **Plus petit $s$ où $(N,\sigma_1,\sigma_2)$ sont égaux mais $S$ diffère :** $s=656=2^4\cdot41$, $(169,87)$, avec $N=18$, $\sigma_1=192$ et $s_{2,2}$ égaux. On a $\sigma_3=21888$ contre $16128$.
- **Couples où $(N,\sigma_1,\sigma_2,\sigma_3)$ sont égaux mais $S$ diffère** (à chaque fois, seul $\sigma_4$ diffère ; miroir $(a^*,b^*)$ omis) :

| $s$ | $a$ | $b$ | $N$ | $\gcd(a-b,s)$ | $\gcd(ab+1,s)$ |
|---|---|---|---|---|---|
| 3196 = 4·17·47 | 1251 | 1115 | 28 | 68 | 94 |
| 3960 | 899 | 701 | 22 | 198 | 40 |
| 4687 = 43·109 | 741 | 632 | 28 | 109 | 43 |
| 4819 = 61·79 | 1937 | 1632 | 36 | 61 | 79 |
| 8052 | 2275 | 1813 | 26 | 66 | 244 |
| 9538 | 2125 | 1137 | 37 | 38 | 502 |
| 9669 | 3371 | 2785 | 24 | 293 | 33 |
| 10087 | 2341 | 1626 | 28 | 11 | 917 |
| 11661 | 5440 | 1484 | 50 | 23 | 507 |

Cela donne 5 couples (10 avec miroirs) entre 3000 et 9000, ce qui correspond aux chiffres du census, et 4 couples (8 avec miroirs) entre 9000 et 12000. Tous sont des couples « mixtes » au sens du théorème chinois : $a\equiv b$ modulo une partie de $s$, et $ab\equiv-1$ modulo le reste.

**Négatif (règle simple) :** la règle chinoise mixte ne suffit pas, même pour $s=pq$ sans facteur carré (4687, 4819). Les dérivées ne se réduisent pas à une congruence. Elles correspondent à une suite d'égalités exactes : profondeur, $a^*-a$, $s_{2,2}$, $s_{1,3}-s_{3,1}$, puis un invariant de $\sigma_4$ non identifié.

## Fichiers
`base.py`, `rho.py` (outils exacts) ; `verify_all.py` (F0–F3, 7 088 fractions) ; `sig2formula.py` (forme E) ; `checkr.py` (lemme r, P1) ; `checkR2.py` (Apostol, R2) ; `fit*.py`, `recip*.py` (recherches d'ajustements, y compris négatives) ; `checkeq.py` (6 318 égalités, $s<3000$) ; `checkpairs.py`, `smallex.py` (exemples) ; `dcensus.cpp` / `dcensus2.cpp` et `agree_3000.txt`, `agree_9000.txt`, `agree_12000.txt` (listes).

## Références
[L] J. Lasker, arXiv:2309.10819 (lemme 6.1, corollaire 6.2, théorème 1.2). [O] V. Ovsienko, arXiv:2609.10999, §6. [JRW] Jabuka–Robins–Wang, arXiv:1103.0370. Réciprocité d'Apostol : T. M. Apostol, Duke Math. J. 17 (1950).

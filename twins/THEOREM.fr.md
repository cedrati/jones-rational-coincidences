# Note A — Une contrainte arithmétique sur les nœuds rationnels jumeaux

*[English version](THEOREM.md)* · *Olivier Cedrati et Claude (Anthropic), 27 décembre 2026.*

**Statut : théorème, preuve écrite complète. Le théorème 1 et la partie arithmétique des corollaires 1 et 4 sont vérifiés par Lean (28 décembre 2026, [`lean/NoteA.lean`](../lean/NoteA.lean), `theorem_1`) ; le lien entre l'expression matricielle et le polynôme de Jones est le théorème 4.2 de Lawrence et Rosenstein, et le théorème de Schubert n'est pas en Lean. Relu par des IA seulement. Nous n'affirmons pas qu'il est nouveau.**

Deux nœuds rationnels différents sont **jumeaux** s'ils ont le même polynôme de Jones, à une unité $\pm u^k$ près. Un nœud et son image miroir sont comptés comme différents. Rappel : p/q et p/q′ sont le même nœud exactement quand $q'\equiv q$ ou $qq'\equiv1$ modulo $p$. L'image miroir de p/q est p/(−q).

**Hypothèses, valables dans toute la note :** $p\ge3$ est impair, et les fractions sont réduites, c'est-à-dire $\mathrm{pgcd}(p,q)=\mathrm{pgcd}(p,q')=1$. Les inverses $q^{-1}$ et $q'^{-1}$ sont pris modulo $p$.

> **Théorème 1.** Si p/q et p/q′ ont le même polynôme de Jones, alors $p$ divise $(q'-q)(qq'-1)$.

> **Corollaires.**
> 1. Si $p$ est premier, le polynôme de Jones détermine le nœud rationnel.
> 2. De même si $p=\ell^e$, avec $\ell$ premier qui ne divise pas $q^2-1$.
> 3. Si $p$ est sans facteur carré et a $w$ facteurs premiers, au plus $2^{w-1}$ nœuds rationnels partagent un même polynôme.
> 4. Si le polynôme de Jones d'un nœud rationnel est symétrique (inchangé, à une unité près, par $u\leftrightarrow u^{-1}$), le nœud est égal à son image miroir.

## 1. Le cadre

Soit $K=\mathbb Q(u)$. L'apostrophe désigne l'automorphisme de corps de $K$ qui échange $u$ et $u^{-1}$ ; on a donc $(xy)'=x'y'$, $(x/y)'=x'/y'$ et $x''=x$. On pose $\delta=u-u^{-1}$ et $N=u^2-1+u^{-2}=\delta^2+1$. Alors $\delta'=-\delta$ et $N'=N$.

Soient $`S=\begin{pmatrix}0&-1 \cr 1&0\end{pmatrix}`$ et $`T=\begin{pmatrix}1&1 \cr 0&1\end{pmatrix}`$. On définit

$$\rho(S)=\delta^{-1}\begin{pmatrix}1&1 \cr -N&-1\end{pmatrix},\qquad \rho(T)=\begin{pmatrix}u&0 \cr 0&u^{-1}\end{pmatrix}.$$

**ρ est une représentation de SL₂(ℤ).** Le groupe est présenté par $S^4=1$ et $(ST)^3=S^2$. La matrice $\rho(S)$ a pour trace $0$ et pour déterminant $\delta^{-2}(N-1)=1$, donc $\rho(S)^2=-1$. La matrice $\rho(S)\rho(T)$ a pour déterminant 1 et pour trace $\delta^{-1}(u-u^{-1})=1$, donc son cube est $-1$.

**La forme des matrices.** Pour tout $x$,

$$\rho(x)=\begin{pmatrix}a&b \cr Nb'&a'\end{pmatrix},\qquad a,b\in K.$$

C'est vrai pour $T^{\pm1}$. Pour $S$ : $a=b=\delta^{-1}$, donc $a'=-\delta^{-1}$ et $Nb'=-N\delta^{-1}$. Le produit de deux matrices de cette forme a encore cette forme, car $N'=N$.

**Le polynôme.** On pose $J(x)=-\delta a'$. Le nœud p/q correspond à

$$g=\begin{pmatrix}-q&\ast \cr p&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z),$$

et $J(g)$ est son polynôme de Jones, à une unité $\pm u^k$ près (c'est la matrice $X$ de [la preuve pour 943](../PROOF.md#the-tools)).

> **Lemme.** Pour tout $`x=\begin{pmatrix}\ast&\ast \cr c&\ast\end{pmatrix}`$ dans $`\mathrm{SL}_2(\mathbb Z)`$ :
> - (A) $\mathrm{tr}\thinspace \rho(x)$ est un polynôme de Laurent en $u$, qui vaut $\mathrm{tr}\thinspace x$ en $u=1$ ;
> - (B) $J(x)=\mathrm{tr}\thinspace \rho(xT)-u\mathrm{tr}\thinspace \rho(x)$ ; c'est un polynôme de Laurent, qui vaut $c$ en $u=1$.

*Preuve.* (A) D'après Fricke, la trace d'un mot en deux matrices $X,Y$ de déterminant 1 est un polynôme à coefficients entiers en $\mathrm{tr}\thinspace X,\mathrm{tr}\thinspace Y,\mathrm{tr}\thinspace XY$. Pour $\rho(S),\rho(T)$, ces trois traces sont $0$, $u+u^{-1}$, $1$. En $u=1$ elles valent $0,2,1$, comme pour $S,T,ST$. (B) $\mathrm{tr}\thinspace \rho(xT)-u\mathrm{tr}\thinspace \rho(x)=ua+u^{-1}a'-ua-ua'=-\delta a'$. En $u=1$, cela vaut $\mathrm{tr}\thinspace (xT)-\mathrm{tr}\thinspace (x)=c$ d'après (A). ∎

## 2. Preuve du théorème 1

Soient $g,h$ les matrices de p/q et p/q′, avec $J(h)=\pm u^kJ(g)$.

1. **Le signe.** En $u=1$, (B) donne $p=\pm p$ avec $p>0$ : le signe est $+$.
2. **L'ajustement.** Multiplier $h$ à droite par $T^k$ multiplie le coefficient $a'$ par $u^{-k}$. Donc $h_1=hT^k$ a le même $a'$ que $g$.
3. **L'autre coefficient.** Comme $a=(a')'$, il coïncide aussi. L'égalité des polynômes de Jones ne le donne pas directement : c'est la forme des matrices qui le donne.
4. **Les traces.** Donc $\mathrm{tr}\thinspace \rho(h_1)=\mathrm{tr}\thinspace \rho(g)$ et, par (A), $\mathrm{tr}\thinspace h_1=\mathrm{tr}\thinspace g$.
5. **Modulo p.** On a $\mathrm{tr}\thinspace h_1=\mathrm{tr}\thinspace h+kp$. Le déterminant de $g$ donne $-qd\equiv1$, donc $\mathrm{tr}\thinspace g\equiv-(q+q^{-1})$ ; de même pour $h$. Ainsi $q'+q'^{-1}\equiv q+q^{-1}$.
6. **Factorisation.** On multiplie par $qq'$ : $(q'-q)(qq'-1)\equiv0\pmod p$. ∎

## 3. Preuve des corollaires

1. Un nombre premier qui divise un produit divise l'un des facteurs.
2. Si $\ell$ divisait les deux facteurs, on aurait $q'\equiv q$ et $qq'\equiv1$, donc $q^2\equiv1$ modulo $\ell$, ce qui est exclu. Donc $\ell^e$ divise un seul des deux.
3. Modulo chaque facteur premier, $q'$ vaut $q$ ou $q^{-1}$. Si ces deux valeurs diffèrent pour $m\ge1$ facteurs, il y a $2^m$ solutions, que $q'\mapsto q'^{-1}$ regroupe deux par deux sans point fixe : $2^{m-1}$ nœuds possibles. Si $m=0$, un seul.
4. On applique le théorème à p/q et p/(−q) : $p$ divise $(-2q)(-q^2-1)$. Comme $p$ est impair et premier avec $q$, il divise $q^2+1$, donc $q\cdot(-q)\equiv1$ : c'est le même nœud. ∎

**Pour 943 = 23 × 41**, le corollaire 3 donne au plus deux nœuds, 943/173 et 943/196. Cela peut remplacer la recherche exhaustive de l'étape 1 de [la preuve](../PROOF.md#step-1-the-two-knots-are-alone).

**Pas de réciproque.** La divisibilité donne des candidats, pas des jumeaux.

## 4. Ce qui est déjà connu

Jabuka, Robins et Wang (*When are two Dedekind sums equal?*, arXiv:1103.0370) démontrent la même divisibilité quand deux sommes de Dedekind sont égales. **La divisibilité arithmétique est donc déjà publiée.** Une formule de Mullins relie ces objets au polynôme de Jones, mais elle fait aussi intervenir la signature du nœud, que ce polynôme ne détermine pas en général. Nous n'avons pas vérifié ce chemin.

Nous présentons le théorème 1 comme une démonstration directe pour les polynômes de Jones, sans affirmer qu'il est nouveau.

**Le corollaire 4 était déjà connu.** X. Ren et K. Yanagawa ([*Transposes in the q-deformed modular group and their applications to q-deformed rational numbers*](https://arxiv.org/abs/2502.02974), 2025, théorème 4.12) démontrent que le polynôme de Jones de p/q est symétrique exactement quand $q^2\equiv-1$ modulo $p$. D'après le théorème de Schubert, c'est la condition pour que le nœud soit égal à son image miroir. Nous avons trouvé leur article après avoir écrit cette note.

Les dénominateurs des fractions quantiques suivent une règle semblable : voir [la note sur les dénominateurs](../denominators/README.fr.md).

## 5. Contrôle numérique

Aucune exception parmi les 32 793 couples de jumeaux avec $p<20000$. Ce recensement (`census.c`) n'utilise pas le théorème 1. Il illustre le théorème et ne le prouve pas.

# Note C — Des groupes de jumeaux que les deux coups ne relient pas

*[Shorter version, in English](OBSTRUCTION.md)* · *Olivier Cedrati et Claude (Anthropic), 27 décembre 2026.*

**Statut.** Lean vérifie les lemmes 6, 9 et 10, les propositions 7 et 8 et le théorème 11, ainsi que le sens utile du critère de la partie 6 ([`lean/`](../lean/README.md)). La liste des 928 groupes vient d'un calcul exact, qui s'appuie sur ces énoncés et sur le recensement. Relu par des IA seulement.

## 1. L'idée

La note B montre que le couple 943 ne s'obtient par aucun assemblage sans retournement. Le même test s'applique à tous les couples de jumeaux. Or les deux coups de Lawrence et Rosenstein sont eux-mêmes des assemblages sans retournement. Un couple bloqué par le test échappe donc aux deux coups.

## 2. Rappels et notations

- $u\leftrightarrow u^{-1}$ est noté par une apostrophe ; $\delta=u-u^{-1}$ et $N=\delta^2+1$.
- $`G=\mathrm{SL}_2(\mathbb Z)`$, engendré par $`S`$ et $`T`$. La représentation $`\rho`$ est injective, avec

$$\rho(x)=\begin{pmatrix}a&b \cr Nb'&a'\end{pmatrix},\qquad \rho(T^m)=\begin{pmatrix}u^m&0 \cr 0&u^{-m}\end{pmatrix}.$$

- $J(x)=-\delta a'$ vaut en $u=1$ le coefficient bas gauche $c$ de $x$ (note A). **Conséquence : $a\ne0$ pour tout $x$.** Si $a=0$, alors $J(x)=0$, donc $c=0$, donc $x=\pm T^k$, pour qui $a=\pm u^k\ne0$.
- $\tau$ échange les coefficients diagonaux. Elle renverse les produits, fixe $S$ et $T$, et

$$\rho(x^\tau)=\begin{pmatrix}a&-b' \cr -Nb&a'\end{pmatrix}.$$

- $D=\mathrm{diag}(1,\kappa)$ avec $\kappa\kappa'=1$. Le groupe $G_\kappa$ est formé des $x\in G$ pour lesquels il existe $\varphi(x)\in G$ avec $\rho(\varphi(x))=D^{-1}\rho(x)D$. Comme $\rho$ est injective, **$\varphi$ est un homomorphisme** : $\varphi(xy)=\varphi(x)\varphi(y)$.
- Une **brique** est $(x,T^ix^\tau T^j)$, compatible. $P$ désigne les éléments de trace $0,\pm1,\pm2$.
- Un couple $`(g,h)`$ est **simple** pour $`\kappa`$ s'il est produit de facteurs $`(x_i,y_i)`$ avec $`y_i=\pm\varphi(x_i)`$ pour ce même $`\kappa`$, où chaque facteur est une brique ou vérifie $`x_i\in P`$. C'est l'hypothèse du théorème 5 de la note B.

**Des suites aux matrices.** À la suite $`n=(n_1,\ldots,n_r)`$ on associe $`Q=ST^{n_1}S\cdots ST^{n_r}S`$, au signe près. Alors :

| Suite | Matrice, au signe près |
|---|---|
| $n$ | $Q$ |
| $n$ lue à l'envers | $Q^\tau$ |
| $n^\ast$ (à l'envers, signes changés) | $Q^{-1}$ |
| $-n$ (signes changés) | $(Q^\tau)^{-1}$ |
| $(n,d,n')$ | $Q\thinspace T^d\thinspace Q'$ |

Les deux premières lignes viennent de $S^\tau=S$ et $T^\tau=T$. La troisième vient de $S^{-1}=-S$. La quatrième combine les deux.

## 3. Le coup 2 est simple (théorème 6.8 de l'article)

**L'énoncé de l'article.** On donne une suite $`n`$ et des entiers $`m_j,d_j`$. Le bloc numéro $`j`$ est formé de $`n`$, dans un sens ou dans l'autre, puis de $`m_j`$, puis de $`-n`$, dans un sens ou dans l'autre. Les blocs sont séparés par les $`d_j`$. Le coup remplace $`n`$ par $`n^\ast`$ partout, en gardant les sens et tous les entiers.

> **Lemme 6.** Soit $Q\in G$ et $\kappa=-a'/a$, où $a$ est le coefficient haut gauche de $\rho(Q)$. Pour tous $A,B\in\lbrace Q,Q^\tau\rbrace$ et tout entier $m$ :
> $$\varphi(A\thinspace T^mB^{-1})=A^{-1}\thinspace T^m\thinspace B.$$

*Preuve.* On a $a\ne0$, et $\kappa'=-a/a'=\kappa^{-1}$. Calculons $\rho(Q)D^{-1}\rho(Q)$, avec $D^{-1}=\mathrm{diag}(1,\kappa^{-1})$ :

- haut droite : $ab+b\kappa^{-1}a'=ab-ab=0$ ;
- bas gauche : $Nb'a+a'\kappa^{-1}Nb'=Nb'a-Nb'a=0$ ;
- haut gauche : $a^2+\kappa^{-1}Nbb'$ ; bas droite : $Nbb'+\kappa^{-1}a'^2$.

C'est donc une matrice diagonale $\Delta$, inversible. Pour $Q^\tau$, on remplace $b$ par $-b'$ : $a$, $a'$ et le produit $bb'$ ne changent pas, donc **$\kappa$ et $\Delta$ sont les mêmes**. Ainsi, pour $A$ et $B$ dans $\lbrace Q,Q^\tau\rbrace$,

$$D^{-1}\rho(A)=\rho(A)^{-1}\Delta,\qquad \rho(B)^{-1}D=\bigl(D^{-1}\rho(B)\bigr)^{-1}=\Delta^{-1}\rho(B).$$

Comme $\Delta$ et $\rho(T^m)$ sont diagonales, elles commutent, et

$$D^{-1}\rho(A)\rho(T^m)\rho(B)^{-1}D=\rho(A)^{-1}\Delta\thinspace \rho(T^m)\thinspace \Delta^{-1}\rho(B)=\rho(A^{-1}T^mB).\qquad∎$$

**Les quatre formes de blocs.** Le tableau de la partie 2 donne le bloc $U$ avant le coup et le bloc $V$ après :

| Sens de $n$ | Sens de $-n$ | $U$ | $V$ | $A,B$ |
|---|---|---|---|---|
| direct | direct | $Q\thinspace T^m(Q^\tau)^{-1}$ | $Q^{-1}T^mQ^\tau$ | $Q, Q^\tau$ |
| direct | inverse | $Q\thinspace T^mQ^{-1}$ | $Q^{-1}T^mQ$ | $Q, Q$ |
| inverse | direct | $Q^\tau T^m(Q^\tau)^{-1}$ | $(Q^\tau)^{-1}T^mQ^\tau$ | $Q^\tau, Q^\tau$ |
| inverse | inverse | $Q^\tau T^mQ^{-1}$ | $(Q^\tau)^{-1}T^mQ$ | $Q^\tau, Q$ |

Dans les quatre cas $U=AT^mB^{-1}$ et $V=A^{-1}T^mB$, donc $V=\varphi(U)$ avec **le même $\kappa$ pour tous les blocs**.

> **Proposition 7.** Si le coup 2 mène d'une suite de matrice $g$ à une suite de matrice $h$, alors $(g,h)$ est simple.

*Preuve.* On a $`g=U_0T^{d_1}U_1\cdots T^{d_k}U_k`$, et $`h=V_0T^{d_1}V_1\cdots T^{d_k}V_k=\varphi(g)`$, car $`\varphi`$ est un homomorphisme qui fixe $`T`$. Les facteurs $`T^{d_j}`$ sont dans $`P`$. On découpe chaque bloc :

$$U=(A\thinspace T^mA^{-1})\thinspace (AB^{-1}).$$

Le lemme 6 s'applique aux deux facteurs (avec $B=A$, puis avec $m=0$) : ils sont dans $G_\kappa$.

- Le premier est de trace 2, donc dans $P$.
- Le second est $z=AB^{-1}$, et $\varphi(z)=A^{-1}B$. Si $A=B$, $z=1$. Sinon $B=A^\tau$, et $z^\tau=(B^{-1})^\tau A^\tau=(B^\tau)^{-1}A^\tau=A^{-1}B=\varphi(z)$ : c'est une brique. ∎

## 4. Le coup 1 est simple (théorème 7.10 de l'article)

**L'énoncé de l'article.** On donne des suites $`n_0,\ldots,n_k`$ et des entiers $`d_1,\ldots,d_k`$. Le coup mène de $`(n_0,d_1,n_1,\ldots,d_k,n_k)`$ à $`(n_k,d_k,\ldots,n_1,d_1,n_0)`$, où chaque $`n_i`$ peut être remplacée par $`n_i^\ast`$, de la même façon des deux côtés. L'hypothèse est que deux suites quelconques forment une « paire pivot ». Avec le coefficient $`\alpha_i`$ de l'article, cela s'écrit $`\alpha_i'\alpha_j=\alpha_i\alpha_j'`$.

> **Proposition 8.** Si le coup 1 mène d'une suite de matrice $g$ à une suite de matrice $h$, alors $(g,h^\tau)$ est simple.

*Preuve.* Soit $`x_i`$ la matrice du morceau $`i`$, et $`b_i`$ le coefficient haut droite de $`\rho(x_i)`$. On a $`\alpha_i=\pm\delta b_i`$, donc la condition devient $`b_i'b_j=b_ib_j'`$.

- **Si $`b_i\ne0`$ :** le couple $`(x_i,x_i^\tau)`$ est compatible, de rapport $`\kappa=-b_i'/b_i`$, et $`\kappa\kappa'=1`$. La condition dit que ce rapport est le même pour tous ces morceaux.
- **Si $b_i=0$ :** alors $aa'=1$ et $x_i=\pm T^k$ (note B, preuve du lemme 2). Ce morceau est fixé par $\tau$ et par $\varphi$, quel que soit $\kappa$. Il est dans $P$.
- **Si tous les $b_i$ sont nuls,** $g$ est une puissance de $T$ et il n'y a pas de nœud.
- **Remplacer $`n_i`$ par $`n_i^\ast`$** change $`x_i`$ en $`x_i^{-1}`$ et $`b_i`$ en $`-b_i`$ : le rapport ne change pas.

Donc $`\varphi(x_i)=x_i^\tau`$ pour tout $`i`$, avec un même $`\kappa`$. Si $`g=x_0T^{d_1}x_1\cdots T^{d_k}x_k`$, alors $`h=x_kT^{d_k}\cdots T^{d_1}x_0`$, et

$$h^\tau=x_0^\tau T^{d_1}x_1^\tau\cdots T^{d_k}x_k^\tau=\varphi(g).\qquad∎$$

*Remarque.* L'article écrit $n_0\sim n_1\sim\cdots\sim n_k$ et ne définit cette relation que pour $\alpha\ne0$. Si un morceau a $\alpha=0$, il faut demander la condition pour **toutes** les paires, comme dans le lemme 6.3(2) de l'article. Sinon le polynôme change en général (voir la preuve pour 943).

## 5. La stabilité, et le théorème d'obstruction

> **Lemme 9.** Si $(g,h)$ est simple pour $\kappa$, alors $(g^\tau,h^\tau)$ et $(h,g)$ sont simples pour $\kappa^{-1}$.

*Preuve.* **Pour $\tau$.** Il existe une matrice diagonale $R$, la même pour tout $x$, telle que $\rho(x^\tau)=R\thinspace {}^t\rho(x)R^{-1}$. En transposant $\rho(y)=\pm D^{-1}\rho(x)D$, on obtient $\rho(y^\tau)=\pm D\rho(x^\tau)D^{-1}$ : le rapport devient $\kappa^{-1}$. L'ordre des facteurs est renversé. Un facteur $(x,T^ix^\tau T^j)$ devient $(x^\tau,T^jxT^i)$, qui est la brique de $x^\tau$. Un facteur de $P$ reste dans $P$, car $\tau$ conserve la trace. **Pour l'échange.** Le rapport devient $\kappa^{-1}$ et l'ordre ne change pas. Si $y=T^ix^\tau T^j$, alors $x=T^{-j}y^\tau T^{-i}$ : c'est la brique de $y$. Et $x$, $y$ ont la même trace. ∎

> **Lemme 10.** Soient $g,h$ des matrices de p/q et p/q′ ayant la même trace, donc la même diagonale par $\rho$ si les nœuds sont jumeaux. Le résultat du test (« $g$ et $h^\tau$ ont la même classe dans $H$ ») ne change pas si l'on remplace $g$ par $T^igT^j$ et $h$ par $T^khT^l$, avec $i+j=k+l$.

*Preuve.* La nouvelle valeur de $t$ est $t+k-i$. Comme $k-i$ est entier, $\Gamma_t$ et $H$ ne changent pas. Écrivons $j=e-i$ et $l=e-k$. Dans $\Gamma_t$, qui contient $T$, $T^igT^{e-i}$ a la classe de $gT^e$, et $(T^khT^{e-k})^\tau=T^{e-k}h^\tau T^k$ a la classe de $h^\tau T^e$. La différence des classes ne change donc pas. ∎

> **Théorème 11.** Soient p/q et p/q′ deux jumeaux, de matrices $g$ et $h$. Si le test répond « classes différentes » pour q′ et aussi pour son inverse modulo $p$, alors aucun des deux coups ne mène d'un nœud à l'autre, dans aucun sens.

*Preuve.* Un nœud a pour matrices, au signe et aux puissances de $`T`$ près, $`g`$ et $`g^\tau`$ : les deux fractions p/q et p/q⁻¹. Supposons qu'un coup relie les deux nœuds. Par les propositions 7 et 8, il existe un couple simple $`(g_1,h_1)`$, où $`g_1`$ est une matrice d'un nœud et $`h_1`$ une matrice de l'autre. Par le lemme 9 (échange), on peut supposer que $`g_1`$ vient du premier nœud. Il reste quatre cas :

| $g_1$ | $h_1$ | Couple simple obtenu |
|---|---|---|
| $g$ | $h$ | $(g,h)$ |
| $g$ | $h^\tau$ | $(g,h^\tau)$ |
| $g^\tau$ | $h$ | $(g,h^\tau)$, en appliquant $\tau$ (lemme 9) |
| $g^\tau$ | $h^\tau$ | $(g,h)$, en appliquant $\tau$ (lemme 9) |

Donc $(g,h)$ ou $(g,h^\tau)$ est simple, aux puissances de $T$ près. Par le théorème 5 de la note B et le lemme 10, le test répond « même classe » dans l'une des deux orientations. C'est une contradiction. ∎

## 6. Le test exact, sans topologie

La première version parlait de graphe et de surface. Voici une preuve purement algébrique, qui traite les points elliptiques sans convention particulière.

Soit $\Gamma=\Gamma_t$, soit $X=\Gamma\backslash G$ l'ensemble fini de ses classes, sur lequel $G$ agit à droite, et soit $o$ la classe de base. On pose $R=ST$ ; on a $S^2=R^3=-1$. Une **face** est un cycle de $T$ dans $X$. Soit $E$ l'espace des fonctions $s:X\to\mathbb Q$ telles que

$$s(xS)=-s(x) \text{ pour tout }x,\qquad \sum_{x\in F}s(x)=0 \text{ pour toute face }F.$$

> **Lemme 12.** Toute fonction $s\in E$ définit un homomorphisme $\chi:H\to\mathbb Q$, et tout homomorphisme $H\to\mathbb Q$ vient d'au moins une fonction $s\in E$. Si $\gamma\in\Gamma$ est un mot en $S,T,T^{-1}$, alors $\chi(\gamma)$ est la somme des $s(x)$ sur les pas du chemin de $\gamma$ partant de $o$ : un pas $S$ ou $T$ partant de $x$ compte $s(x)$, et un pas $T^{-1}$ arrivant en $x$ compte $-s(x)$.

*Preuve.* **De χ vers s.** Soit $`\chi:\Gamma\to\mathbb Q`$ un homomorphisme nul sur $`P`$. Choisissons un représentant $`r_x`$ de chaque classe, avec $`r_o=1`$, et posons $`c(x,w)=\chi(r_xw\thinspace r_{xw}^{-1})`$ pour $`w\in G`$. Alors

$$c(x,vw)=c(x,v)+c(xv,w),\qquad c(o,\gamma)=\chi(\gamma) \text{ si }\gamma\in\Gamma,\qquad c(x,-1)=\chi(-1)=0.$$

*Annuler les pas R.* On a $c(x,R)+c(xR,R)+c(xR^2,R)=c(x,R^3)=0$. Les cycles de $R$ dans $X$ sont de longueur 3 ou 1.
- Longueur 3 : la somme des trois valeurs est nulle. Il existe donc $\beta$ sur ce cycle avec $c(x,R)+\beta(x)-\beta(xR)=0$.
- Longueur 1 (stabilisateur d'ordre 3) : $3c(x,R)=0$, donc $c(x,R)=0$ dans $\mathbb Q$. Il n'y a rien à corriger.

On remplace $c(x,w)$ par $c(x,w)+\beta(x)-\beta(xw)$. Les relations restent vraies, les valeurs sur les chemins fermés ne changent pas, et maintenant $c(x,R)=0$ partout.

*Définir s.* Posons $s(x)=c(x,S)$. Alors $s(x)+s(xS)=c(x,S^2)=0$. Si $xS=x$ (stabilisateur d'ordre 2), cela donne $2s(x)=0$, donc $s(x)=0$. Ensuite $0=c(xS,R)=s(xS)+c(xS^2,T)=-s(x)+c(x,T)$, car $-1$ agit trivialement : donc $c(x,T)=s(x)$. Enfin, si la face de $x$ est de longueur $w$, alors $r_xT^wr_x^{-1}\in P$, donc la somme de $s$ sur la face est nulle. Ainsi $s\in E$, et la formule du lemme est vraie.

**De s vers χ.** Soit $s\in E$. On pose $c(x,S)=c(x,T)=s(x)$. Le long de $S^2$, la somme est $s(x)+s(xS)=0$. Le long de $ST$, elle est aussi $s(x)+s(xS)=0$, donc elle est nulle le long de $(ST)^3$. Comme $G/\pm1$ est présenté par $S^2=(ST)^3=1$, $c$ est bien défini sur $X\times G$, et $\chi(\gamma)=c(o,\gamma)$ est un homomorphisme. Il est nul sur $P$ : un élément de $P$ s'écrit $\pm yvy^{-1}$, avec $y\in G$ et $v$ une puissance de $S$, de $R$ ou de $T$. Alors $\chi=c(x,v)$ avec $x=oy$ fixé par $v$. Pour $v=S$, c'est $s(x)=0$ ; pour $v=R^{\pm1}$, c'est $0$ ; pour $v=T^k$, $k$ est un multiple de la longueur de la face, et c'est un multiple de la somme sur la face, donc $0$. ∎

*Remarque.* Plusieurs fonctions $s$ peuvent donner le même $\chi$. Cela ne gêne pas la suite.

> **Théorème 13.** Soit $f(x)$ le nombre de pas $S$ ou $T$ partant de $x$, moins le nombre de pas $T^{-1}$ arrivant en $x$, dans le chemin de $g$, diminué du même nombre pour $h^\tau$. Les classes de $g$ et $h^\tau$ sont égales dans $H\otimes\mathbb Q$ si et seulement s'il existe un nombre $n_F$ pour chaque face $F$ avec
> $$f(x)-f(xS)=n_{F(x)}-n_{F(xS)}\quad\text{pour tout }x\in X.$$

*Preuve.* Les classes sont égales dans $H\otimes\mathbb Q$ si et seulement si $\chi(g)=\chi(h^\tau)$ pour tout $\chi$, c'est-à-dire, par le lemme 12, si $\sum_xf(x)s(x)=0$ pour tout $s\in E$. L'espace $E$ est défini par des équations linéaires. Donc $f$ s'annule sur $E$ si et seulement si $f$ est une combinaison de ces équations :

$$f=\sum_Fn_F\mathbf 1_F+\sum_x\lambda_x(\mathbf 1_x+\mathbf 1_{xS}).$$

La seconde somme peut être n'importe quelle fonction $`k`$ avec $`k(x)=k(xS)`$. La condition dit donc que $`f(x)-n_{F(x)}`$ prend la même valeur en $`x`$ et en $`xS`$. C'est l'équation annoncée. Si $`xS=x`$, elle est vide, et le programme la saute à juste titre. ∎

**Le programme.** Il fixe $`n_F=0`$ sur la face de $`o`$ et propage l'équation de face en face. Toutes les faces sont atteintes, car $`S`$ et $`T`$ engendrent $`G`$. Une contradiction prouve que les classes sont différentes dans $`H\otimes\mathbb Q`$, donc dans $`H`$. Le calcul n'emploie que des entiers. Les classes de $`X`$ sont représentées par la forme normale d'Hermite de la matrice entière $`b\thinspace T^tx`$, où $`t=n/b`$ ; leur nombre est comparé à la formule $`b^2\prod_{\ell\mid b}(1+1/\ell)`$.

## 7. Les résultats

On teste les 32 793 couples de jumeaux avec $p<20000$. Un couple est **bloqué** si les deux orientations donnent des classes différentes.

| Couples | Bloqués | Non bloqués |
|---|---|---|
| construits sans retournement : 27 405 | **0** | 27 405 |
| construits avec retournement : 5 387 | 1 014 | 4 373 |
| 13671, sans construction connue | 1 | 0 |

Les coups conservent le polynôme de Jones. Une suite de coups reste donc dans un même groupe de jumeaux. Un groupe est **non relié** si, en ne gardant que les couples non bloqués, il se coupe en plusieurs morceaux : aucune suite de coups ne relie alors tous ses nœuds.

| Déterminant | Groupes | Non reliés |
|---|---|---|
| moins de 900 | 223 | **0** |
| 900 à 4 999 | 3 703 | **77** |
| 5 000 à 19 999 | 28 046 | **851** |

Sous 900, aucun : c'est cohérent avec la vérification de Lawrence et Rosenstein. De 900 à 4 999, notre recherche de coups n'avait pas su expliquer 80 groupes ; les 77 en font tous partie. Les trois autres, 2295, 3051 et 4185, restent indécis.

**Conclusion.** Si le théorème 11 et le recensement sont corrects, la conjecture 7.13 échoue pour au moins 928 groupes sous 20 000. Le premier est 943, le seul entièrement vérifié par Lean.

**De quoi dépend cette conclusion ?** L'égalité des polynômes est certifiée exactement. Un groupe pourrait seulement être relié par un jumeau absent de la liste : cela dépend de l'exhaustivité du recensement, établie par deux programmes indépendants.

## 8. Les contrôles

- **De vrais coups.** `random_moves.py` fabrique 40 000 coups au hasard, 20 000 de chaque type, à partir des suites d'entiers seulement et sans utiliser cette théorie. Le test n'en bloque **aucun**. Il n'est pas vide pour autant : sur un premier lot de 6 000 coups, une des deux orientations donnait des classes différentes dans 3 705 cas.
- **Les constructions.** 27 405 couples ont une construction explicite sans retournement. Aucun n'est bloqué.
- **Un second programme.** 150 cas, dont 75 de chaque réponse, sont refaits par élimination linéaire. Accord : 150 sur 150.
- **Reproduction.** `sh run.sh` recalcule tout en deux minutes environ. Il s'arrête avec une erreur si `results.txt` diffère d'une ligne, si les 928 groupes diffèrent d'un fichier de référence (produit par la première version du programme), si un vrai coup est bloqué, ou si le second programme n'a pas exactement 150 accords sur 150. Une exécution complète a été faite dans un dossier neuf.
- **Même objet H.** Le quotient $`H`$ est exactement celui de la note B, partie 3 : $`\Gamma_t^{\mathrm{ab}}`$ par les classes de **tous** les éléments de trace $`0,\pm1,\pm2`$ de $`\Gamma_t`$, avec $`\Gamma_t\subset\mathrm{SL}_2(\mathbb Z)`$. Le lemme 12 décrit les homomorphismes $`\Gamma_t\to\mathbb Q`$ nuls sur ce même ensemble $`P`$. L'élément $`-1`$, de trace $`-2`$, est dans $`P`$ : travailler dans $`\mathrm{SL}_2`$ ou $`\mathrm{PSL}_2`$ revient donc au même.

## 9. Relecture de la première version par ChatGPT

| Objection | Suite |
|---|---|
| Le programme fourni ne reproduisait pas le journal | **Fondée.** Le journal réunissait les sorties de deux versions : la première testait toujours les deux orientations, la seconde s'arrêtait dès qu'une orientation répondait « même classe ». Tout a été recalculé avec un seul programme. Les 928 groupes sont les mêmes |
| `cross.py` ne pouvait pas être relancé | **Fondée.** Chemins corrigés, module joint |
| Points elliptiques à traiter | Partie 6 : preuve algébrique, sans complexe cellulaire |
| Coup 2 à détailler | Partie 3 : preuve complète, quatre formes de blocs |
| Coup 1 : puissances de $T$ et morceaux dégénérés | Partie 4 |
| Stabilité sous $\tau$ | Lemmes 9 et 10, théorème 11 |
| Transport vers les groupes de la note E, quatre orientations en Lean | Fait : `Linked.sameSmall`, `orientations` |

**Des poids explicites.** Lean montre que, pour bloquer une orientation, il suffit d'un seul « poids » $s$ de la partie 6 qui donne deux sommes différentes. `weights.py` en construit un pour les 1 015 couples bloqués, dans les deux orientations, et le vérifie. Pour $p<9000$, il n'a que deux valeurs non nulles dans 532 cas sur 546 : l'obstruction se réduit alors à compter les passages sur une seule arête.

Aucune relecture humaine spécialisée.

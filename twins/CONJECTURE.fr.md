# Note B — Une brique et deux gestes : une conjecture sur les nœuds rationnels jumeaux

*[English version](CONJECTURE.md)* · *Olivier Cedrati et Claude (Anthropic), 27 décembre 2026.*

**Statut : conjecture, soutenue par des calculs. Seuls les énoncés appelés « lemme » ou « théorème » sont démontrés. Relue par des IA seulement.** Les notations sont celles de la [note A](THEOREM.fr.md).

Lawrence et Rosenstein ([arXiv:2105.13897](https://arxiv.org/abs/2105.13897), conjecture 7.13) proposaient deux gestes pour obtenir tous les jumeaux. Le couple 943/173 et 943/196 montre qu'ils ne suffisent pas ([preuve](../PROOF.md)). Voici ce qui pourrait les remplacer.

## 1. Les couples compatibles

Un **couple compatible** de rapport $`\kappa\in K`$, $`\kappa\ne0`$, est un couple $`(x,y)`$ d'éléments de $`\mathrm{SL}_2(\mathbb Z)`$, vus au signe près, avec

$$\rho(y)=\pm D^{-1}\rho(x)D,\qquad D=\begin{pmatrix}1&0 \cr 0&\kappa\end{pmatrix}.$$

> **Lemme 2.** Soient $x,y$ de coefficients bas gauches non nuls. Le couple $(x,y)$ est compatible si et seulement si $\rho(x)$ et $\rho(y)$ ont la même diagonale, au signe près. Dans ce cas $\kappa\kappa'=1$.

*Preuve.* Tout se passe dans le corps $K=\mathbb Q(u)$. Une conjugaison par $D$ ne change pas la diagonale : c'est un sens. Pour l'autre, on change au besoin le signe de $y$, et on écrit

$$\rho(x)=\begin{pmatrix}a&b_x \cr Nb_x'&a'\end{pmatrix},\qquad\rho(y)=\begin{pmatrix}a&b_y \cr Nb_y'&a'\end{pmatrix}.$$

- **$b_x$ n'est pas nul, donc le quotient a un sens.** Si $b_x=0$, alors $aa'=1$. Or $J(x)=-\delta a'$ et $J(x)'=\delta a$ sont des polynômes de Laurent, d'après (B), et leur produit $-\delta^2$ a un zéro double en $u=1$. L'échange de $u$ et $u^{-1}$ conserve l'ordre du zéro en $u=1$. Chacun des deux a donc un zéro simple, et $J(x)$ s'annule en $u=1$. C'est impossible, car il y vaut le coefficient bas gauche de $x$. De même $b_y\ne0$.
- **Le rapport.** Les déterminants valent 1, donc $Nb_xb_x'=aa'-1=Nb_yb_y'$. Comme $N\ne0$ dans $K$, on a $b_xb_x'=b_yb_y'$. On pose $\kappa=b_y/b_x$. L'apostrophe est un automorphisme de corps, donc $\kappa'=b_y'/b_x'=b_x/b_y=\kappa^{-1}$.
- **Conclusion.** $`D^{-1}\rho(x)D=\begin{pmatrix}a&\kappa b_x \cr \kappa^{-1}Nb_x'&a'\end{pmatrix}`$. On a $`\kappa b_x=b_y`$ et $`\kappa^{-1}b_x'=\kappa'b_x'=b_y'`$ : c'est $`\rho(y)`$. ∎

Avec la note A (étapes 1 à 3), deux nœuds rationnels ont le même polynôme de Jones exactement quand leurs matrices forment un couple compatible, après un ajustement $h\mapsto hT^k$.

## 2. La brique et les deux gestes

L'opération $\tau$ échange les deux coefficients diagonaux :

$$\begin{pmatrix}a&b \cr c&d\end{pmatrix}^\tau=\begin{pmatrix}d&b \cr c&a\end{pmatrix}.$$

Elle fixe $S$ et $T$ et renverse les produits : $(xy)^\tau=y^\tau x^\tau$. C'est la lecture du mot à l'envers. De plus, $\rho(x^\tau)$ a la même diagonale que $\rho(x)$. En effet, il existe une opération sur les matrices qui renverse les produits et fixe $\rho(S)$ et $\rho(T)$ : transposer, puis conjuguer par une matrice diagonale. Elle envoie $\rho(x)$ sur $\rho(x^\tau)$ et garde la diagonale.

- **La brique** : $(x,x^\tau)$. On permet partout des puissances de $T$ à gauche et à droite, pourvu que le couple reste compatible. Le couple $(T,T)$ en est un cas particulier.
- **Assembler** : de $(x_1,y_1)$ et $(x_2,y_2)$ de *même* rapport $\kappa$, passer à $(x_1x_2,\thinspace y_1y_2)$.
- **Retourner** : de $(x,y)$, passer à $(x,y^\tau)$. Le rapport change en général, ce qui ouvre de nouveaux assemblages.

Ces gestes ne produisent que des couples compatibles : même conjugaison pour « assembler », lemme 2 pour « retourner ».

> **Conjecture.** Tout couple de nœuds rationnels jumeaux s'obtient à partir de la brique par un nombre fini d'assemblages et de retournements.

**Exemple.** Pour 1457/222 et 1457/253 : on assemble les briques 52/9 et 13/2, on retourne, puis on assemble avec la brique 658/559.

Les morceaux peuvent être **plus gros que le nœud final**. Il n'y a donc pas de borne connue pour la recherche : ne pas trouver une construction ne réfute pas la conjecture.

## 3. Pourquoi « retourner » est indispensable

Soit $`G=\mathrm{SL}_2(\mathbb Z)`$. On fixe $`\kappa`$ avec $`\kappa\kappa'=1`$. Soit $`G_\kappa`$ l'ensemble des $`x\in G`$ pour lesquels il existe $`\varphi(x)\in G`$ avec $`\rho(\varphi(x))=D^{-1}\rho(x)D`$.

**$\varphi$ est bien défini.** Si $\rho(z)=1$, alors $J(z)=-\delta$ s'annule en $u=1$, donc $z=\pm T^k$ d'après (B), puis $z=1$ en regardant $\rho$. Donc $\rho$ est injective, $\varphi(x)$ est unique, $G_\kappa$ est un groupe, et $\varphi$ respecte les produits. Comme $\rho(T)$ est diagonale, $\varphi(T)=T$.

> **Lemme 3.** Il existe un rationnel $`t`$ tel que $`\varphi(x)=T^txT^{-t}`$ pour tout $`x\in G_\kappa`$, où $`T^t=\begin{pmatrix}1&t \cr 0&1\end{pmatrix}`$.

*Preuve.*

**Étape 1, un élément.** La conjugaison conserve $`\mathrm{tr}\thinspace \rho(x)`$. Par (A), $`\mathrm{tr}\thinspace \varphi(x)=\mathrm{tr}\thinspace x`$. De même pour $`xT`$, car $`\varphi(xT)=\varphi(x)T`$. Comme $`\mathrm{tr}\thinspace (xT)-\mathrm{tr}\thinspace (x)=c`$, le coefficient $`c`$ est conservé. Soit $`x=\begin{pmatrix}a&b \cr c&d\end{pmatrix}`$ avec $`c\ne0`$, et soit $`a+tc`$ le coefficient haut gauche de $`\varphi(x)`$, ce qui définit $`t=t_x\in\mathbb Q`$. La trace impose $`d-tc`$ en bas à droite, et le déterminant impose le dernier coefficient. D'autre part

$$T^txT^{-t}=\begin{pmatrix}a+tc&\ast \cr c&d-tc\end{pmatrix}$$

a le même déterminant : c'est $\varphi(x)$.

**Étape 2, le même $`t`$ pour tous.** Soient $`x_i=\begin{pmatrix}a_i&b_i \cr c_i&d_i\end{pmatrix}`$, $`i=1,2`$, avec $`c_i\ne0`$, et $`t_i=t_{x_i}`$. Soit $`E=\begin{pmatrix}0&1 \cr 0&0\end{pmatrix}`$, de sorte que $`T^n=1+nE`$. Alors

$$\mathrm{tr}\thinspace (x_1T^nx_2)=\mathrm{tr}\thinspace (x_1x_2)+n\mathrm{tr}\thinspace (Ex_2x_1).$$

Or $\mathrm{tr}\thinspace (EM)$ est le coefficient bas gauche de $M$, et celui de $x_2x_1$ est $c_2a_1+d_2c_1$. Donc

$$\mathrm{tr}\thinspace (x_1T^nx_2)=\mathrm{tr}\thinspace (x_1x_2)+n\thinspace (c_2a_1+d_2c_1).$$

Pour $\varphi(x_1),\varphi(x_2)$, on remplace $a_1$ par $a_1+t_1c_1$ et $d_2$ par $d_2-t_2c_2$. Le coefficient de $n$ devient

$$c_2(a_1+t_1c_1)+(d_2-t_2c_2)c_1=(c_2a_1+d_2c_1)+(t_1-t_2)\thinspace c_1c_2.$$

Mais $\varphi(x_1)T^n\varphi(x_2)=\varphi(x_1T^nx_2)$ a la même trace que $x_1T^nx_2$, pour tout entier $n$. Les coefficients de $n$ sont donc égaux : $(t_1-t_2)c_1c_2=0$, d'où $t_1=t_2$.

**Étape 3, les éléments avec $c=0$.** Ce sont les $\pm T^k$. Ils sont fixés par $\varphi$ et par la conjugaison par $T^t$. ∎

**Le groupe Γₜ.** Soit $\Gamma_t=\lbrace x\in G: T^txT^{-t}\in G\rbrace $. C'est un sous-groupe d'indice fini de $G$, et il contient $G_\kappa$ d'après le lemme 3.

> **Lemme 4.** La formule $\psi(x)=(T^txT^{-t})^\tau$ définit une bijection de $\Gamma_t$ dans lui-même, égale à son inverse, qui renverse les produits. De plus $\psi(x)$ a la même trace que $x$.

*Preuve.* Soit $x\in\Gamma_t$. Alors $T^txT^{-t}\in G$, donc $\psi(x)\in G$. Comme $\tau$ fixe $T^t$ et renverse les produits, y compris pour des matrices rationnelles, $\psi(x)=T^{-t}x^\tau T^t$. Donc $T^t\psi(x)T^{-t}=x^\tau\in G$ : ainsi $\psi(x)\in\Gamma_t$. Puis $\psi(\psi(x))=(T^t\psi(x)T^{-t})^\tau=(x^\tau)^\tau=x$. La conjugaison conserve l'ordre des produits et $\tau$ le renverse. Les deux conservent la trace. ∎

**L'homologie.** Soit $P$ l'ensemble des $x\in\Gamma_t$ de trace $0,\pm1$ ou $\pm2$ : ce sont $\pm1$, les éléments elliptiques et les éléments paraboliques. On pose

$$H=\Gamma_t^{\mathrm{ab}}/\langle\text{classes des éléments de }P\rangle.$$

**La preuve qui suit n'utilise que cette définition algébrique.** L'interprétation géométrique n'est pas nécessaire ; la voici. $\Gamma_t$ agit sur le demi-plan complété par ses pointes. Les éléments de $P$ sont exactement ceux qui y fixent un point : trace $0,\pm1$ pour un point intérieur, $\pm2$ pour une pointe, et $\pm1$ partout. Le théorème d'Armstrong dit que le groupe fondamental du quotient s'obtient en tuant ces éléments. Donc $H=H_1(X_t;\mathbb Z)$, où $X_t$ est la surface compactifiée.

**$\psi$ agit sur $H$.** Un anti-automorphisme de $\Gamma_t$ induit un automorphisme de $\Gamma_t^{\mathrm{ab}}$, car l'ordre des facteurs n'y compte pas. Par le lemme 4, $\psi$ conserve la trace, donc $\psi(P)=P$. Il passe donc au quotient $H$.

> **Théorème 5.** Soit $(g,h)$ un produit de couples de même rapport $\kappa$, dont chaque facteur est
> - ou bien une brique, avec éventuelles puissances de $T$,
> - ou bien un couple compatible dont le premier terme est de trace $0,\pm1,\pm2$.
>
> Alors $g$ et $h^\tau$ ont la même classe dans $H$.

*Preuve.* Tous les premiers termes $x_i$ sont dans $G_\kappa\subset\Gamma_t$, avec le même $t$. Pour chacun, montrons $[\psi(x_i)]=[x_i]$.

- **Trace $0,\pm1,\pm2$ :** $x_i$ et $\psi(x_i)$ sont dans $P$, donc de classe nulle. Cela couvre aussi le cas $c=0$.
- **Brique avec $c\ne0$ :** $\varphi(x)=\pm T^{i}x^\tau T^j$. Le premier coefficient diagonal de $\rho$ est multiplié par $\pm u^{i+j}$, et il n'est pas nul puisque $J(x)\ne0$ ; il doit rester le même, donc $i+j=0$. Alors $\psi(x)=\varphi(x)^\tau=\pm T^{-i}xT^{i}$, qui a la classe de $x$, car $T\in\Gamma_t$ et $[-1]=0$.

Comme $h=\pm\varphi(g)$, on a $[h^\tau]=[\psi(g)]=\sum[\psi(x_i)]=\sum[x_i]=[g]$. ∎

**Portée.** Le théorème 5 ne concerne que ces facteurs. Il est faux pour un produit de couples compatibles quelconques : le couple 943 est lui-même compatible, et ses classes sont différentes. Ce n'est pas une classification des produits de rapport constant.

**Application à 943.** D'après la note A, il n'y a que ce couple à étudier, avec deux orientations selon qu'on écrit le second nœud 943/196 ou 943/255 (car $196\cdot255\equiv1$ modulo 943).

| Orientation | $\lvert t\rvert$ | Indice de Γₜ | Genre | Classes de g et h^τ |
|---|---|---|---|---|
| 173 → 196 | 1/41 | 1722 | 123 | différentes |
| 173 → 255 | 2/23 | 552 | 35 | différentes |

Donc 943 ne s'obtient par aucun assemblage sans retournement, quelle qu'en soit la longueur, même en ajoutant les briques de trace $0,\pm1,\pm2$.

**Ce que calcule le programme.** Le groupe $`\mathrm{SL}_2(\mathbb Z)/\pm1`$ est présenté par $`S^2=(ST)^3=1`$. On énumère les $`m`$ classes de $`\Gamma_t\backslash G`$, et on associe une inconnue à chaque paire (classe, générateur $`S`$ ou $`T`$). Pour chaque classe de départ, les relations $`S^2`$ et $`(ST)^3`$ donnent une équation : c'est la méthode de Reidemeister–Schreier. On ajoute une équation par pointe : la somme le long de chaque cycle de $`T`$ est nulle. Les points elliptiques sont traités par les mêmes équations, car $`2`$ et $`3`$ sont inversibles modulo le nombre premier choisi. Une solution est un homomorphisme $`H\to\mathbb F_\ell`$. Les classes de $`g`$ et $`h^\tau`$ sont différentes dès qu'une solution les distingue, et cela entraîne qu'elles sont différentes sur les entiers.

**Contrôles.** Le genre obtenu coïncide avec celui de la formule de Riemann–Hurwitz, calculé à part. Deux programmes écrits séparément, `homcheck.py` (modulo 10007) et `homcheck_first.py` (modulo 32749), donnent les mêmes indices, genres et conclusions. Ils suivent la même méthode.

## 4. Le recensement : règles exactes

Pour qu'un tiers puisse contrôler aussi les **absences**, voici ce qui est énuméré.

1. **Les nœuds.** Tous les $p$ impairs avec $3\le p<20000$, et tous les $q$ avec $1\le q<p$ et $\mathrm{pgcd}(p,q)=1$.
2. **Un seul représentant.** Les valeurs $q, q^{-1}, -q, -q^{-1}$ modulo $p$ désignent le même nœud ou son miroir. On garde la plus petite. Cela donne 20 278 562 nœuds, au miroir près.
3. **La comparaison.** Deux nœuds de même $p$ sont jumeaux si leurs polynômes sont égaux à une unité $\pm u^k$ près, directement ou après passage au miroir de l'un d'eux. Comparer à $p$ égal suffit, car $p$ est la valeur absolue de $J$ en $u=1$.
4. **La notation.** Une ligne `p q1 -q2` signifie : p/q1 et le miroir de p/q2.
5. **Le compte.** Un groupe de $n$ nœuds compte pour $n(n-1)/2$ couples. Il y a 31 972 groupes et 32 793 couples.

**Pourquoi aucun jumeau ne peut être manqué, si le programme est correct.** Les polynômes sont comparés par leur valeur en un point, modulo un grand nombre premier. Deux polynômes égaux ont toujours la même valeur : ce test peut créer un faux jumeau, jamais en perdre un vrai. Deux points demandent un contrôle, désormais fait par les programmes :

- **Division par zéro.** Les comparaisons à une unité près utilisent un quotient. Les programmes s'arrêtent ou le signalent si une valeur est nulle. Il n'y en a aucune.
- **Fenêtre des exposants.** Le nœud est donné par un mot $ST^{a_1}ST^{a_2}\cdots S$. Chaque coefficient de $\rho(S)$ est de degré au plus 1, en $u$ comme en $u^{-1}$, et $\rho(T^a)$ de degré $\lvert a\rvert$. Soit $D$ la somme des $\lvert a_i\rvert$ plus le nombre de lettres $S$. Les exposants de $J$ sont alors entre $-D-1$ et $D+1$, et le décalage $k$ entre deux polynômes vérifie $\lvert k\rvert\le2D+2$. Le maximum rencontré est $D=19\thinspace 991$, soit $\lvert k\rvert\le39\thinspace 984$. La table va jusqu'à $200\thinspace 000$.

**Deux recensements indépendants.**

| | `census.c` et `same_jones.cpp` | `census2.cpp` |
|---|---|---|
| Formule | crochet de Kauffman, puis matrices | matrices de la note A |
| Nombre premier | $2^{61}-1$ | $2^{64}-59$ |
| Tri préalable | aucun | théorème 1 |
| Nœuds, au miroir près | 20 278 562 | 20 278 562 |
| Couples trouvés | 32 793 | 32 793 |

Les deux listes sont identiques. Sous 900, on retrouve les 223 groupes de l'article de Lawrence et Rosenstein.

**Et les faux jumeaux ?** Les 32 793 égalités sont confirmées par des polynômes exacts, à coefficients entiers : 32 792 par leur construction, et 13671 par une comparaison directe.

## 5. Les constructions

- **p < 5000** : 4034 couples construits sur 4034.
- **5000 ≤ p < 20000** : 28 758 couples construits sur 28 759.

Le programme [`search.cpp`](search.cpp) *trouve* les constructions, avec des valeurs modulo $2^{61}-1$. Chaque construction est ensuite revérifiée par `verify.py`, qui n'emploie que des entiers et des polynômes exacts. Exécution complète : 32 792 arbres acceptés, soit 85 353 feuilles, 52 561 assemblages et 6 410 retournements ([`journal.txt`](journal.txt)). Pour vérifier qu'il sait aussi refuser, on lui a soumis 1 722 arbres abîmés volontairement : tous sont refusés. On peut le lancer par tranches, par exemple `python3 verify.py constructions.txt.gz 0 5000`. Cela reste un indice expérimental, pas un argument de preuve.

**Le cas qui résiste : 13671/2180 et 13671/3575**, avec $13671=3^2\cdot7^2\cdot31$. Trois explications restent possibles : une recherche trop courte, une brique qui manque, ou une limite de la conjecture. Rien ne permet encore de trancher.

## 6. Ce qui reste ouvert

1. Prouver ou réfuter la conjecture.
2. Construire 13671, ou montrer qu'il est inaccessible.
3. Borner la taille des morceaux nécessaires, ce qui rendrait la question décidable couple par couple.

Les relectures, faites par des IA seulement, sont dans [`REVIEWS.md`](../REVIEWS.md) (en anglais).

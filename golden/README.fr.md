# Un nœud et une fraction, un même polynôme : la famille dorée

*[English version](README.md)* · *Olivier Cedrati et Claude (Anthropic), 28 décembre 2026.*

**Statut : un théorème, avec une preuve écrite, vérifié par Lean de bout en bout, avec sa réciproque. Relu par des IA seulement, pas encore par un spécialiste.** Nous ne l'avons pas trouvé dans la littérature, dans une recherche limitée : cela ne prouve pas qu'il est nouveau.

## En mots simples

Un nœud rationnel a un polynôme, son **polynôme de Jones**. Une fraction en a un autre, son **dénominateur quantique** (Morier-Genoud et Ovsienko). On sait qu'ils sont liés par le numérateur et le dénominateur d'une même fraction (§5). Ici, ils sont **le même polynôme**, chaque fois qu'une condition simple est vraie : la condition du nombre d'or.

<p align="center"><img src="../figures/golden_fr.svg" alt="Une matrice 2 par 2 : le polynôme de Jones du nœud est sur la diagonale, le dénominateur quantique d'une fraction sur l'antidiagonale. Quand a au carré plus a vaut 1 modulo s, ils coïncident. Exemple s = 11, a = 3 : les coefficients 1 2 2 2 2 1 1 sont les mêmes des deux côtés." width="860"></p>

Le nombre d'or $\varphi=1{,}618\ldots$ vérifie $\varphi^2=\varphi+1$, donc son inverse $x=1/\varphi$ vérifie $x^2+x=1$. Notre condition $a^2+a\equiv1 \pmod s$ dit que **$a$ joue le rôle de $1/\varphi$ modulo $s$**.

## 1. Le cadre

Nous utilisons les notations des [fichiers Lean](../lean/README.md). La [note A](../twins/THEOREM.fr.md) utilise une forme conjuguée de la même représentation.

- **Les matrices.** $`\rho`$ envoie les générateurs de $`\mathrm{SL}_2(\mathbb Z)`$ sur $`\rho(S)=\begin{pmatrix}0&-1\cr 1&0\end{pmatrix}`$ et $`\rho(T)=\begin{pmatrix}u&1\cr 0&u^{-1}\end{pmatrix}`$, à coefficients dans $`\mathbb Z[u,u^{-1}]`$.
- **La fraction $`a/s`$** donne la matrice entière $`\gamma_a=\begin{pmatrix}a&b\cr s&a^\ast\end{pmatrix}`$, où $`a^\ast`$ est l'inverse de $`a`$ modulo $`s`$, pris entre $`0`$ et $`s`$.
- **Le côté Jones.** $J(\gamma)=\mathrm{tr}\thinspace\rho(\gamma T)-u\thinspace\mathrm{tr}\thinspace\rho(\gamma)$. Pour $\gamma=\gamma_a$, c'est le polynôme de Jones du nœud rationnel $s/q$ avec $q=-a$, à une unité et un changement de variable près, d'après le théorème 4.2 de Lawrence et Rosenstein (la correspondance des formules est dans [`lean/Paper.lean`](../lean/Paper.lean)).
- **Le côté fraction.** $\Sigma(\gamma)$ est le coefficient en bas à gauche de $\rho(\gamma)$. Pour $\gamma=\gamma_a$, $\Sigma(\gamma_a)=u^{-N}S_{a/s}(u^2)$, où $S_{a/s}$ est le dénominateur quantique et $N$ son degré.

## 2. Le théorème

> **Théorème.** Soient $s\ge2$ et $0<a<s$ avec $a^2+a\equiv1 \pmod s$. Alors
> $$J(\gamma_a)=u^{-1}\thinspace\Sigma(\gamma_{a-1}).$$
> En mots : le polynôme de Jones du nœud $s/q$, $q=-a$, est le dénominateur quantique de la fraction $(a-1)/s$ : exactement $J(\gamma_a)=u^{-1-N}S_{(a-1)/s}(u^2)$, où $N$ est le degré de $S_{(a-1)/s}$.

> **Réciproque.** Si $J(\gamma_a)=\pm u^k\thinspace\Sigma(\gamma_{a-1})$ pour un signe et un entier $k$, alors $a^2+a\equiv1 \pmod s$.

**Exemple, $s=5$, $a=2$.** Le nœud est le nœud de huit. $J=u^3+u+u^{-1}+u^{-3}+u^{-5}$, et $\Sigma(\gamma_1)=u^4+u^2+1+u^{-2}+u^{-4}$, c'est-à-dire $1+q+q^2+q^3+q^4$, le dénominateur quantique de $1/5$.

**Exemple, $s=11$, $a=3$** (le schéma). Les coefficients sont $1,2,2,2,2,1,1$ des deux côtés.

**Quels $s$ ?** Ceux qui ont une racine dorée modulo $s$ : $5, 11, 19, 29, 31, 41, 55, 59, 61, 71, 79, 89, 95,\ldots$ Ce sont exactement les $s$ dont les facteurs premiers sont $\equiv\pm1 \pmod 5$, avec au plus un facteur $5$ : les nombres qui s'écrivent $t^2+tr-r^2$ avec $t,r$ premiers entre eux.

## 3. Pourquoi : vraiment le nombre d'or

La preuve a quatre étapes. Les étapes 1 et 2 sont des faits classiques.

1. **Une matrice dorée.** $`a^2+a\equiv1`$ veut dire $`a^\ast\equiv a+1`$, donc $`\gamma_a=\begin{pmatrix}a&b\cr s&a+1\end{pmatrix}`$. Composée avec une réflexion, cette matrice vérifie $`x^2+x-1=0`$ : ses valeurs propres sont $`1/\varphi`$ et $`-\varphi`$.
2. **Une seule matrice dorée, à symétrie près.** Toute matrice de ce type s'écrit $gU\bar g^{-1}$ avec $U=ST$, où la barre est la conjugaison par $\mathrm{diag}(1,-1)$. C'est le théorème de Latimer–MacDuffee, parce que l'anneau $\mathbb Z[\varphi]$ a un nombre de classes 1 et une unité de norme $-1$ ; nous le prouvons directement par une descente d'Euclide.
3. **Une relation dorée quantique.** Deux matrices explicites $K$ et $Q=\rho(U\bar U)$ vérifient $K+Q=I$. En $u=1$, c'est $F+F^2=I$ : la relation du nombre d'or elle-même.
4. **L'unitarité.** La représentation préserve une forme hermitienne (Squier, 1984). C'est ce qui fait passer le polynôme de la diagonale à l'antidiagonale de la matrice. Avec l'identité classique $\gamma_a\bar\gamma_a=-\gamma_{a-1}T^{-1}$, on obtient l'identité vectorielle
```math
\rho(\gamma_a)\begin{pmatrix}1\cr -\delta\end{pmatrix}=e_1+u^{-1}\rho(\gamma_{a-1})\thinspace e_1,\qquad \delta=u-u^{-1}.
```
Sa seconde ligne est le théorème. Sa première ligne donne un bonus sur les numérateurs.

**La réciproque** utilise l'argument de la note A, avec la barre $u\mapsto u^{-1}$ et sans dérivée. $\bar J-J$ vaut $\delta$ fois la trace de $\gamma_a$, et $\bar\Sigma-\Sigma$ vaut $\delta$ fois un polynôme égal à $(a-1)-(a-1)^\ast$ en $u=1$ (`Sig_bar`). En posant $u=1$ dans les quotients, on obtient $a+a^\ast\equiv(a-1)-(a-1)^\ast$ modulo $s$ ; en multipliant par $a(a-1)$, on obtient $a^2+a\equiv1$. Aucune normalisation n'est nécessaire.

## 4. Ce qui est prouvé, et comment

| Énoncé | Statut |
| --- | --- |
| Le théorème, pour tous $s$ et $a$, et pour n'importe quel mot qui représente les matrices | **Vérifié par Lean** : `golden_T`, `golden_any` dans [`lean/Golden.lean`](../lean/Golden.lean) |
| La réciproque, avec une unité $\pm u^k$ | **Vérifiée par Lean** : `golden_converse` |
| $\rho$ ne dépend que de la matrice (présentation $S^4=1$, $(ST)^3=S^2$ de $\mathrm{SL}_2(\mathbb Z)$) | **Vérifié par Lean** : [`lean/Presentation.lean`](../lean/Presentation.lean) |
| Les lemmes des étapes 2 à 4 | **Vérifiés par Lean** : [`lean/Doree.lean`](../lean/Doree.lean), [`lean/Twisted.lean`](../lean/Twisted.lean) |
| Exemples $s=5$, $s=11$, et $s=7$, $a=3$ où l'égalité est impossible | **Vérifiés par Lean** |
| $J$ est le polynôme de Jones | Théorème 4.2 de Lawrence et Rosenstein ; seule la correspondance des formules est en Lean |
| La réciproque dans le cas miroir ($J\sim\Sigma'$) | **Calculée** seulement |
| Les 789 couples dorés $(s,a)$ avec $s<3000$ | **Calculé** exactement (audit) ; le premier programme couvrait $s<1500$ et des $s$ au hasard jusqu'à $4\cdot10^6$ |
| Des $s$ au hasard jusqu'à environ $10^{12}$ | **Calculé** modulo le nombre premier $2^{61}-1$ en des points au hasard, pas exactement (audit) |

Axiomes : seulement `propext`, `Classical.choice`, `Quot.sound`. Sortie et SHA-256 dans [`lean/compilation_golden.log`](../lean/compilation_golden.log).

## 5. Ce qui était déjà connu

- **La condition.** $a(a+1)\equiv1$ veut aussi dire que les nœuds $s/a$ et $s/(a+1)$ sont le même nœud (Schubert). Donc $J_a=J_{a+1}$ est classique. Ce que nous n'avons pas trouvé, c'est l'égalité **croisée** : un polynôme de Jones égal au dénominateur quantique d'une autre fraction.
- **Les ingrédients** sont classiques : Latimer–MacDuffee, l'unitarité de la représentation de Burau par Squier, et la formule $J=qR+(1-q)S$ (Morier-Genoud et Ovsienko, prop. A.1, reprise par Kogiso et al. et Wakui), qui écrit le polynôme de Jones avec le numérateur et le dénominateur de la même fraction.
- **Une remarque, pas un résultat.** Pour tout $\gamma$, $J(\gamma)=\Sigma(\gamma U^{-1})-\Sigma(\gamma\bar U)$. C'est proche de la formule de Wakui, et nous ne la revendiquons pas.
- **La recherche bibliographique** (une vingtaine d'articles, voir [research/8-golden](../research/8-golden/)) n'a trouvé ni le théorème ni sa réciproque.

## 6. Trois autres familles, avec un nœud pour reste

*Ajouté le 28 décembre 2026. Statut : **prouvé et vérifié par Lean**, sauf mention contraire. Relu par des IA seulement.*

En dessous de $s=3000$, le recensement compte 777 classes de coïncidences entre un polynôme de Jones et un dénominateur quantique ; 382 ne sont pas dorées (des classes, pas des couples $(s,a)$). Trois familles infinies parmi elles sont maintenant prouvées, avec **la même forme** que le théorème doré : $J(\gamma_a)=u^{-1}\Sigma(\gamma_b)$, exactement.

| Famille | $s$ | $a$ (côté nœud) | $b$ (côté fraction) | Domaine |
| --- | --- | --- | --- | --- |
| F1 | $n^3+2n^2+n+1$ | $n^2+n+1$ | $n^2$ | $n\ge2$ |
| F2 | $n^3-2n^2+n-1$ | $n^2-2n$ | $n^2-n-1$ | $n\ge3$ |
| F3 | $p^2mn-1$, avec $m=k+1$, $n=k+p+1$ | $n(pm-1)$ | $a+p$ | $p\ge2$, $k\ge1$ |

Exemples : F1 avec $n=2$ donne $s=19$, $a=7$, $b=4$ ; F3 avec $p=3$, $k=1$ donne $s=89$, $a=25$, $b=28$.

**Le reste est un nœud.** Dans chaque cas, la preuve donne une identité vectorielle de la même forme qu'au §3 :
```math
\rho(\gamma_a)\begin{pmatrix}1\cr -\delta\end{pmatrix}=\lambda\,e_1+u^{-1}\rho(\gamma_b)\thinspace e_1 .
```
Pour la famille dorée, $\lambda=1$. Pour F1, F2 et F3, $\lambda$ est, à une puissance de $u$ et à l'image miroir près, le polynôme de Jones de l'**entrelacs torique** $T(2,m)$ (la tresse de $m$ demi-tours entre deux brins), avec $m=n+1$, $n-1$ et $p$. Comme $T(2,1)$ est le nœud trivial, les quatre familles ont la même forme : **une coïncidence à un petit nœud torique près**.

| Énoncé | Statut |
| --- | --- |
| L'identité vectorielle, pour tous entiers $p,k$ (F3) et $n$ (F1, F2) | **Vérifiée par Lean** : `F3_vec`, `F1_vec`, `F2_vec` dans [`lean/F3.lean`](../lean/F3.lean) |
| $J(\gamma_a)=u^{-1}\Sigma(\gamma_b)$, pour n'importe quels mots qui représentent les matrices | **Vérifié par Lean** : `F3_main`, `F1_main`, `F2_main` |
| $\lambda$ est le polynôme de Jones de $T(2,m)$ | **Prouvé** par un calcul d'une ligne, pas en Lean ; **calculé** sur 38 cas |
| Les familles correspondent aux fractions continues $[p,k,1,k+p-1,1,p-1]\leftrightarrow[p,k+p+1,k,1,p-1]$ (F3), $[n,1,n,n]\leftrightarrow[n+2,n-1,n+1]$ (F1), $[n,n-2,1,n-2]\leftrightarrow[n-1,n+1,n-2]$ (F2) | **Calculé** (sympy et numériquement) |
| 330 cas de F3 (tous ceux avec $`s<20\,000`$, et des cas au hasard jusqu'à $s\approx4\cdot10^{10}$), avec un autre mot pour chaque matrice | **Calculé**, exactement |

Axiomes : seulement `propext`, `Classical.choice`, `Quot.sound`. Sortie dans [`lean/compilation_F3.log`](../lean/compilation_F3.log). Notes de travail : [research/10-families](../research/10-families/REPORT.md).

**Ce que cela ne dit pas.**
- **La preuve est un calcul, pas une explication.** Elle traite $u^p$ et $u^k$ comme des variables indépendantes et vérifie une identité de fractions rationnelles. Nous n'avons pas trouvé de mécanisme comme la relation dorée $K+Q=I$ pour ces familles.
- **F3 ne contient pas la famille dorée.** Elles ne se recoupent que pour $p=2$ ($s=31, 59, 95,\ldots$). Pour ces $s$, les deux identités sont vraies, avec deux fractions différentes à droite.
- **L'essentiel du recensement reste inexpliqué.** Environ 302 classes non dorées en dessous de 3 000 sont hors de F1, F2 et F3, et 162 des 369 paires exactes non dorées en dessous de 200 ont un reste qui n'est pas un entrelacs torique.
- **Nouveauté :** recherche légère seulement.

## 7. Questions ouvertes

- **Un seul mécanisme ?** Nous conjecturons qu'un même mécanisme « à reste torique » contient la famille dorée, F1, F2 et F3. Nous n'avons pas de famille à deux paramètres qui contienne à la fois la famille dorée et F3.
- **La réciproque miroir**, et une version pour les entrelacs.

## Références

- **[KMRWY]** T. Kogiso, K. Miyamoto, X. Ren, M. Wakui, K. Yanagawa, *Arithmetic on q-deformed rational numbers*, Arnold Math. J. 11(3), 2025. [arXiv:2403.08446](https://arxiv.org/abs/2403.08446)
- **[LR]** R. Lawrence, O. Rosenstein, *Jones rational coincidences*, J. Knot Theory Ramifications 34(3), 2025. [arXiv:2105.13897](https://arxiv.org/abs/2105.13897)
- **[MO]** S. Morier-Genoud, V. Ovsienko, *q-deformed rationals and q-continued fractions*, 2020. [arXiv:1812.00170](https://arxiv.org/abs/1812.00170)
- **[S]** C. Squier, *The Burau representation is unitary*, Proc. AMS 90(2), 1984.
- **[W]** M. Wakui, [arXiv:2209.07724](https://arxiv.org/abs/2209.07724)

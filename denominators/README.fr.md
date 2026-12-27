# Quand deux fractions quantiques ont-elles le même dénominateur ?

*[English version](README.md)* · *Olivier Cedrati et Claude (Anthropic), 27 décembre 2026.*

**Statut : théorème, avec une preuve écrite, et vérifié par Lean. Relu par des IA seulement.** Il répond au sens resté ouvert d’une conjecture publiée en 2025. La formule principale était déjà connue. Nous n’avons pas trouvé de preuve antérieure de la conjecture, dans une recherche limitée.

## En mots simples

On associe à chaque fraction un polynôme $S(q)$. Pour $q=1$, il redonne le dénominateur. Pour $2/7$, c’est $1+q+2q^2+2q^3+q^4$, et $1+1+2+2+1=7$.

Deux fractions de même dénominateur peuvent-elles avoir le même polynôme ? Oui : c’est le cas de $2/7$ et $3/7$. La conjecture dit exactement quand, si le dénominateur est un nombre premier.

La clé est la **pente** du polynôme en $q=1$. Elle se souvient de la fraction.

<p align="center"><img src="../figures/slope_fr.svg" alt="Le polynôme de 2/7 : hauteur 7 et pente 15 en q = 1. Deux fois la pente font 30, de reste 2 modulo 7. L’inverse de 2 est 4, et 4 moins 2 font aussi 2" width="860"></p>

Deux polynômes égaux ont donc la même pente, et cela laisse très peu de possibilités.

<p align="center"><img src="../figures/chain_fr.svg" alt="Même polynôme, même pente, même reste ; donc p divise un produit de deux facteurs, et un nombre premier divise l’un d’eux" width="860"></p>

## 1. La question

Morier-Genoud et Ovsienko [MO] associent à chaque rationnel $x$ un quotient de polynômes, de dénominateur $S_x(q)$. Nous utilisons la définition de Kogiso, Miyamoto, Ren, Wakui et Yanagawa ([KMRWY], section 2).

- **Si $x>1$**, on écrit $x=c_1-1/(c_2-1/(\cdots-1/c_l))$ avec tous les $c_i\ge2$. Il n’y a qu’une façon de le faire. On multiplie les matrices

$$M(c)=\begin{pmatrix}1+q+\cdots+q^{c-1}&-q^{c-1} \cr 1&0\end{pmatrix}$$

  pour $c=c_1,\dots,c_l$, dans cet ordre. La première colonne du produit contient le numérateur $R_x$ (en haut) et le dénominateur $S_x$ (en bas).
- **Pour les autres rationnels**, $S_x=S_{x+n}$ pour tout entier $n$ tel que $x+n>1$. Pour $0<a/s<1$, on calcule $S$ à partir de $a/s+1$.

**Conjecture ([KMRWY], conjecture 1.2).** Soient $p$ un nombre premier impair, et $a,b$ des entiers premiers avec $p$. Les polynômes de $a/p$ et de $b/p$ sont égaux si et seulement si $ab\equiv-1$ ou $a\equiv b$ modulo $p$.

Le sens « si » est un théorème du même article (théorème 3.5). Le sens « seulement si » était resté ouvert.

## 2. Le théorème

> **Théorème 1.** Soient $s\ge1$, et $a,b$ premiers avec $s$. Si $a/s$ et $b/s$ ont le même polynôme $S$, alors $s$ divise $(a-b)(ab+1)$.

> **Lemme 2.** Soit $S$ le polynôme de $a/s$. Alors $2\thinspace S'(1)\equiv a^{-1}-a$ modulo $s$, où $a^{-1}$ est l’inverse de $a$ modulo $s$.

*Preuve du lemme.* On pose

$$Z=\begin{pmatrix}1&-1 \cr 1&0\end{pmatrix}.$$

1. En $q=1$, un calcul direct donne $2M(c)'=(c-1)M(c)+M(c)Z-ZM(c)$.
2. Si deux matrices vérifient cette relation avec les entiers $m$ et $n$ à la place de $c-1$, leur produit la vérifie avec $m+n$. C’est la règle de dérivation d’un produit.
3. Le produit $M$ de toutes les matrices vérifie donc $2M'=kM+MZ-ZM$, avec $k$ entier.
4. En $q=1$, $M$ est de déterminant 1. Sa première colonne est $(a+ns,\thinspace s)$. Soit $d$ son coefficient en bas à droite. Alors $ad\equiv1$ modulo $s$.
5. Le coefficient en bas à gauche de la relation est $2S'(1)=ks+s+d-(a+ns)$. Modulo $s$, c’est $a^{-1}-a$. ∎

*Preuve du théorème.* Deux polynômes égaux ont la même pente. Donc $a^{-1}-a\equiv b^{-1}-b$ modulo $s$. On multiplie par $ab$ : $(a-b)(ab+1)\equiv0$. ∎

## 3. Les dénominateurs premiers

> **Corollaire 3.** Le sens « seulement si » de la conjecture est vrai.

*Preuve.* Un nombre premier qui divise $(a-b)(ab+1)$ divise l’un des deux facteurs. ∎

## 4. Certaines puissances de nombres premiers

> **Corollaire 4.** Soit $s=\ell^e$, avec $\ell$ premier et $\ell\equiv3$ modulo 4. Si $a/s$ et $b/s$ ont le même polynôme, alors $ab\equiv-1$ ou $a\equiv b$ modulo $s$.

*Preuve.* Si $\ell$ divisait les deux facteurs, on aurait $a^2\equiv-1$ modulo $\ell$. C’est impossible quand $\ell\equiv3$ modulo 4. Donc $\ell^e$ divise l’un des deux facteurs. ∎

Le théorème 3.5 de [KMRWY] donne la réciproque pour tout dénominateur. La description est donc complète aussi pour ces puissances.

## 5. Les autres dénominateurs

La règle est nécessaire, pas suffisante.

- **Elle permet d’autres paires.** [KMRWY] montre que $5/24$ et $11/24$ ont le même polynôme. Ici $(5-11)(5\cdot11+1)=-6\cdot56$ : le facteur 3 de 24 va dans le premier nombre, et le facteur 8 dans le second.
- **Elle ne les crée pas.** 8 divise $(1-3)(1\cdot3+1)=-8$, mais $1/8$ et $3/8$ ont des polynômes différents.

**Questions ouvertes.** Pour un dénominateur composé, quelles paires permises par la règle ont vraiment le même polynôme ? Lasker calcule aussi la dérivée seconde en $q=1$ : donne-t-elle une autre condition ? Nous ne l’avons pas étudié.

## 6. Ce qui est prouvé, et comment

| Énoncé | Statut |
| --- | --- |
| Lemme 2, théorème 1, corollaires 3 et 4 | Prouvés ci-dessus, et vérifiés par Lean |
| La définition de la section 1 donne exactement un polynôme pour chaque rationnel | Vérifié par Lean |
| Le sens « si » de la conjecture | Théorème de [KMRWY]. Nous ne l’avons pas refait en Lean |
| 48 517 fractions avec $s<400$, et 10 655 paires avec $s<260$ | Calculé ([`check.py`](check.py)). C’est un contrôle, pas une preuve |

- [`Arithmetic.lean`](../lean/Arithmetic.lean) : les matrices, la pente et la divisibilité.
- [`Published.lean`](../lean/Published.lean) : la définition publiée, et les énoncés finaux `general`, `conjecture_1_2` et `prime_power`. Une valeur imprimée dans l’article, pour $7/5$, est retrouvée comme test.
- [`compilation_denominators.log`](../lean/compilation_denominators.log) : versions, commandes, et empreintes SHA-256 des deux fichiers.

Lean vérifie les preuves. Il ne peut pas vérifier que nos définitions sont celles de l’article. À comparer : `hj`, `Mneg`, `col` et `IsDen`, au début de `Published.lean`.

## 7. Ce qui était déjà connu

- **La pente.** Le lemme 2 découle des formules de J. Lasker pour les dérivées en $q=1$ ([L], lemme 6.1 et corollaire 6.2). Notre preuve est directe, mais la formule n’est pas nouvelle.
- **La conjecture.** Nous avons cherché les articles qui citent [KMRWY] ou [L]. Nous n’y avons trouvé ni preuve de la conjecture, ni usage de la pente pour elle. La recherche était limitée : cela ne prouve pas qu’il n’y en a pas.

**Le lien avec les nœuds.** La même famille de polynômes donne les polynômes de Jones des nœuds rationnels. La [note A](../twins/THEOREM.fr.md) démontre pour eux une règle semblable, avec $ab-1$ à la place de $ab+1$.

## Références

- **[KMRWY]** T. Kogiso, K. Miyamoto, X. Ren, M. Wakui, K. Yanagawa, *Arithmetic on q-deformed rational numbers*, Arnold Mathematical Journal 11(3), 2025. [arXiv:2403.08446](https://arxiv.org/abs/2403.08446)
- **[L]** J. Lasker, *The first and second derivatives of the q-rationals*, Journal of Algebra 666, 2025. [arXiv:2309.10819](https://arxiv.org/abs/2309.10819)
- **[MO]** S. Morier-Genoud, V. Ovsienko, *q-deformed rationals and q-continued fractions*, 2020. [arXiv:1812.00170](https://arxiv.org/abs/1812.00170)

# Note 53 — Bibliographie de la « famille dorée » (recherche web seulement)

> **Archive, 28 décembre 2026.** Recherche bibliographique par une IA, limitée. Les chemins `/home/claude/…` et les renvois à des rapports non archivés désignent l'environnement de travail.

*Agent « note53_biblio_doree », 28 déc. 2026. Les énoncés et conventions viennent de `/home/claude/note50_doree/REPORT.md`, lu sans modification. La recherche s'est faite uniquement avec WebSearch et WebFetch : pas d'accès shell à arXiv, et plusieurs PDF n'ont été lus qu'en partie (c'est indiqué). Les citations sont des paraphrases.*

## Verdicts

| Item | Verdict |
|---|---|
| **(T)** $a^2+a\equiv1 \pmod s \Rightarrow J_a=u^{-1}\Sigma_{a-1}$ | **NON TROUVÉ** |
| **(T) réciproque** $J_a\sim\Sigma_{a-1}\Rightarrow a^2+a\equiv1$ | **NON TROUVÉ** |
| **(B)** $J(\gamma)=\Sigma(\gamma U^{-1})-\Sigma(\gamma\bar U)$ | **PROCHE, connu en substance.** C'est une reformulation matricielle de la formule de Wakui. L'égalité exacte des unités n'est pas vérifiée. |
| **(C)** ingrédients | **CONNUS séparément** (références ci-dessous). Leur combinaison avec Jones n'a pas été trouvée. |

**Remarque classique à ajouter au README.** La condition dorée $a(a+1)\equiv1$ veut dire $a+1\equiv a^{-1} \pmod s$. Par le théorème de Schubert (énoncé dans Ren–Yanagawa, Thm 4.1), elle équivaut donc à $K(s/a)\cong K(s/(a+1))$ :
- le nœud est inchangé quand on ajoute un demi-tour à la pente ;
- c'est l'explication classique de $J_a=J_{a+1}$.

Cela relève du folklore. La nouveauté ne porte pas là-dessus : elle porte sur l'égalité **entre un Jones et un dénominateur $q$ d'une autre fraction**.

## 1. Item (T) et sa réciproque — NON TROUVÉ

Chaque article candidat a été lu (au moins dans sa partie pertinente). Aucun n'énonce une égalité « Jones d'un rationnel = dénominateur $q$ (MGO) d'un autre rationnel ». Aucun ne mentionne $a^2+a\equiv1$ ni le nombre d'or en lien avec Jones.

- **Morier-Genoud–Ovsienko, *q-deformed rationals and q-continued fractions*, arXiv:1812.00170 (Forum Math. Sigma 2020).**
  - Contenu Jones :
    - App. A, Prop. A.1 : $J=qR+(1-q)S$ pour **la même** fraction (sans preuve, déduite de A.2) ;
    - Prop. A.2 : version par continuants ;
    - Prop. A.3 : interprétation combinatoire ;
    - Ex. A.4 : $15/4$ et $8/3$.
  - Aucune égalité croisée.
  - Fibonacci apparaît au §6.2 (Prop. 6.1, $[F_{n+1}/F_n]_q$), mais sans lien avec Jones.
  - Les fractions de Fibonacci ne sont d'ailleurs pas dorées au sens de (T) : $s=13$ n'a pas de racine de $x^2+x-1$.
- **Wakui, *q-deformed integers derived from pairs of coprime integers and its applications*, arXiv:2209.07724.**
  - Lemme 4.1 : $J=qN_q+(1-q)D_q$.
  - Thm 4.3 : $J_{x/a}=q^2(a,x-a)_q-(q-1)(a,x)_q$.
  - Thm 4.4 : $N_q(x/a)=(a,x-a)_q$.
  - Cor. 4.5 : $(a,x)_q=N_q((a+x)/a)$.
  - Jones est **combinaison** de deux $q$-entiers. Il n'est jamais égal à **un seul**.
- **Kogiso–Miyamoto–Ren–Wakui–Yanagawa, *Arithmetic on q-deformed rational numbers*, arXiv:2403.08446 (Arnold Math. J. 11(3), 2025).**
  - (4.2)/(4.3) : $J=q\mathcal R+(1-q)\mathcal S$.
  - Thm 4.4 (Wakui) : $(a,p)_q=J_{p/a}+q(a-r,r)_q$.
  - Thm 8.1 et 8.3 : valeurs de $J$ en $\omega$ et en $i$.
  - Conj. 7.9 : irréductibilité de $\mathcal S$.
  - Aucune égalité $J_\alpha=\mathcal S_\beta$.
- **Ren–Yanagawa, *Transposes in the q-deformed modular group…*, arXiv:2502.02974.**
  - Thm 4.3 : $J_\alpha$ = réciproque de $R^\flat_\alpha$.
  - Lemme 4.4 et Thm 4.7 : invariance de $R^\flat$ et $S^\flat$ sous $ss'\equiv\pm1$ et $rr'\equiv\pm1$.
  - Cor. 3.4 : $vw\equiv-1 \Rightarrow S^\sharp_{v/s}=S^\sharp_{w/s}$.
  - Thm 4.12 : palindromie de $S^\flat$ ssi $r^2\equiv-1$, et de $J$ ssi $s^2\equiv-1 \pmod r$. La page se contredit entre l'intro et le Thm 4.12(3) : à vérifier sur le PDF.
  - C'est **le résultat le plus proche par sa forme** : un critère par congruence quadratique pour une propriété de $J$ ou de $S$. Mais la congruence est $x^2\equiv-1$, pas $x^2+x\equiv1$, et la propriété n'est pas « $J=S$ d'un autre ».
- **Bapat–Becker–Licata, arXiv:2202.07613 (Forum Math. Sigma 2023).**
  - Thm 1.3 : $[r/s]^\sharp$ catégorifié.
  - Annexe A : $J$ = numérateur de la $q$-rationnelle gauche $[r/s]^\flat$, au signe des coefficients près.
  - Il s'agit d'un numérateur de la même fraction, pas du dénominateur d'une autre. L'annexe n'a été lue qu'en partie.
- **Jouteur–Paris-Romaskevich–Thomas, *Nuancing the uniqueness of q-rationals*, arXiv:2607.22308.**
  - Prop. 4.10 et Rem. 4.11 : $J$ = numérateur d'une nouvelle déformation $[x]^\sharp_{q,0}$ (même fraction).
  - Thm A : exactement deux déformations équivariantes.
  - Pas de dénominateur croisé, pas de nombre d'or.
- **Lee–Schiffler, *Cluster algebras and Jones polynomials*, arXiv:1710.08063.**
  - Thm 1.1 = 7.1 : Jones = spécialisation d'une variable amassée.
  - Thm 1.2 = 7.4 : Jones = numérateur d'une fraction continue de polynômes de Laurent.
  - Lemme 5.4 et Thm 5.5 : récurrences en $b_m$.
  - Pas d'égalité croisée.
- **Kogiso–Wakui, arXiv:1806.04840 (frises de Conway–Coxeter et crochet de Kauffman).**
  - Thm 2.8, 2.10, 3.12, 3.15, 3.17 : relations entre $p/q$ et $(q-p)/q$ et sous retournement.
  - Pas de famille dorée.
- **Kogiso–Wakui, Osaka J. Math. 59(2) (2022) 341–362.**
  - Thm 3.3.
  - Thm 4.6 : effet de $i$, $r$, $ir$ sur Jones.
  - Rem. 4.10 : paires de Jones égaux à $t\leftrightarrow t^{-1}$ près, donc des coïncidences JJ, pas JS.
- **Sikora, *Tangle equations, the Jones conjecture… and q-deformed rationals*, arXiv:2005.08162 (Canad. J. Math.).**
  - Thm 6 et 7 : le rapport des coefficients de crochet d'un enchevêtrement rationnel est la $q$-rationnelle.
  - $R$ et $S$ y sont des **coefficients d'écheveau** (skein), et $J$ en est une **clôture**. (T) dit donc qu'une clôture d'un enchevêtrement égale un coefficient d'un autre.
  - Rien de tel n'apparaît dans la partie lue (100 000 caractères sur 541 698).
- **Lawrence–Rosenstein, *Jones rational coincidences*, arXiv:2105.13897.**
  - Thm 6.5, 6.8 et 7.10 : patrons (templates) de coïncidences JJ.
  - Conj. 7.13 : vérifiée pour un déterminant $<900$.
  - Pas de q-rationnelles MGO, pas de $\varphi$.
  - Voir aussi le Cor. 7.5 au §3.
- **Autres articles vérifiés, sans rien de pertinent :**
  - Diao–Hetyei, arXiv:2603.21049 (déjà vu en note 50) ;
  - Miyamoto, arXiv:2609.33703 (facteurs cyclotomiques de $S$) ;
  - Jouteur–Queffelec, arXiv:2602.09426 ;
  - Elzenaar, arXiv:2609.29831 ;
  - Tian, arXiv:2508.02535 ;
  - arXiv:2603.08439 (valeurs spéciales de $J$ aux racines de l'unité) ;
  - Morier-Genoud–Ovsienko, arXiv:2503.23834 (cours : $[\varphi]_q$ y est traité, mais Jones et Burau sont explicitement hors sujet) ;
  - Morier-Genoud–Ovsienko–Veselov, arXiv:2309.04240 (Burau et q-rationnelles : fidélité de $\rho_3$ spécialisé, √5 dans une conjecture d'anneau ; pas de Squier, pas de Jones, lu à 100 000 caractères sur 246 051).
- **Folklore.** $J(4_1)=[5]_q$ à unité près, le cas $s=5$, $a=2$. C'est bien connu, mais ce n'est pas énoncé comme instance d'une famille.

**Verdict (T) : NON TROUVÉ**, réciproque comprise. Ce qui manque à la littérature, c'est précisément l'égalité croisée $J_{s/a}=u^{-1}\,\mathcal S$ d'une autre fraction, et la condition $a^2+a\equiv1$.

## 2. Item (B) — PROCHE, connu en substance

- Le vecteur $w_-$ est fixe. Toute formule $J=e_2^T\rho(\gamma)w_-$ (équivalente à $J=qR+(1-q)S$, MGO Prop. A.1) se réécrit donc trivialement comme différence de deux dénominateurs : il suffit de décomposer $w_-$ en $\rho(h_1)e_1-\rho(h_2)e_1$.
- **Wakui** (2209.07724, Thm 4.3 et Cor. 4.5 ; repris dans KMRWY Thm 4.4) donne déjà
  $$J_{p/a}=N_q\big((a+p)/a\big)-q\,\mathcal S_{p/a}.$$
  C'est aussi une différence de deux $q$-polynômes, car un numérateur est un dénominateur à unité près via $x\mapsto-1/x$.
- **Contrôle en $q=1$ (fait ici à la main, pas sur les pages).**
  - Dans (B), les deux dénominateurs valent $s-a^*$ et $-a^*$.
  - Chez Wakui, les deux termes valent $s+a$ et $a$.
  - Ils correspondent par $a^*\leftrightarrow-a$, ce qui est licite puisque $K(s/a)=K(s/a^{-1})$ et son miroir.
- **Conclusion.** (B) est la formule de Wakui écrite matriciellement. La forme exacte $\Sigma(\gamma U^{-1})-\Sigma(\gamma\bar U)$, avec la barre $\varepsilon\cdot\varepsilon$, n'est trouvée nulle part. L'identification exacte des unités reste à vérifier par calcul.

## 3. Item (C) — ingrédients : CONNUS

- **Unitarité du Burau.** Squier, *The Burau representation is unitary*, Proc. AMS 90(2) (1984). C'est la source du lemme C.
  - Proche, et à citer : Lawrence–Rosenstein, Cor. 7.5, donne une relation quadratique de type unitaire sur $V_K$ : $V(t)V(t^{-1})=(2+t+t^{-1})-(1+t+t^{-1})a(t)a(t^{-1})$. C'est le reflet côté Jones d'une forme hermitienne.
- **$h(\mathbb Z[\varphi])=1$ et conjugaison.** Il s'agit de Latimer–MacDuffee : les classes de conjugaison de matrices entières de polynôme caractéristique donné correspondent aux classes d'idéaux. Voir K. Conrad, *The conjugacy problem in $GL_2(\mathbb Z)$* (note en ligne). Pour la conjugaison par $SL_2$, c'est le groupe de classes **au sens restreint** (narrow) qui compte. Il est trivial pour $\mathbb Z[\varphi]$, car l'unité fondamentale est de norme $-1$.
- **Conjugaison tordue.** La conjugaison $\varepsilon$-tordue dans $SL_2(\mathbb Z)$ équivaut, via $\gamma\mapsto\gamma\varepsilon$, à la conjugaison des éléments de déterminant $-1$. C'est classique. La littérature sur les nombres de Reidemeister et la propriété $R_\infty$ (Fel'shtyn–Gonçalves, etc.) est hors sujet ici.
  - Le lemme A est donc **classique en substance**. Sa preuve par descente d'Euclide est la réduction usuelle des formes quadratiques binaires de discriminant 5.
  - Le corollaire « $s$ est représenté par $t^2+tr-r^2$ » est classique.
- **$[\varphi]_q$.**
  - Leclere–Morier-Genoud, arXiv:2101.02953 : les $q$-irrationnels quadratiques sont des points fixes de matrices $q$-déformées.
  - Morier-Genoud–Ovsienko, arXiv:2503.23834 : $[\varphi]_q$ et ses déterminants de Hankel.
  - Ingrédient **le plus proche du « pourquoi géométrique »** : Jouteur, *Symmetries of the q-deformed real projective line*, arXiv:2503.02122.
    - Thm 1.4 à 1.7 : quantification de $PGL_2(\mathbb Z)$ ; les matrices de déterminant $-1$ y sont **tordues par $\tau: q\mapsto q^{-1}$**, ce qui est l'analogue de notre barre $'$ avec $E$.
    - Ex. 5.8 : $[[1,1],[1,0]]$ (dét $-1$) est quantifiée, et son point fixe donne le $\varphi$ quantique, avec $qX^2-(q^2+q-1)X-1=0$.
    - Il n'y a ni Jones, ni forme hermitienne.
- **Ren–Yanagawa, arXiv:2502.02974** : les $q$-transposées et l'orthogonal $q$-transpose (Lemmes 3.2 et 3.7). Ce sont des involutions voisines de la barre. Le critère $r^2\equiv-1$ est l'analogue « $i$ » du critère doré.

## 4. Recherches effectuées

1. Jones polynomial 2-bridge knot equals denominator of q-deformed rational
2. Morier-Genoud Ovsienko Veselov Burau representation braid groups q-rationals
3. "Jones polynomial" rational knot "q-deformed" denominator another rational coincidence
4. Kogiso Wakui Kauffman bracket polynomials 2-bridge links Conway-Coxeter friezes q-deformed
5. q-deformed golden ratio Jones polynomial rational knot twisted conjugacy
6. two-bridge knot Jones polynomial a^2+a / x^2+x-1 golden, determinant primes ≡ ±1 mod 5
7. q-deformed rational numbers Jones polynomial 2026 arXiv rational links new identity
8. Sikora tangle equations Jones conjecture q-deformed rationals
9. Kogiso Miyamoto Ren Wakui Yanagawa q-deformed rational Jones denominator coincide
10. twisted conjugacy classes SL(2,Z) Reidemeister
11. Squier Burau unitary
12. Latimer–MacDuffee narrow class number SL2(Z)
13. Leclere Morier-Genoud q-deformations modular group quadratic irrationals golden ratio
14. "Jones polynomial" "2-bridge" Kauffman bracket rational tangle different fraction quadratic congruence
15. Fibonacci rational knots Jones q-Fibonacci golden continued fraction
16. "normalized Jones polynomial" "q-deformed integer" special family Wakui follow-up

Plus environ 20 lectures WebFetch des articles listés.

**Limites.**
- Plusieurs PDF n'ont été lus qu'en partie : 2005.08162, 2309.04240, 2202.07613 (annexe), et 2101.02953 (déjà en note 50).
- Le dépôt GitHub `cedrati/jones-rational-coincidences`, sorti dans les résultats, n'a pas pu être lu : limite de débit du service de lecture, deux essais. Il s'agit probablement du dépôt du projet lui-même.
- Je n'ai pas cherché de manière systématique parmi les articles qui citent Lee–Schiffler (pas d'outil de citations). Je m'en suis tenu aux mots-clés.
- La « nouveauté » de (T) est donc **probable mais non garantie**.

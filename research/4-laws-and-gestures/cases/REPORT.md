# Une seule question ? Coefficients communs de la représentation quantique

*Agent « cases », 28 déc. 2026. Statuts : **PROUVÉ** (preuve écrite ici, éventuellement modulo un résultat classique cité), **CALCULÉ** (arithmétique exacte, pas une preuve), **CONJECTURÉ**. Les résultats négatifs sont gardés. Je ne revendique aucune nouveauté, et je n'ai fait aucune recherche bibliographique.*

**Hypothèse testée.** Les coïncidences de dénominateurs q-rationnels et les jumeaux de Jones seraient deux cas d'une seule question : quand deux éléments de $SL_2(\mathbb Z)$ ont-ils un coefficient commun sous la représentation quantique ?

**Verdict court.** C'est vrai, mais **dans la bonne base seulement**, celle des vecteurs propres de $\rho(T)$ (le modèle de la note A). Dans le modèle triangulaire, l'énoncé « Jones = diagonale » est faux tel quel. Le cadre unifié donne trois choses :

1. une seule preuve, par la pente, pour les deux règles de divisibilité, et leurs versions exactes ;
2. un **troisième type** prédit par le cadre, qui existe bel et bien : un polynôme de Jones égal à un dénominateur q-rationnel de même $s$. On en trouve 777 classes pour $s<3000$, dont une famille « dorée » conjecturale ;
3. des obstructions aux racines de l'unité, qui séparent les types.

En revanche, le cadre ne donne **aucune condition suffisante**. Pour cela, il reste une reformulation.

## 0. Conventions

Pour $\gamma_a=\begin{pmatrix}a&b\\ s&a^*\end{pmatrix}$, on prend $0<a,a^*<s$ et $b=(aa^*-1)/s$. On note $\delta=u-u^{-1}$ et $N_6=u^2-1+u^{-2}$ ; ce $N_6$ est le $N$ de la note A, renommé pour ne pas le confondre avec le degré. On note $N_a=\deg S_{a/s}$, et $\sigma_1(F)=\frac{d}{dh}F(e^h)|_{h=0}$.

- **Modèle 1** (triangulaire, derivees) : $\rho_1(S)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ et $\rho_1(T)=\begin{pmatrix}u&1\\0&u^{-1}\end{pmatrix}$. On écrit $\rho_1(\gamma)=\begin{pmatrix}A&B\\C&D\end{pmatrix}$.
- **Modèle 2** (note A) : $\rho_2(S)=\delta^{-1}\begin{pmatrix}1&1\\-N_6&-1\end{pmatrix}$ et $\rho_2(T)=\mathrm{diag}(u,u^{-1})$. On écrit $\rho_2(\gamma)=\begin{pmatrix}\alpha&\beta\\ N_6\beta'&\alpha'\end{pmatrix}$.
- **Les objets** : $\Sigma_a=C(\gamma_a)$ et $J_a=C-\delta D=\mathrm{tr}\,\rho(\gamma_aT)-u\,\mathrm{tr}\,\rho(\gamma_a)$. La seconde expression ne dépend pas du modèle.
- **Le nœud.** Le nœud de la note A, $s/q$, correspond à $a=-q$. L'involution $'$ est $u\mapsto u^{-1}$.
- **Les orbites.** Le groupe de Klein $V=\{a,-a,a^{-1},-a^{-1}\}$ agit sur $(\mathbb Z/s)^*$. Les coïncidences sont comptées par paires d'orbites distinctes.

## 1. Le dictionnaire (tâche 1)

**D1 (PROUVÉ, et CALCULÉ sur 1085 fractions $s<60$).** $C(\gamma_a)=\Sigma_a=u^{-N_a}S_{a/s}(u^2)$. C'est le P2 de derivees.

**D2 (PROUVÉ).** $J=C-\delta D$ dans le modèle 1. *Preuve :* $\mathrm{tr}\,\rho_1(\gamma T)-u\,\mathrm{tr}\,\rho_1(\gamma)=Au+C+D/u-uA-uD$. ∎
CALCULÉ : on retrouve le Jones de $3_1$, $4_1$, $5_1$, $5_2$, $6_1$ en $t=-u^{\pm2}$. Toutes les coïncidences $J$ redonnent exactement le census de Jones (§2).

**D3 (PROUVÉ).** Les deux modèles sont conjugués par $P=\begin{pmatrix}N_6&1\\0&-\delta\end{pmatrix}$, c'est-à-dire $\rho_1=P\rho_2P^{-1}$. *Vérification :* on a $P\rho_2(T)P^{-1}=\rho_1(T)$, et le calcul direct donne $P\rho_2(S)P^{-1}=\rho_1(S)$. D'où :
$$\alpha=J'/\delta,\qquad \alpha'=-J/\delta,\qquad \beta=\Sigma'/\delta,\qquad N_6\beta'=-N_6\Sigma/\delta.$$
CALCULÉ aussi en symbolique (sympy) sur 7 matrices.

**Conséquence.** Dans le modèle 2, la **diagonale** porte Jones ($J$, $J'$) et l'**anti-diagonale** porte les dénominateurs ($\Sigma'$, $N_6\Sigma$), au facteur commun $\delta^{-1}$ près. Dans le modèle 1, $J$ n'est **pas** un coefficient : c'est $C-\delta D$. L'énoncé « Jones = type diagonal » n'est donc vrai que dans le modèle 2.

**D4 (PROUVÉ).** Les coefficients matriciels $v^T\rho(\gamma)w$ qui sont $T$-équivariants des deux côtés, avec un facteur constant ($f(T^m\gamma T^n)=\lambda^m\mu^nf(\gamma)$), sont exactement les 4 coefficients du modèle 2.
*Preuve :* $\rho$ est irréductible sur $\mathbb Q(u)$, donc les $\rho(\gamma)$ engendrent $M_2$ (Burnside). L'équivariance force $v^T\rho(T)=\lambda v^T$ et $\rho(T)w=\mu w$. ∎
Ainsi, **Jones correspond aux couples de valeurs propres $(\lambda,\mu)$ égales, et les dénominateurs aux couples opposés.** C'est le contenu exact de l'hypothèse. Je n'ai pas traité la version « à unité près qui dépend de $\gamma$ ».

**D5 (PROUVÉ). Dans le modèle 1, $A$, $B$ et $D$ n'apportent rien de nouveau.** On a $A(\gamma)=C(S\gamma)$, $B(\gamma)=-C(S\gamma S^{-1})$ et $D(\gamma)=-C(\gamma S^{-1})$. Ce sont des $\Sigma$ des fractions $-s/a$, $-a^*/b$ et $b/a^*$.
- À $s$ fixé, une coïncidence $A\sim A'$ force $a=\pm a'$ (valeur en $u=1$), donc elle est triviale. De même pour $B$ et $D$.
- CALCULÉ ($s<130$, 16 types croisés, primes compris) : les 55 660 coïncidences entre coefficients du modèle 1 sont toutes de trois sortes. 47 046 sont triviales, 8 182 ont un dénominateur 1, et 432 sont des coïncidences $SS$ d'**autres** fractions, présentes dans `eq12000.txt`. Il n'y en a aucune autre.
- **Numérateurs.** CALCULÉ (1084/1084) : $R_{r/s}=q^kS_{-s/r}$. Les coïncidences de $R$ à numérateur fixé $r$ sont donc des coïncidences $SS$ de dénominateur $r$. Par le théorème 1 et KMRWY 3.5, pour $r$ premier, on obtient $s'\equiv\pm s$ ou $ss'\equiv\pm1$ (avec miroir). C'est la condition « $ss'\equiv\pm1$ ». Il n'y a pas de type nouveau.

**D6 (PROUVÉ ; CALCULÉ sur 1932 fractions).**
- $\Sigma_{-1/a}=\Sigma_a$ (KMRWY) et $\Sigma_{-a}=\Sigma_a'$. Preuve de la seconde : conjuguer par $E=\mathrm{diag}(1,-1)$, ce qui donne $\rho_u(g)=E\rho_{1/u}(\varepsilon g\varepsilon)E$.
- $J_{1/a}=J_a$ ($\tau$ garde la diagonale du modèle 2) et $J_{-a}=J_a'$ (même conjugaison).
- Chaque orbite $V$ porte donc exactement la paire $\{\Sigma,\Sigma'\}$ et la paire $\{J,J'\}$.

## 2. Census $s<3000$ (tâche 2)

Le programme `census.cpp` calcule la ligne basse de $\rho_1(\gamma_a)$ en Laurent exact (int64), par la décomposition d'Euclide de $\gamma_a$. Les multiplications par $\rho(T^k)$ se font en $O(L+k)$. Il compare les objets normalisés à $\pm u^k$ près, par hachage puis égalité exacte des vecteurs. Les 2 735 387 fractions passent en 2 minutes.
- Contrôles internes, sur toutes les fractions : $\Sigma(1)=J(1)=s$, $\Sigma$ est centré et à coefficients positifs, $J$ est à coefficients **positifs**, et $\sigma_1(J)=-(a+a^*)$.
- Les sorties sont dans `c3000_pairs.txt` et `c3000_stats.txt`.

| type (coefficients du modèle 2) | relation | paires d'orbites, $s<3000$ | contrôle |
|---|---|---|---|
| **SS** anti-diagonale / anti-diagonale | $\Sigma_x\sim\Sigma_y$ | **3187** | = `eq12000.txt`, 3187/3187, aucune différence |
| **JJ** diagonale / diagonale, $s$ impair | $J_x\sim J_y$ | **1807** | = `coincidences.txt.gz`, 1807/1807, aucune différence |
| JJ, $s$ pair (entrelacs à 2 composantes) | $J_x\sim J_y$ | 1007 | pas de données ; orientation non vérifiée |
| **JS** diagonale / anti-diagonale | $J_x\sim\Sigma_y$ | **777** (toutes à $s$ impair) | re-vérifié avec une autre formule de $S$ : 139/139 |
| JNS diagonale / anti-diagonale | $J_x\sim N_6\Sigma_y$ | **0** | impossible : voir T4 |
| témoin (pas un coefficient) | $N_6J_x\sim\Sigma_y$ | 0 | — |

**Statut : CALCULÉ.** L'égalité exacte avec les deux census indépendants valide le dictionnaire D1 à D3 sur toutes les données.

**Formes des classes.** Union des arêtes par $s$, pour $s<3000$, en notant $(\#J,\#\Sigma)$ :

| forme | nombre |
|---|---|
| $(0,2)$ | 3063 |
| $(0,3)$ | 37 |
| $(0,4)$ | 2 |
| $(2,0)$ | 2727 |
| $(3,0)$ | 22 |
| $(4,0)$ | 2 |
| $(1,1)$ | 757 |
| $(2,1)$ | 9 |
| $(1,2)$ | 1 |

**Aucune paire d'orbites n'est à la fois SS et JJ** (CALCULÉ ; voir T3).

## 3. Les types nouveaux (tâche 3)

**Le type mixte JS existe.** C'est un polynôme de Jones (coefficients absolus, $t=-u^2$) qui est **égal** à un dénominateur q-rationnel de même $s$.
- Premiers exemples : $s=5$, $J_{2}=\Sigma_{1}$ (le Jones du nœud de huit est $[5]_q$) ; puis $11:(3,2)$, $19:(4,3)$ et $(7,4)$, $29:(5,4)$, $31:(12,11)$, $35:(8,11)$, $41:(6,5)$, $49:(13,9)$.
- **Les premiers jumeaux de Jones, 49/13 et 49/20, ont leur polynôme commun égal à $\Sigma_{9/49}$** : c'est une classe de forme $(2,1)$. Les autres classes $(2,1)$ sont à $s=289$, 589, 961, 1715, 1969, 2209, 2329 et 2401. La classe $(1,2)$ est à $s=2761$.
- *Négatif :* la règle locale observée sur les fractions continues, du type $(\dots,1,k,\dots)\to(\dots,k+2,\dots)$, n'est qu'une tendance. Je n'en ai pas fait de règle.

**Famille dorée (CONJECTURÉ).** *Si $a^2+a\equiv1 \pmod s$ et $\gcd(a-1,s)=1$, alors $J_a=\Sigma_{a-1}$ à unité près.*
- CALCULÉ : 183/183 cas pour $s<700$, les 395 paires d'orbites dorées pour $s<3000$ (toutes présentes dans le census), et 40/40 cas aléatoires avec $s\in[3000,40000]$.
- Dans ce cas, $\gamma_a=\begin{pmatrix}a&k\\s&a+1\end{pmatrix}$, c'est-à-dire $a^*-a=1$ exactement. On a aussi $J_a=J_{a+1}$ et $\Sigma_{a-1}=\Sigma_{a+2}$.
- Le sous-cas $s=n^2+n-1$, $a=n$ est CALCULÉ pour $2\le n\le54$.
- *Négatif :* aucune paire de matrices fixes $A,B$ n'explique la famille, car $A\gamma B$ devrait garder le coin $s$ (preuve courte : $A$ et $B$ seraient triangulaires). Je n'ai pas de preuve.
- **Conséquence (CALCULÉ) : tout premier $p\equiv\pm1 \pmod 5$, avec $7\le p<3000$, a une coïncidence JS** (207/207). Aucun $p\equiv\pm2$ n'en a, ce qui est prouvé (T4).
- Les 382 autres paires JS ne sont pas dorées, et je n'ai pas d'explication pour elles. Seules 6 ont leur côté $\Sigma$ dans une orbite dorée.

**Type JNS : vide (PROUVÉ, T4).**

## 4. Une règle unifiée (tâche 4)

**T1 (PROUVÉ). Lemme de pente unique.** On a $\Sigma_a(e^h)=s+h(a^*-a)+O(h^2)$ (derivees F1), et
$$J_a(e^h)=s-h\,(a+a^*)+O(h^2),$$
car $(\delta D)'(0)=2D(1)=2a^*$. CALCULÉ aussi sur les 2,7 M fractions.

Si $F_a=\varepsilon u^kG_b$, la valeur en 1 donne $\varepsilon=+1$, puis $\sigma_1(F_a)=ks+\sigma_1(G_b)$. Donc $\lambda_F(a)\equiv\lambda_G(b) \pmod s$, avec $\lambda_\Sigma=a^{-1}-a$ et $\lambda_J=-(a+a^{-1})$ :

| type | congruence | forme factorisée |
|---|---|---|
| SS | $a^{-1}-a\equiv b^{-1}-b$ | $s\mid(a-b)(ab+1)$ (README, thm 1) |
| JJ | $a+a^{-1}\equiv b+b^{-1}$ | $s\mid(a-b)(ab-1)$ (note A, thm 1) |
| JS ($J_a\sim\Sigma_b$) | $a+a^{-1}+b^{-1}-b\equiv0$ | $s\mid ab(a-b)+a+b$ : **ne factorise pas** |

C'est **la même preuve en une ligne** pour les deux théorèmes connus : la note A passe par la trace, ici on passe par la pente de $J$. La seule différence est le terme $-\delta D$, qui transforme $a^*-a$ en $-(a+a^*)$. Pour JS, il n'y a pas de factorisation, donc pas d'analogue du corollaire « premier ».

**T2 (versions exactes).**
- SS (PROUVÉ, derivees) : $N_a=N_b$ et $a^*-a=b^*-b$ dans $\mathbb Z$.
- JJ : PROUVÉ sous la forme « même largeur et même $2(a+a^*)+s(\mathrm{lo}+\mathrm{hi})$ », où $[\mathrm{lo},\mathrm{hi}]$ est le support de $J_a$.
  - CALCULÉ (toutes les fractions $s<3000$) : $\mathrm{hi}=N_a$ et $\mathrm{lo}=-N_a-2$.
  - D'où : **$J_a\sim J_b\Rightarrow N_a=N_b$ et $a+a^*=b+b^*$ exactement.**
- JS : $N_b=N_a+1$ et $a+a^*+b^*-b=s$ exactement.
- CALCULÉ : aucune exception sur les 3187 + 2814 + 777 paires.

Force des conditions, en paires non ordonnées, pour $s<3000$ :

| | autorisées (congruence) | + largeur | + exacte | égales |
|---|---|---|---|---|
| Jones | 3 271 307 | 162 827 | 145 360 | 22 476 |
| $\Sigma$ | 3 729 404 | 184 964 | 167 660 | 25 272 |

La version exacte exclut 95,6 % des paires pour Jones, contre 95,5 % pour $\Sigma$ : c'est le même gain.

**T3 (PROUVÉ, modulo le centrage de $J$ qui est CALCULÉ). SS ∩ JJ = ∅ au niveau des orbites.** Prenons des représentants qui réalisent les égalités.
- Si $\Sigma_x=\Sigma_y$ et $J_x\sim J_y$ : on a $x^*-x=y^*-y$ et $x+x^*=y+y^*$, donc $x=y$.
- Si $J_x\sim J'_y$ : on a $x+x^*+y+y^*=2s$, et avec $x^*-x=y^*-y$ cela donne $y=s-x^*$. C'est la même orbite.
- Les autres cas s'y ramènent par $V$.
Les règles modulo $s$ seules ne suffisent pas pour ce résultat ; il faut les versions exactes.

**T4 (PROUVÉ). Obstructions aux racines de l'unité.**
- **(a) Type JNS.** En $u=\zeta_{12}$, on a $N_6=0$. Le modèle 2 reste défini ($\delta=i$) et devient triangulaire supérieur. La diagonale de $\rho_2(\gamma)$ est un produit de $u^{\pm1}$ et de $\pm\delta^{\pm1}$, tous de module 1. Donc $|J(\zeta_{12})|=|\delta\alpha'|=1$, alors que $N_6\Sigma$ s'y annule. Donc $J\not\sim N_6\Sigma$, toujours.
- **(b) Type JS.** Pour $n\le5$, $\Gamma(n)\subset\pm\langle\langle T^n\rangle\rangle$. C'est un fait classique, que je cite sans l'avoir vérifié moi-même. Comme $\rho_{\zeta_{2n}}(T^n)=-I$, $\rho_{\zeta_{2n}}(\gamma)$ ne dépend, au signe près, que de $\gamma \bmod n$.
  - Si $n\in\{2,3\}$ divise $s$, alors $\gamma\equiv\pm T^k$, donc $\Sigma(\zeta_{2n})=0$, tandis que $|J(\zeta_{2n})|=|\delta|\neq0$.
  - Pour $n=5$, j'ai fait l'énumération exacte dans $\mathbb Z[\zeta_{10}]$ ; elle couvre les 120 classes de $SL_2(\mathbb Z/5)$. Pour $s\equiv\pm2 \pmod 5$, elle donne $|J|^2=1-u^2+u^3\approx0{,}382$ et $|\Sigma|^2=2+u^2-u^3\approx2{,}618$.
  - **Donc JS exige $s$ impair, $3\nmid s$ et $s\not\equiv\pm2 \pmod 5$.** Si $5\mid s$, il faut de plus $J_a(\zeta_{10})=\Sigma_b(\zeta_{10})=0$.
  - CALCULÉ : les $s$ du census JS respectent exactement ces conditions. Ils se répartissent en 215 $s\equiv1$ et 219 $s\equiv5 \pmod 6$ ; modulo 5, en 109 $s\equiv0$, 163 $s\equiv1$ et 162 $s\equiv4$. Sur les 599 valeurs de $s$ permises, 434 portent une coïncidence JS.
- **(c) Pour SS et JJ, ces racines n'ajoutent rien.** CALCULÉ ($s<200$) : après les conditions de pente exactes, 904 → 904 et 728 → 728. Pour JS, elles coupent de 764 à 620, pour 420 égalités.
- *Négatif :* elles n'expliquent pas les lois « $3q$ ssi $q\equiv\pm1 \bmod 9$ », car $\zeta_{18}$ n'a pas de quotient fini.

**943 et 169.**
- $169=13^2$ a deux paires JJ, $(25,77)$ et $(38,51)$, et une paire d'orbites SS, $(31,44)$ ; la paire $(60,73)$ est dans la même orbite. Il n'y a ni intersection ni chaîne.
- $943$ a deux paires JJ, $(173,196)$ et $(168,332)$, et une paire SS, $(143,166)$.
- $169\equiv4$ et $943\equiv3 \pmod 5$ : **par T4(b), aucune coïncidence JS n'est possible pour ces deux $s$** (PROUVÉ). Par T3, aucune paire n'y est à la fois SS et JJ. **Ni l'un ni l'autre n'est à une intersection de types.**
- Ce sont des premiers cas de leurs types respectifs, de forme « mixte » au sens du théorème chinois. Pour 943 : $23\mid a-b$ dans les deux cas, et $41\mid ab+1$ (SS) contre $41\mid ab-1$ (JJ).
- Le décalage $(143,166)+30=(173,196)$ est une observation isolée, sans structure trouvée.

## 5. Conclusion honnête (tâche 5)

**Ce que l'hypothèse organise.**
- **(i)** Un dictionnaire exact, PROUVÉ et vérifié sur les deux census : diagonale contre anti-diagonale dans la base propre de $T$.
- **(ii)** Une preuve unique, par la pente, des deux règles de divisibilité et de leurs formes exactes : (profondeur, $a^*-a$) contre (profondeur, $a+a^*$).
- **(iii)** Une **prédiction vérifiée** : le type croisé JS existe, avec 777 classes pour $s<3000$ et une famille dorée conjecturale qui couvre tous les premiers $\equiv\pm1 \pmod 5$. Son analogue avec $N_6$ est vide.
- **(iv)** Des obstructions de Jones et de Kauffman aux racines $\zeta_4$, $\zeta_6$, $\zeta_{10}$ et $\zeta_{12}$, qui ne mordent que sur le type croisé.

**Ce qu'elle n'organise pas.**
- Le cadre ne fournit aucune condition suffisante. Les règles exactes laissent passer environ 6 fois plus de paires qu'il n'y a d'égalités.
- Les lois de congruence de briques ne sont pas expliquées.
- Les 382 paires JS non dorées ne sont pas expliquées.
- Le modèle 1 ne donne rien de nouveau : $A$, $B$ et $D$ sont des $\Sigma$ d'autres fractions.

Pour SS et JJ pris séparément, l'unification est donc **une reformulation, utile** (une seule preuve), et **pas un nouveau théorème**. Le seul contenu nouveau est le type JS et la famille dorée, qui restent à prouver.

## Fichiers (dans `research/4-laws-and-gestures/cases/`)

- `ql.py` : Laurent exact, modèle 1, décomposition d'Euclide.
- `t2.py` : D6. `model2.py` : D3. `model1.py` et `model1b.py` : D5.
- `census.cpp` et `census_c.cpp` (avec vérification du centrage) ; sorties `c3000_pairs.txt` et `c3000_stats.txt`.
- `cmp.py` : comparaison avec les deux census. `ana.py` : classes. `exact.py` : T2 sur toutes les paires.
- `roots.py` et `rootcls.py` : T4, en exact dans $\mathbb Z[\zeta_{2n}]$ ; `rootdata_200.pkl`. `filt.py` : force des conditions.
- `golden.py`, `golden2.py`, `golden3.py` et `chk2.py` : famille dorée et re-vérifications. `jsview.py` : fractions continues des paires JS.

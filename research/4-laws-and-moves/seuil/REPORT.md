# Seuil 23 : pourquoi 943 = 23·41 ? Pente exacte de Jones, formule de la case, familles, lois de congruence

> **Corrections (audit du 28 déc. 2026, `../arbitre2/AUDIT.md`).** (1) Les comptes de paires bloquées de ce rapport (« 440 », « 1 299 ») comptent les paires dont la *première* orientation testée est séparée. Une paire bloquée a ses *deux* orientations séparées : il y en a **12** pour le facteur 17, **367** pour ≥ 23, **1 052** au total. Les statistiques de familles sur les paires bloquées (§ b) sont donc à refaire. (2) La ligne « ℓ = 29 : DIFF 392 » porte sur ℓ ≥ 29 ; pour ℓ = 29 seul, c'est 37 et 129. (3) La loi du 5r, sens « ⇐ », est confirmée par deux calculs indépendants du polynôme de Jones ; la non-trivialité est prouvée pour tout m.


*Agent « seuil », 28 déc. 2026. Dossier : `/home/claude/note45/seuil/`. Rien n'a été écrit ailleurs ; rien n'a été publié. Lu seulement : `/home/claude/jones/census/coincidences.txt.gz`, `/home/claude/jones/twins/obstruction/results.txt`, `/home/claude/jones/twins/finer/finer_results.txt`, `/home/claude/note42_seuil/*`.*

Statuts : **PROUVÉ** (preuve écrite ici), **CALCULÉ** (calcul exact sur une plage finie), **CONJECTURÉ**. Nous ne revendiquons aucune nouveauté : les ingrédients (Mullins 1993 pour $V'(-1)$, formule de Hickerson/Barkan–Knuth pour les sommes de Dedekind, Kauffman–Murasugi–Thistlethwaite pour l'étendue) sont connus ; la recherche bibliographique a été nulle dans cette session.

Conventions : $J_{p/q}(u)$ est le polynôme de la note A, $J(x)=-\delta a'$ pour $\rho(x)=\begin{pmatrix}a&b\\Nb'&a'\end{pmatrix}$, $\delta=u-u^{-1}$, $N=u^2-1+u^{-2}$. On a $J(u)=\pm u^{e}V(-u^2)$, donc **$u=1$ correspond à $t=-1$** : la dérivée en $u=1$ est exactement celle de Mullins. $0<q<p$, $\bar q\in(0,p)$ l'inverse de $q$ mod $p$, $c(p/q)$ = somme des chiffres de la fraction continue régulière de $p/q$.

**Remarque sur « bloqué ».** J'appelle *bloquée* une paire marquée DIFF dans les deux orientations dans `obstruction/results.txt` ou non « same » dans `finer/finer_results.txt` (1 299 paires). Avec cette définition je retrouve 3 935 / 322 / 1 067 paires (facteur 5–19 / 17 / ≥23), mais **12 et 440 paires bloquées**, pas 23 et 557 comme dans `ETAT.md` (qui compte, semble-t-il, des orientations issues de `small.cpp`). Le premier cas pour 17 est bien 6511/1687–2070.

---

## (a) La pente exacte de Jones

### a.1 Pente en $u=1$ (PROUVÉ)
> **Lemme a1.** Pour tout $x\in\mathrm{SL}_2(\mathbb Z)$ : $J(x)'(1)=-\mathrm{tr}\,x$. Pour la matrice $g=\begin{pmatrix}-q&b\\p&d\end{pmatrix}$ du nœud : $J'(1)=q-d$.

*Preuve.* $J(x)=\mathrm{tr}\rho(xT)-u\,\mathrm{tr}\rho(x)$ (note A, (B)). La trace $a+a'$ est invariante par $u\leftrightarrow u^{-1}$, donc de dérivée nulle en $u=1$. Il reste $-\mathrm{tr}\rho(x)(1)=-\mathrm{tr}\,x$ (note A, (A)). ∎

C'est l'analogue du Lemme 2 des dénominateurs (qui donne $2S'(1)$ modulo $s$) : changer $g$ en $gT^k$ multiplie $J$ par $u^{-k}$ et change $d$ de $kp$. Seul $J'(1)$ mod $p$ est un invariant. Cela redonne la note A.

### a.2 La version exacte : pente centrée (CALCULÉ, preuve partielle)
Soit $J=\sum c_ku^k$, d'exposants extrêmes $m\le M$, normalisé par $J(1)=p>0$. La **pente centrée** $C(J)=\sum_k\bigl(k-\tfrac{m+M}2\bigr)c_k$ ne change pas si l'on multiplie $J$ par $\pm u^k$ (le signe est fixé par $J(1)>0$).

> **Théorème a2 (pente exacte de Jones).** Pour $0<q<p$, $\gcd(p,q)=1$ :
> $$\sum_k\Bigl(k-\frac{m+M}{2}\Bigr)c_k \;=\; q+\bar q-p,\qquad M-m=2\,c(p/q).$$

*Statut.* CALCULÉ sans exception : tous les nœuds $p<400$ et 1 500 nœuds aléatoires $p<20000$ (33 864 nœuds, `exact_check.py`). Contrôle direct par `symspan.py` : tous les $p<300$, plus des $p<20000$ aléatoires, soit 25 000 nœuds. Pour chacun, la matrice canonique donne exactement les exposants $[-c,c]$ et $J'(1)=q+\bar q-p$, sans aucun échec. La preuve se réduit au lemme a1 et à un **lemme de centrage** : pour la matrice canonique $g$ ($d=p-\bar q$), les exposants de $J(g)$ vont exactement de $-c$ à $c$. Plus généralement, ce que j'observe est que pour $x=\begin{pmatrix}\alpha&\beta\\\gamma&\delta'\end{pmatrix}$ avec $\gamma>0$, le centre de $J(x)$ est $-1-\lfloor\alpha/\gamma\rfloor-\lfloor\delta'/\gamma\rfloor$ (CONJECTURÉ ; c'est compatible avec $J(Tx)=u^{-1}J(x)=J(xT)$, PROUVÉ). Le centrage n'est **pas** prouvé ici. Il découle des résultats connus suivants, que j'ai seulement vérifiés numériquement :
- (Mullins) $\;V'(-1)/V(-1)=-6\,s(q,p)+\tfrac32\sigma(p/q)$. CALCULÉ ici sur 14 018 nœuds, avec $\sigma$ donné par $\sigma=-\sum\mathrm{sgn}(b_i)$, où $p/q=[2b_1,2b_2,\dots]^-$ est la fraction continue « moins » à chiffres pairs (cette formule coïncide avec la somme de Murasugi sur $p<200$) ;
- (Hickerson) $12p\,s(q,p)=q+\bar q+p\bigl(\sum_i(-1)^{i+1}a_i-2-(-1)^{n+1}\bigr)$, où $q/p=[0;a_1,\dots,a_n]$. CALCULÉ pour $p<400$ ;
- (degrés de $V$ normalisé par $V(1)=1$, $V'(1)=0$) $\;\min\deg V+\max\deg V=\sum(-1)^{i+1}a_i-2[n\text{ impair}]-3\sigma$. CALCULÉ pour $p<150$.

En combinant ces trois formules, **la signature s'élimine** : $-2pV'(-1)/V(-1)-p(\min\deg V+\max\deg V-1)=q+\bar q$. C'est exactement le théorème a2.

> **Corollaire a3 (analogue exact du Cor. 6 des dénominateurs).** Si $p/q$ et $p/q'$ ont le même $J$ à $\pm u^k$ près (même orientation), alors $c(p/q)=c(p/q')$ et $q+\bar q=q'+\bar q'$ **comme entiers**. Pour un jumeau miroir ($p/q\sim$ miroir de $p/q'$) : $q+\bar q=2p-(q'+\bar q')$.

La note A donnait seulement $q+\bar q\equiv q'+\bar q'\pmod p$. Comme $2\le q+\bar q\le2p-2$, la congruence a deux relevés possibles, et a3 en garde un seul. Il y a un troisième invariant exact, $\Lambda=\min\deg V+\max\deg V-1$, qui donne la condition $\Lambda(q)=\Lambda(q')$ (miroir : $\Lambda\mapsto-\Lambda-2$).

### a.3 Contrôle sur le recensement (CALCULÉ)
Les **32 793 paires** du recensement vérifient toutes $(c,\;q+\bar q,\;\Lambda)$ égaux, avec la convention de miroir. Il n'y a aucune exception (`census_keys.py`). C'est une vérification indépendante du théorème a2 sur les jumeaux.

### a.4 Puissance du filtre (CALCULÉ, `filt.cpp`, 28 s)
Le calcul porte sur les paires de nœuds à miroir près, $p<20000$ (20 278 562 nœuds) :

| filtre | paires candidates | |
|---|---|---|
| note A ($q+\bar q\equiv\pm(q'+\bar q')$ mod $p$) | 12 049 492 | 100 % |
| $q+\bar q$ exact seulement | 7 631 756 | 63,3 % |
| $(c,\;q+\bar q)$ | 491 075 | 4,08 % |
| $(c,\;q+\bar q,\;\Lambda)$ | **279 970** | **2,32 %** |
| vrais jumeaux | 32 793 | 0,27 % |

Le filtre exact **retire 97,7 % des candidats de la note A**. Il reste environ 8,5 candidats par vrai jumeau. Pour les produits de deux premiers, ce qui reste après la note A est 3,0 % ($\ell=5$), 3,3 % (7), 3,1 % (11), 2,8 % (13), 3,0 % (17), 2,9 % (19), 2,5 % ($\ge23$). Pour $p=943$ : 95 candidats (note A), puis 7 (exact), pour 2 vraies paires (173–196, bloquée ; 168–332, non bloquée). Pour 667, 713, 851, 899, il reste 2, 1, 6, 3 candidats exacts et aucun jumeau. **Le filtre exact ne voit donc rien de spécial à 23** : la fraction de candidats restants est la même pour tous les $\ell$.

---

## (b) Formule de la case pour $J$, et familles

### b.1 La formule (PROUVÉ, vérifiée symboliquement sur 60 mots aléatoires, `slot_sym.py`)
> Pour $X,Y\in\mathrm{SL}_2(\mathbb Z)$ et $k\in\mathbb Z$ :
> $$\delta N\;J(X\,T^k\,Y)\;=\;u^{k}\,L_X\,L^*_Y\;-\;N\,u^{-k}\,J_X\,J_Y,\qquad L_X=J_X+\delta J_{XS},\quad L^*_Y=J_Y+\delta J_{SY}.$$

*Preuve.* Écrivons $\rho(X)=\begin{pmatrix}a&b\\Nb'&a'\end{pmatrix}$ et $\rho(Y)=\begin{pmatrix}c&e\\Ne'&c'\end{pmatrix}$. Le coin inférieur droit de $\rho(X)\rho(T)^k\rho(Y)$ vaut $u^kNb'e+u^{-k}a'c'$. De plus $J(XS)=a'-Nb'$, donc $L_X=-\delta Nb'$, et $J(SY)=Ne+c'$, donc $L^*_Y=\delta Ne$. ∎

C'est l'analogue de $(q-1)S(XT^kY)=q^kS_XJ_Y-J_XS_Y$ : deux termes en $u^{\pm k}$, chacun produit d'un morceau gauche et d'un morceau droit. **Conséquence (PROUVÉ).** Si $J_F(m)=\varepsilon u^jJ_G(m)$ avec le **même** $(\varepsilon,j)$ pour deux valeurs consécutives de $m$, alors l'égalité vaut pour tout $m$. En effet, le déterminant du système $2\times2$ en $(u^m,u^{-m})$ est $u^{-1}-u\ne0$. Et si $(X,X')$, $(Y,Y')$ sont des paires compatibles de même $\kappa$, insérer $T^k$ au point de jonction donne une famille : **toute jonction est une famille**. La réciproque est fausse a priori, car la formule n'exige que l'égalité des deux produits.

### b.2 Familles « un chiffre varie » (CALCULÉ, `fam2.py`, 4 × < 9 min)
Définition : on fait varier d'un même $t$ au plus 2 chiffres de chaque côté, avec des coefficients $\pm1$, dans les deux écritures de la fraction continue. Les paires décalées doivent être des jumeaux exacts (polynômes exacts) pour $t=1,2,3,4$, dans l'une des deux directions.

| | paires | dans une famille |
|---|---|---|
| toutes | 32 793 | **23 454 (71,5 %)** |
| non bloquées | 31 494 | 23 344 (74,1 %) |
| **bloquées** | 1 299 | **110 (8,5 %)** |
| $pq$, $\ell=5$ | 228 | 172 (75 %) |
| $\ell=7$ | 1 693 | 1 063 (63 %) |
| $\ell=11$ | 1 274 | 679 (53 %) |
| $\ell=13$ | 361 | 105 (29 %) |
| $\ell=17$ | 322 | 112 (35 %) ; bloquées : 0 sur 12 |
| $\ell=19$ | 379 | 137 (36 %) |
| $\ell\ge23$ | 1 067 | 149 (14 %) ; bloquées : 21 sur 440 |

- **Les paires bloquées sont presque toutes isolées** : 8,5 %, contre 74 % pour les autres.
- **Quand une paire bloquée est dans une famille, les autres membres sont presque tous bloqués** : sur les membres $t\in[-6,6]$ de déterminant $<20000$, 504 sont bloqués, 7 ne le sont pas, et 1 n'est pas un jumeau. Exemple : 3193/670–979, puis 5115, 7037, 8959, 10881, 12803, 14725, tous bloqués (pas $\Delta p=1922$). Contre-exemple : la famille de 3703/783–1105 contient 18207, non bloqué.
- **943 n'est dans aucune famille.** Ni 943/173–196 (deux orientations, 196 ou 255), ni 943/168–332 : la recherche élargie à 3 chiffres par côté et aux coefficients $\pm1,\pm2$ ne trouve rien (`fam943.py`). La question « tous les membres sont-ils bloqués ? » n'a donc pas d'objet pour les familles de chiffres. Les « familles » de `ETAT.md` (943 dans le monde $\kappa$ du parent 23/4, et dans celui de $b=41$, parent 82/23, 28 bloqués sur 28) sont des familles de **même rapport $\kappa$**, une autre notion, que je n'ai pas recalculée.

### b.3 Deux familles explicites pour $5r$ (PROUVÉ)
- $F_1(m)=[2,1,3,2,m,1,1,2]\;\sim\;G_1(m)=[2,2,m,1,1,1,3,2]$, de déterminant $5(25m+26)$ ;
- $F_2(m)=[2,1,3,1,1,m,2,2]\;\sim\;G_2(m)=[2,1,1,m,2,1,3,2]$, de déterminant $5(25m+24)$.

`famproof.py` construit $g=S\prod\begin{pmatrix}a_i&1\\1&0\end{pmatrix}$ et trouve $J_F(m)=J_G(m)$ exactement (même unité $(1,0)$) pour $m=1,\dots,30$. Par b.1, c'est donc vrai pour tout $m\ge1$. Ce sont des « rotations » $[A,m,B]\leftrightarrow[\tilde B,m,\tilde A]$, comme au §2.3 de briques. La non-trivialité (les deux nœuds sont distincts) est CALCULÉE pour les $m$ du recensement.

---

## (c) Lois de congruence pour $s=\ell r$ ($r$ premier, $\ell r<20000$) et l'hypothèse

### c.1 Résultats
| $\ell$ | $\ell r$ a des jumeaux $\iff$ | statut |
|---|---|---|
| 3 | **jamais** | **PROUVÉ** : mod 3, $\bar q\equiv q$ pour tout $q$, donc la note A force $q'\equiv q$ ou $\bar q$ mod $3r$, c'est-à-dire le même nœud (aussi pour le miroir). 0 candidat de la note A sur les 857 valeurs de $r$ |
| 5 | $r\equiv\pm1\pmod{25}$ | « $\Leftarrow$ » PROUVÉ pour tout $r\ge49$ (familles $F_1,F_2$, aussi pour $r$ composé) ; « $\Rightarrow$ » CALCULÉ (547 premiers, 0 exception) |
| 7 | $r\equiv\pm1,\pm2\pmod7$, sauf $r=13,19,29,71,659$ | CALCULÉ (411 premiers) ; aucun cas pour $r\equiv\pm3$ (136 premiers). C'est la **même** classe que la loi $7q$ des $q$-rationnels |
| 11 | $\pm1,\pm3$ : toujours (107/107) ; $\pm2$ : jamais (0/56) ; $\pm4$ : 50/56 ; $\pm5$ : 22/56 | CALCULÉ : pas de loi exacte mod 11 ni mod 121 |
| 13 | aucune classe pure mod 13 (de 17/41 à 36/38) | CALCULÉ |
| 17 | $\pm1,\pm5$ toujours ; $\pm6$ : 1/24 ; $\pm4$ : 5/22 ; les autres mêlés | CALCULÉ |
| 19 | $\pm1,\pm3,\pm8,\pm9$ toujours ; $\pm5,\pm6,\pm7$ rares | CALCULÉ |
| 23 | $\pm1,\pm11$ toujours ; les autres mêlés | CALCULÉ |

Les familles de b.2 qui passent par un $\ell r$ ont **toutes** un pas $\Delta p$ divisible par $\ell^2$ (CALCULÉ pour $\ell=7,11$). La classe de $r$ mod $\ell$ est donc constante le long d'une famille, et c'est là l'origine des lois. Pour $\ell=5$, le pas en $r$ est 25, d'où la loi mod 25.

### c.2 L'hypothèse « petits $\ell$ ⇒ coïncidences issues des deux mouvements par une loi de congruence »
**Réfutée sous cette forme (CALCULÉ).**
1. Pour $\ell=11,13,17,19$, l'existence de jumeaux n'obéit à aucune loi exacte mod $\ell$ ou $\ell^2$ (classes mêlées), et pourtant aucune paire n'est bloquée pour 11, 13 et 19.
2. Beaucoup de jumeaux à $\ell r$, $\ell\le19$, ne sont dans **aucune** famille : 47 % pour 11, 71 % pour 13, 64 % pour 19. Ils ne sont pas bloqués non plus.

Ce qui est vrai : la congruence explique **l'existence** pour $\ell=3$ (rien) et $\ell=5$ (familles $F_1,F_2$). Elle ne dit rien sur le blocage pour $\ell\ge7$.

### c.3 Où se trouve vraiment le seuil (CALCULÉ + PROUVÉ partiel)
Pour $p=\ell r$, la note A impose le type croisé : un premier divise $q'-q$, l'autre $qq'-1$. Les deux orientations ont donc un $t$ de dénominateur $b=\ell$ pour l'une et $b=r$ pour l'autre. Une paire est bloquée seulement si **l'orientation $b=\ell$** est séparée. Dans `obstruction/results.txt` :
- $\ell=5,7,11,13,19$ : l'orientation $b=\ell$ donne « same » dans **100 %** des cas (228, 1 693, 1 274, 361, 379) ;
- $\ell=17$ : « same » 310 fois, DIFF 12 fois ($r\ge383$, toutes du type « $\ell\mid qq'-1$ », aucune dans une famille) ;
- $\ell=23$ : DIFF 48 fois, same 126 fois ; $\ell=29$ : DIFF 392, same 501.

**PROUVÉ (standard).** $\Gamma_t$ avec $t=n/b$, $\gcd(n,b)=1$, est conjugué dans $\mathrm{GL}_2^+(\mathbb Q)$ à $\Gamma_0(b^2)$ : la matrice $\begin{pmatrix}b&n\\0&b\end{pmatrix}$ a pour diviseurs élémentaires $(1,b^2)$. Son indice est $b(b+1)$, et l'on retrouve les valeurs 552, 1722, 870, 992 des fichiers. Genre de $X_0(\ell^2)$ : 0 (5), 1 (7), 6 (11), 8 (13), 17 (17), 22 (19), 35 (23). **Donc pour $\ell=5$, le groupe $H$ de la note B est nul dans l'orientation $b=5$, et aucun produit $5r$ ne peut être bloqué par ce test (PROUVÉ). Pour $\ell=3$ il n'y a pas de jumeau (PROUVÉ).** Pour $7\le\ell\le19$, le genre est positif. Le test pourrait séparer, et il ne le fait pas, sauf 12 fois pour 17.

*Remarque (PROUVÉ).* $x^\tau=Ex^{-1}E$ avec $E=\mathrm{diag}(1,-1)$, donc $\psi_*=-\iota_*$, où $\iota$ est une involution anti-holomorphe de $X_t$. L'obstruction vit dans $(1+\iota_*)H_1$, de rang $g$. Elle n'est donc pas nulle a priori pour $\ell\ge7$.

**CONJECTURÉ.** Le seuil est une propriété des groupes $G_\kappa$ attachés aux parents de déterminant $\ell$ (orientation $b=\ell$) : l'homomorphisme $x\mapsto[x]-[\psi x]$ de $G_\kappa$ vers $H_1(X_0(\ell^2))$ serait nul pour tous les parents de déterminant 7, 11, 13, 19, nul pour presque tous ceux de 17, et non nul pour 23/4 (le premier parent « spécial » de `spec.txt`, de fraction continue négative $[6,4]$). Je n'ai pas calculé $G_\kappa$. C'est la piste à suivre ; la question « qu'est-ce qui distingue 23/4 de 23/7 » de `ETAT.md` reste ouverte.

**Pourquoi 943 est le premier.** Il faut $\ell\ge23$ des deux côtés de fait (17 ne bloque qu'à partir de $r=383$, d'où 6511). Les produits $23r$ et $29r$ plus petits sont 667 = 23·29, 713 = 23·31, 851 = 23·37 et 899 = 29·31. Ils n'ont aucun jumeau : il leur reste seulement 2, 1, 6 et 3 candidats exacts, tous faux. 943 = 23·41 est le premier à en avoir (2 paires), et l'une est bloquée. Le « premier échec à 943 » combine donc trois choses : une condition sur $\ell$ (CALCULÉ : rien sous 23, sauf 17 tardif), la rareté des jumeaux pour $r$ petit, et le hasard du premier $r$ qui en a un.

---

## Fichiers
`jl.py` (J exact, Dedekind, signature) · `fit.py`, `fit2.py`, `sig.py`, `sig2.py`, `degs.py`, `lift.py` (recherche des identités) · `omega.py`, `exact_check.py`, `symspan.py` (vérifications de a2) · `census_keys.py` (32 793 paires) · `filt.cpp`, `filt_all.txt` (filtre, par $p$ : note A, $T$, $(c,T)$, $(c,T,\Lambda)$) · `slot_check.py` (abandonné, convention fausse), `slot_sym.py` (formule de la case) · `fam.py`, `fam2.py`, `fam2_*.pkl`, `famstat.py`, `fam7.py`, `fam943.py`, `famproof.py` (familles) · `classes.py`, `laws.py`, `laws2.py`, `parents.py` (lois, blocages).

**Résultat négatif gardé.** Un premier essai d'ajustement de la pente centrée sur $(12p\,s,\,p\sigma,\,p)$ échoue (`fit.py`). Il faut l'étendue normalisée par $V'(1)=0$, ou bien directement $q+\bar q$.

# Briques — d'où viennent les coïncidences $S_{a/s}=S_{b/s}$ pour $s$ composé ?

> **Corrections (audit du 28 déc. 2026, `../../3-exact-slope/audit/AUDIT.md`).** (1) La loi « 7q : q ≡ ±1, ±2 mod 7 » est **fausse telle qu'énoncée** : 14 et 35 n'ont aucune coïncidence. Énoncé corrigé, et sens « si » prouvé, dans `../../4-laws-and-moves/loi3q/REPORT.md` : q ≡ ±1, ±2 mod 7 et q ∉ {2, 5}. (2) « L'exception 17 s'explique » va trop loin : l'absence de coïncidence pour 68 est une recherche exhaustive, et elle se déduit des invariants prouvés (même degré, même a* − a). (3) L'exemple 228, annoncé prouvé, n'avait pas de script ; l'audit l'a prouvé symboliquement.


*Agent « briques », 28 déc. 2026. Dossier : `/home/claude/note43_composes/briques/`. Rien n'a été écrit dans `/home/claude/jones`, rien n'a été publié.*

Statuts : **PROUVÉ** (preuve écrite ici, ou identité symbolique vérifiée exactement), **CALCULÉ** (calcul exact sur une plage finie), **CONJECTURÉ**. Nous ne revendiquons aucune nouveauté : la recherche bibliographique a été très courte (KMRWY arXiv:2403.08446 ; littérature sur les « fence posets », dont $S$ est le polynôme de rang — McConville–Sagan–Smyth, Oğuz–Ravichandran — non lue en détail).

Données : `../eq12000.txt`, soit 48 050 classes et **49 134 paires** non triviales, avec $s<12000$. Conventions : $[a_1,\dots,a_r]$ désigne la fraction continue régulière de $a/s\in(0,1)$ ; une classe contient un représentant par paire $\{a,-a^{-1}\}$.

---

## 1. Arithmétique

### 1.1 Quels $s$ ? (CALCULÉ, $s<12000$)
- 5 437 valeurs de $s$ ont des coïncidences. La plus petite est $s=24$. Il n'y a **aucun premier**, comme le veut le théorème.
- **Puissances de premiers** : seulement $13^2, 29^2, 37^2, 89^2, 97^2, 109^2, 13^3, 17^3$. Ce sont toutes des puissances de $\ell\equiv1 \pmod 4$, comme le prévoit le Cor. 4. Mais beaucoup de puissances de $\ell\equiv1\pmod 4$ n'en ont **pas** : $5^k$, $17^2$, $41^2$, $53^2$, $61^2$, $73^2$, $101^2$.
- **$2^k$ : aucune coïncidence**, alors que le théorème autorise des paires ($b\equiv a+2^{k-1}$, ou $b\equiv -a^{-1}+2^{k-1}$). Statut : CONJECTURÉ pour tout $k$.
- **$s=2p$, $p$ premier : jamais.** C'est PROUVÉ par le théorème. Comme $a,b$ sont impairs, le facteur 2 divise les deux facteurs. Donc $p$ divise $a-b$ ou $ab+1$, et la congruence modulo 2 est automatique. Plus généralement, $s=2\ell^e$ avec $\ell\equiv3\pmod 4$ ne donne rien.
- **La partie 2-adique se comporte comme un premier $\equiv 3 \pmod 4$** (CALCULÉ). Dans les 49 134 paires, si $4\mid s$, alors $2^{v_2(s)}$ divise entièrement $a-b$ ou entièrement $ab+1$. Il n'y a jamais de partage.
- Partage pour $s=pq$ impair sans facteur carré : les 11 440 paires sont toutes du type « un premier divise $a-b$, l'autre divise $ab+1$ » (CALCULÉ). Un premier qui divise les deux facteurs n'apparaît que pour $\ell\equiv1\pmod 4$, et seulement quand $\ell^2\mid s$ ou qu'il y a d'autres facteurs. Exemples de comptes : 'both' pour $5$ (3 666 paires), $13$ (432), $17$ (222).

Plus petit $s$ par type de factorisation : $p^2$ : 169 ; $p^3$ : 2197 ; $pq$ : 51 ; $p^2q$ : 63 ; $p^3q$ : 24 ; $pqr$ : 78 ; $p^2qr$ : 60 ; $pqrs$ : 210. Les comptes par type sont dans la sortie de `arith.py`. Par exemple, $pq$ : 1 140 valeurs de $s$ sur 3 101 ; $pqr$ : 1 412 sur 2 170 ; $pqrs$ : 470 sur 552.

### 1.2 $s=pq$ selon le plus petit facteur $p$ (CALCULÉ, $s<12000$)
Fraction des $s=pq$ qui ont des coïncidences : $p=2$ : 0/782 ; $p=3$ : 182/548 ; $p=5$ : 34/354 ; $p=7$ : 173/263 ; $p=11$ : 110/176 ; $p=13$ : 124/151 ; $p=17$ : 93/119 ; $p=19$ : 90/107 ; $p=23$ : 70/89 ; ensuite la fraction décroît, car $q<12000/p$ devient petit.

**Il n'y a pas de seuil net comme pour les jumeaux de Jones.** En revanche, les petits $p$ obéissent à des lois de congruence exactes. Il n'y a aucune exception dans la plage :

| $s$ | coïncidence non triviale $\iff$ | statut |
|---|---|---|
| $3q$ ($q$ premier) | $q\equiv\pm1 \pmod 9$ | CALCULÉ ($q<4000$), 0 exception |
| $4p$ ($p$ premier) | $p\equiv\pm1\pmod{16}$, sauf $p=17$ | CALCULÉ ($p<3000$) |
| $5q$ ($q$ premier) | $q\equiv\pm1\pmod{25}$ | CALCULÉ ($q<2400$), 0 exception |
| $7q$ ($q$ premier) | $q\equiv\pm1,\pm2\pmod 7$ | CALCULÉ ($q<1715$), 0 exception |
| $11q$, $13q$, … | ce n'est plus une condition sur la classe de $q$ modulo $p$ ou $p^2$ (classes partielles) | CALCULÉ |

Le sens « $\Leftarrow$ » des lignes 3q, 4p et 5q est expliqué et **prouvé** par le Théorème B ci-dessous, et l'exception $p=17$ aussi. Le sens « $\Rightarrow$ » est seulement CALCULÉ. Pour $7q$, les classes $\pm2 \pmod 7$ viennent d'autres familles, non identifiées.

---

## 2. Construction : le mécanisme « case libre »

### 2.1 La formule de la case (PROUVÉ)
Modèle : $T_q=\begin{pmatrix}q&1\\0&1\end{pmatrix}$, $S_q=\begin{pmatrix}0&-q^{-1}\\1&0\end{pmatrix}$, $M(c)=T_q^cS_q$. Soient $X$, $Y$ des produits de ces matrices. La ligne du bas de $X$ est $(S_X,D_X)$ et la première colonne de $Y$ est $(R_Y,S_Y)$. Alors

$$\boxed{\;(q-1)\,S(X\,T_q^{k}\,Y)=q^{k}\,S_X\,J^{c}_Y\;-\;J^{r}_X\,S_Y,\qquad J^c_Y=S_Y+(q-1)R_Y,\quad J^r_X=S_X+(1-q)D_X.\;}$$

*Preuve.* On a $T_q^k=\begin{pmatrix}q^k&[k]\\0&1\end{pmatrix}$, donc $S(XT^kY)=S_X(q^kR_Y+[k]S_Y)+D_XS_Y$, et $[k]=(q^k-1)/(q-1)$. ∎ La formule a aussi été vérifiée en polynômes exacts sur 500 cas aléatoires (`slotcheck.py`).

**Qui sont $J^c$, $J^r$ ?** (CALCULÉ, $2\le s\le150$, tous les $a$, soit 6 708 cas sans exception, `jc2.py`.) Pour la matrice de $a/s$, le polynôme $J^c$ est égal, à $\pm q^k$ et au retournement $q\leftrightarrow q^{-1}$ près, au polynôme de Jones normalisé $J_{s/a}=qR_{s/a}+(1-q)S_{s/a}$ de KMRWY (4.3). Le polynôme $J^r$ est celui du même nœud $s/a^{\pm1}$. Une « case » est un chiffre $c$ de la fraction continue négative, ou un bloc $M(2)^k$, conjugué à $T^{-k}$. On a dans les deux cas $S=\alpha+q^{t}\beta$, où $t$ est la variable de la case, et **$\alpha,\beta$ sont chacun un produit (un polynôme « $S$ » d'un morceau) × (un polynôme « Jones » de l'autre morceau)**.

**Conséquence (PROUVÉ).** Deux fractions $u=[A,m,B]$ et $v=[A',m',B']$ restent égales quand on ajoute le même $t$ à $m$ et à $m'$, pour tout $t\ge0$, si et seulement si les deux produits coïncident séparément, à des unités près. Il suffit de vérifier l'égalité pour deux valeurs consécutives de $t$. Plus généralement, avec $d$ cases mobiles, $S$ est un polynôme de degré $\le d$ en $Q=q^t$, et $d+1$ valeurs suffisent. Toutes les familles ci-dessous sont donc **prouvées pour tout $t$**, et pas seulement observées.

C'est l'analogue exact du « join » de la note B. Chez Jones, le join de deux paires compatibles de même rapport conserve la diagonale de $\rho$. Ici, on conserve le coin inférieur gauche, et la condition porte sur des produits mixtes $S\times J$ des morceaux.

### 2.2 Couverture (CALCULÉ, 49 134 paires)
| mécanisme | paires | cumul |
|---|---|---|
| famille à **une case** (`fam1.py`, preuve à 2 valeurs) | 40 820 | **83,1 %** |
| + familles à plusieurs cases, directions 0/1 (longueur ≤ 9, `famM.py`) | 2 824 | 88,8 % |
| + idem, longueur ≤ 16 et ≤ 4 cases (`famK.py`) | 439 | **89,7 %** |
| non expliquées par une famille affine 0/1 | 5 051 | 10,3 % |

- Les 5 051 restantes ont surtout de longues fractions continues : seules 55 ont une fraction continue de longueur ≤ 6 de chaque côté. La plupart sont probablement des limites de la recherche.
- Il y a des vraies familles avec un coefficient 2. Exemple : $228$, $(47,59)$, $[4,1,5,1,2,2]+t(1,1,2,0,1,1)\sim[3,1,6,2,1,2]+t(1,1,2,1,0,1)$, prouvé.
- **Premières non expliquées** : $169$, $(31,44)$ : $[5,2,4,1,2]$ vs $[3,1,5,3,2]$ ; $169$, $(60,73)$ ; $221$, $(41,58)$ ; $296$, $(47,121)$ ; $299$ ; $357$ ; $390$ ; $429$. Pour $169=13^2$, aucune famille avec des directions dans $\{0,1,2\}$ et une longueur ≤ 6. Ce sont des candidates « sporadiques » (CONJECTURÉ).
- Type d'échange dans les familles à une case (`exch.py`, factorisations exactes). Dans ≈ 85 % des cas (34 758 sur 40 820), l'un des deux produits est un **échange croisé pur** (les deux facteurs de $u$ se retrouvent dans $v$, permutés entre morceau gauche et morceau droit), et l'autre produit exige un **échange de facteurs irréductibles**. Dans ≈ 15 % des cas, un produit est identique facteur par facteur et l'autre exige un échange. Il y a 16 cas d'échange des deux côtés. La condition est donc récursive : elle porte sur des factorisations de polynômes $S$ et $J$ de dénominateurs plus petits.

### 2.3 La « rotation » $[A,m,B]\to[\tilde B,m,\tilde A]$ (CALCULÉ)
Une règle explicite explique **50,4 % des paires** (24 769 sur 49 134 ; 61 % des 2 000 premières), avec `gen2.py`. La paire vient de $u=[A,m,B]$ et de $v=[F(B),m,F(A)]$, où l'on garde la case du milieu $m$ et où l'on échange les deux morceaux. Ici $F$ est :
- soit une autre écriture de la même fraction ($[\dots,x,1]\leftrightarrow[\dots,x+1]$, ce qui change la parité, donc la lettre L/R du bloc $m$) : 10 723 paires ;
- soit le complément $x\mapsto1-x$ : 13 949 paires (quelques dizaines de cas mixtes).

Exemple : $[4,2,m,1,2]\sim[3,m,1,3,2]$, avec $[3]=1-[1,2]$ et $[1,3,2]=1-[4,2]$.

Test de validité de la règle : toutes les compositions de somme ≤ 10, avec toutes les écritures possibles. Chaque fois que $[A,m,B]$ et $[F(B),m,F(A)]$ ont le **même dénominateur**, on a $S$ égal ou $S$ retourné. Il n'y a **aucun échec** : 2 070 cas, dont 32 non triviaux (`swaptest.py`). Statut : CONJECTURÉ en général. Un bloc du milieu de longueur 2 à 4 n'ajoute presque rien : 12 paires sur 4 000.

**Résultat négatif.** Il n'y a pas d'explication par permutation ou rotation cyclique des mots L/R entiers : 0 sur 3 100 paires (`cyc.py`). Le nombre de lettres L et R change d'un membre à l'autre.

### 2.4 Familles explicites (PROUVÉ, identités symboliques exactes, `sym3.py`, `symfam.py`)
**Théorème A.** Pour tout $k\ge1$, $S_{[k+3,\,k,\,k+3]}=S_{[k+1,\,k+4,\,k+1]}=(q^2-q+1)\,[k+1]_q[k+2]_q[k+3]_q$, avec $s=(k+1)(k+2)(k+3)$. Cela donne 24, 60, 120, 210, … C'est la seule famille parmi les palindromes $[n,m,n]$ (CALCULÉ, $n<40$, $m<80$). Formule générale : $S_{[n,m,n]}=[n]_q\bigl(1+q[m]_q[n]_q+q^{m+n}\bigr)$.

**Théorème B.** Soit $p\ge3$ et $m\ge1$. Alors :
- $S_{[p+1,\,p-2,\,1,\,m,\,p]}=S_{[p-1,\,1,\,m,\,p+1,\,p-1]}$, avec $s=p\,Q$, $Q=p^2(m+1)-1$ ;
- $S_{[p+1,\,p-1,\,m,\,1,\,p-1]}=S_{[p,\,m,\,1,\,p,\,p-1]}$, avec $s=p\,Q$, $Q=p^2(m+1)+1$.

Ces égalités sont **non triviales**. Dans le premier cas, $b-a=p(m+2)$ et $ab+1=Q\,(mp^2-mp+p^2-2)$. Dans le second, $b-a=mp$ et $ab+1=Q\,(mp^2-mp+p^2-2p+2)$. Comme $0<b-a<s$ et $p\nmid$ le second facteur quand $p\ge3$, aucune des deux symétries triviales ne s'applique.

**Corollaire.** Si $Q\equiv-1\pmod{p^2}$ et $Q\ge2p^2-1$, ou si $Q\equiv1\pmod{p^2}$ et $Q\ge2p^2+1$, alors $pQ$ a une coïncidence non triviale. Cela explique les lois $3q$, $4p$ et $5q$ du §1.2, sens « $\Leftarrow$ ». L'exception $4\cdot17$ s'explique aussi : $17<2\cdot16+1$. La réciproque est CONJECTURÉE pour $p=3,4,5$. Elle est fausse pour $p=7$.

---

## 3. Lien avec les jumeaux de Jones

- **Aucune paire commune** (CALCULÉ). Nous avons pris les 29 384 classes $S$ à $s$ impair, et le recensement Jones `census/coincidences.txt.gz` (lu seulement), restreint à $p<12000$. Nous avons associé $a\mapsto$ le nœud $s/a$, à l'image miroir près. Aucune paire $S_{a/s}=S_{b/s}$ n'est un couple de jumeaux de Jones, et inversement. Les ensembles de déterminants se recoupent en partie seulement (1 848 valeurs communes, pour environ 2 650 de chaque côté). Jones a $7^2$, $3^4$, $11^2$, que $S$ n'a pas, et $S$ a $13^2$, que Jones n'a pas. C'est cohérent avec les deux règles de divisibilité : $\ell\mid$ les deux facteurs exige $q^2\equiv1$ pour Jones, et $a^2\equiv-1$ pour $S$.
- **Lien structurel (PROUVÉ, §2.1).** Le lien ne passe pas par une égalité de polynômes de Jones au même déterminant. Il passe par la formule de la case : les coïncidences de $S$ dans une famille sont exactement des identités $S_X\,J_Y\doteq S_{X'}\,J_{Y'}$ et $J_X\,S_Y\doteq J_{X'}\,S_{Y'}$ entre les morceaux, où les $J$ sont des polynômes de Jones (CALCULÉ, §2.1). Les jumeaux de Jones des morceaux peuvent donc servir de briques, mais un jumeau seul ne suffit pas : il faut les deux produits.
- Non testé : une coïncidence $S$ en $s$ entraîne-t-elle un jumeau de Jones à un autre déterminant ?

---

## 4. Ce qui reste ouvert
1. Une règle complète : il faudrait classer les échanges de facteurs dans $S\cdot J$, ce qui est récursif. Il faut aussi expliquer les ≈ 10 % restantes, en particulier les cas courts comme $169$, $(31,44)$.
2. Prouver la règle de rotation du §2.3, ou trouver un contre-exemple plus grand.
3. Le sens « $\Rightarrow$ » des lois $3q$, $4p$, $5q$. Les dérivées secondes (Lasker) donnent peut-être la condition modulo $p^2$, mais nous ne l'avons pas étudié : c'est le travail d'un autre agent.
4. L'absence totale de coïncidences pour $2^k$, et pour $5^k$ et $17^2$.

## Fichiers
`lib.py` (S exact, fractions continues), `arith.py`, `arith2.py`, `split.py`, `pq*.py` (arithmétique) ; `fam1.py` → `fam1_all.txt`, `famM.py` → `famM_all.txt`, `famK.py` → `famK_all.txt` (familles) ; `exch.py` (types d'échange) ; `gen2.py` → `gen2_all.txt` et `gen3.py` (règle de rotation) ; `swaptest.py`, `crule*.py`, `cyc.py` (tests, dont des résultats négatifs) ; `sym3.py`, `symfam.py` (preuves symboliques) ; `slotcheck.py`, `jc2.py` (formule de la case, lien avec Jones) ; `jonesrel.py` (comparaison avec le recensement Jones).

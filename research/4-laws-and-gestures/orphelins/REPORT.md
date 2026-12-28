# Orphelins — les coïncidences $S_{a/s}=S_{b/s}$ hors familles affines

*Agent « orphelins », 28–29 déc. 2026. Dossier : `research/4-laws-and-gestures/orphelins/`. J'ai seulement lu `note43_composes/` et `note45/{loi3q,main}`. Rien n'a été publié.*

Statuts : **PROUVÉ** (preuve écrite, ou identité vérifiée en polynômes exacts avec un argument de récurrence), **CALCULÉ** (calcul exact ou haché sur une plage finie ; je précise lequel), **CONJECTURÉ**. Je ne revendique aucune nouveauté.

Données de départ : les 5 051 paires « None » de `briques/famK_all.txt`, c'est-à-dire non expliquées par une famille affine à directions 0/1.

---

## 0. Résumé

1. **Mécanisme nouveau : le pompage de blocs (PROUVÉ).** On répète un bloc de lettres $B$ dans le mot $L/R$ de chaque membre : $u(t)=A\,B^t\,C$ et $v(t)=A'\,B'^t\,C'$. Si $|B|=|B'|$, si $\operatorname{tr}M_B=\operatorname{tr}M_{B'}$ et si l'égalité vaut pour deux valeurs de $t$, alors elle vaut pour tout $t\ge0$. La preuve est une ligne : Cayley–Hamilton.
   - Les familles affines de `briques` en sont le cas $|B|=1$.
   - Le pompage n'est **pas** une famille affine en chiffres : la longueur de la fraction continue change.
2. **Couverture des 5 051 orphelines (CALCULÉ, chaque famille vérifiée exactement)** :

| mécanisme | paires | reste |
|---|---|---|
| un bloc, la paire est le membre $t=1$ (`pump3.py`) | 3 576 | 1 475 |
| deux blocs pompés ensemble, $A B_1^t C B_2^t D$ (`pump2b.cpp`) | 60 | |
| insertion : la paire est la base $t=0$, bloc de longueur ≤ 10 / 13 / 15 (`pumpins.cpp`) | 1 104 + 261 + 31 | **19** |

   Il reste **19 paires**, soit environ 10 à symétrie près, dans les limites de la recherche.
3. **169, (31,44) (PROUVÉ).** Cette paire est le membre $t=1$ de la famille
   $$[5,(1,2)^{t-1},2,4,1,2]\;\sim\;[3,1,5,(2,1)^{t-1},3,2],$$
   de dénominateurs $65,169,611,2275,8489,31681,\dots$, avec $s_{t+1}=4s_t-s_{t-1}$.
   - Tous ces dénominateurs sont multiples de 13 : $s_t=13\cdot(5,13,47,175,653,\dots)$.
   - La base $t=0$ est **le même mot** $[3,1,4,1,2]$ ($17/65$). On y insère $L^2R$ à un endroit et son « retourné-échangé » $LR^2$ à un autre.
   - $169=13^2$ est une coïncidence arithmétique : c'est le cas $c_1=13$.
4. **$\ell^2$ (CALCULÉ) : aucun critère arithmétique trouvé.** La liste pour $\ell<12000$ compte 36 premiers, avec une densité qui décroît. Une vingtaine de critères testés échouent. $28657^2$ (Fibonacci) n'en a pas. En revanche $17^3$, $41^3$, $53^3$, $73^3$ en ont, et **$5^8$, $5^9$ en ont**.
5. **Les 55 courtes (CALCULÉ).** 49 relèvent du pompage à un bloc, 3 de l'insertion ou du double pompage. 3 restent orphelines : 3591, 4235, 7791.

---

## 1. Le pompage de blocs

**Modèle.** Une fraction $[a_1,\dots,a_n]$ dans $(0,1)$ donne le mot $L^{a_1}R^{a_2}\cdots$. On prend $R=\begin{pmatrix}q&1\\0&1\end{pmatrix}$ et $L=\begin{pmatrix}q&0\\q&1\end{pmatrix}$. Alors $S$ est l'entrée $(2,1)$ ou $(2,2)$ de $M_w$, selon la dernière lettre, à une puissance de $q$ près. Ce point est vérifié sur 300 fractions aléatoires et sur les deux écritures (`word.py`). Le préfixe $R$ ne change pas la ligne du bas.

**Proposition P (PROUVÉ).** Soit $E_u(t)=e^\top M_A M_B^t M_C f$, une entrée fixe, et de même $E_v(t)$ pour $A',B',C'$.
- **Un bloc.** Si $|B|=|B'|$ (donc $\det=q^{|B|}$ des deux côtés) et $\operatorname{tr}M_B=\operatorname{tr}M_{B'}$, alors $E_u$ et $E_v$ vérifient la même récurrence $x_{t+2}=\operatorname{tr}\cdot x_{t+1}-q^{|B|}x_t$ (Cayley–Hamilton). Donc $E_u(t)=q^eE_v(t)$ pour $t=0,1$ entraîne l'égalité pour tout $t$.
- **Deux blocs pompés ensemble.** $E(t)$ est linéaire en $(M_{B_1}\otimes M_{B_2}^{\top})^t$. Elle vérifie donc une récurrence d'ordre 4, déterminée par les polynômes caractéristiques. Il suffit de $t=0,\dots,3$.

**Remarques.**
- Le cas $|B|=1$ redonne la formule de la case : $M_R^t$ a pour valeurs propres $q$ et $1$.
- **Égalités de traces.** On a $\operatorname{tr}M_w=\operatorname{tr}M_{w'}$ quand $w'$ est une rotation de $w$, ou une rotation de $\mathrm{swrev}(w)$ (renverser, puis échanger $L$ et $R$). La raison : $L=D R^\top D^{-1}$ avec $D=\operatorname{diag}(1,q)$. Mais beaucoup de paires utilisent d'**autres** égalités de traces : ce sont des « coïncidences de traces », des briques d'un niveau au-dessus.
- **Vérification.** Chaque famille annoncée a été vérifiée en polynômes exacts : $E(0)$ et $E(1)$, ou $t=0..3$ pour deux blocs (`verify.py`, `verall.py`, `verins.py`, 0 échec). La recherche passe par un hachage modulo $2^{61}-1$, ce qui ne peut pas créer de faux négatifs sur l'égalité.

**Types (CALCULÉ, première famille trouvée pour chacune des 3 576 paires à un bloc).**
- Relation entre $B$ et $B'$ : rotation 1 124, swrev 1 224, autre égalité de trace 1 228.
- Base $t=0$ : **le même mot des deux côtés dans 943 cas**. La paire naît alors d'une paire triviale, par deux insertions différentes dans un même mot.

**Observation (CALCULÉ, CONJECTURÉ en général).** Dans les 5 026 familles trouvées, $\gcd(s_0,s_1,s_2)>1$. Les dénominateurs d'une famille ont donc **toujours un diviseur commun fixe** : la récurrence le propage à tous les $s_t$. Ce diviseur est le « premier porteur ». Cela rejoint le constat de `loi3q` : les blocs ont des dénominateurs multiples de $L$. Ici, c'est la famille entière qui est portée par $L$.

**Négatifs.**
- Aucune famille affine à coefficients dans $\{0,1,2\}$ (≤ 3 cases) sur les 60 premières orphelines restantes.
- Aucune famille à coefficients dans $\{0,..,3\}$ sur les 6 courtes restantes.
- Le candidat $4235\to7791$, de direction $(1,0,0,0,2,1)$ contre $(1,0,0,2,0,1)$, n'est **pas** une famille : l'égalité échoue en $t=-1$ et en $t=2$.
- Un changement d'échelle $\operatorname{tr}B=q^c\operatorname{tr}B'$ est impossible, car $\operatorname{tr}(0)=1$.

## 2. 169 et les puissances de 13

**La paire 169.** $S_{31/169}$ est irréductible sur $\mathbb Q$, de degré 13 (CALCULÉ, sympy). Il n'y a donc pas de brique multiplicative dans $S$ lui-même. La paire $(60,73)$ est son image miroir : $S$ est retourné.

**La famille (PROUVÉ).** Proposition P avec $u(t)=L^3(L^2R)^tRL^4RL^2$ et $v(t)=L^3RL^4(LR^2)^tRL^2$.
- Les membres $t=2,3,4$, soit $611=13\cdot47$, $2275$ et $8489$, figurent bien dans `eq12000.txt`.
- La même paire est aussi la base d'une autre famille, par insertion de $LRR$ et $LLR$ : $s_t=169,442,1599$, tous multiples de 13.

**Réponse à la question du coordinateur : est-ce un échange de blocs de dénominateurs multiples de 13 ?** Non (CALCULÉ, `swapchk.py`).
- Aucun sous-bloc contigu propre des fractions continues de 31/169, 44/169 et de leurs formes $-1/x$ n'a un dénominateur multiple de 13.
- Aucune des 60 paires $\ell^2$ ($\ell<2000$) n'est un échange pur $[A,m,B]\sim[F(B),m,G(A)]$, avec $F,G\in\{\mathrm{id},1-x\}$.
- Aucune des 5 051 orphelines non plus, ce qui est cohérent : un échange pur est une famille à une case en $m$.

Le 13 ne vient pas des blocs. Il vient de la **famille** : base $65=5\cdot13$, puis $13\mid s_t$ pour tout $t$. Le facteur 5 de la base disparaît dès $t=1$.

**$13^3=2197$ (CALCULÉ).** Deux mécanismes, sans lien avec la famille de 169 (2197 n'est pas dans $65,169,611,\dots$) :
- **Échanges purs** avec des blocs de dénominateurs multiples de 13, ce qui correspond au mécanisme `loi3q` :
  - $[7,4,2,2,6,2]\sim[6,2,2,7,4,2]$, avec les blocs $[7,4]$ (65) et $[2,6,2]$ (13) ;
  - $[6,2,1,6,8,2]\sim[6,8,2,1,6,2]$, avec les blocs 13 et 104.

  Avec leurs miroirs, cela fait 4 des 6 classes.
- **Pompage** pour les 2 autres classes : base $234=2\cdot3^2\cdot13$, $s_t=234,2197,19539,\dots$
- **$17^3$** : famille de base $34$, avec $s_t=34,4913,697612,\dots$
- **$29^2$** et **$37^2$** : bases de dénominateur $\ell$ lui-même ($[2,1,1,1,3]=\cdot/29$, $[2,3,5]=\cdot/37$), avec $s_1=\ell^2$.

## 3. Pour quels $\ell$ a-t-on des coïncidences en $\ell^2$ ?

**Recensement (`ppow.cpp`).** Les seuls candidats ont $a^2\equiv-1 \pmod\ell$ (Théorème 1 et Cor. 4). Cela fait $2\ell$ valeurs par $\ell$, donc la recherche est très rapide. On hache en deux points modulo $2^{61}-1$, puis on regroupe par $(\text{hash},a^*-a)$.
- Le résultat redonne exactement les données $s<12000$.
- Les 60 paires avec $\ell<2000$ sont vérifiées en polynômes exacts : 60/60. Au-delà, le résultat est CALCULÉ par hachage.

**Liste, $\ell<12000$ (36 premiers sur 707 qui sont $\equiv1 \pmod 4$)** : 13, 29, 37, 89, 97, 109, 193, 197, 233, 257, 281, 293, 421, 449, 577, 661, 929, 953, 1153, 1289, 1297, 1597, 1609, 1861, 1993, 2069, 2113, 2269, 2477, 2549, 3313, 3617, 3673, 4289, 5741, 11369.

**Densité par tranche $[2^k,2^{k+1})$**, nombre avec coïncidence sur nombre de premiers : 3/6, 3/10, 5/21, 4/38, 7/66, 8/127, 2/233, 1/198. La densité **décroît**. Ce n'est pas le comportement d'un critère de congruence, qui aurait une densité positive.

**Critères testés, tous négatifs (`crit.py`)** : aucun ne sépare les 36 « oui » des 671 « non ».
- $\ell$ modulo 3, 5, 8, 12 et 16 ;
- 2 résidu quartique ;
- 3, 5 et 13 résidus quadratiques ;
- $\ell=x^2+y^2$ : $x \bmod 4$, $x \bmod 3$, $y \bmod 3$, $y \bmod 8$ ;
- indice de l'ordre de 2 ;
- point d'entrée de Fibonacci ;
- $\sqrt{-1}\bmod\ell$ (petit ou non, classe modulo 4) ;
- $(i^2+1)/\ell \bmod 4$.

Fibonacci a l'air prometteur (13, 89, 233, 1597), mais $28657^2$ n'a **aucune** coïncidence.

**Autres puissances (CALCULÉ, hachage)** :
- $\ell^3$ avec coïncidence, pour $\ell<300$ : 13, 17, 37, 41, 53, 73, 97, 101, 109, 149, 181, 193, 197, 229. Il n'y en a pas pour 29, 61, 89, 113, …
- $\ell^4$ : il y en a pour $\ell=13,17,29,37,41,53,61$ ; il n'y en a pas pour $5^4$.
- **$5^8=390625$ a des coïncidences**, vérifiées en polynômes exacts : $(116318,178818)$ et $(82932,145432)$. **$5^9$ en a aussi**, vérifiées exactement. Il n'y en a pas pour $5^2,\dots,5^7$.

**Conclusion (CONJECTURÉ).** Il n'y a pas de critère arithmétique exact. Pour $s=\ell^e$, il n'y a que $\approx 2\ell^{e-1}$ classes candidates. Une coïncidence demande qu'une famille de pompage, portée par $\ell$ (base multiple de $\ell$), atteigne exactement $\ell^e$. C'est un événement de type « accident », plus probable quand $e$ grandit : $5^8$, et tous les petits $\ell^4$. L'absence chez $5^k$ ($k\le7$) et $17^2$ est un effet de petite taille, pas une loi.

## 4. Les 55 orphelines courtes (longueur ≤ 6)

**Bilan (CALCULÉ, familles PROUVÉES).**
- **49 sont des membres $t=1$ d'une famille à un bloc.** Le motif dominant est $[x+1,\dots]\sim[x-1\text{ ou }x-2,\dots]$, avec un premier chiffre qui baisse de 1 ou 2 et un dernier chiffre souvent égal. Par exemple $[6,2,8,2,5]\sim[3,2,9,6,3]$.
  - Base : même mot dans 16 cas (swrev 13, autre 3), mots distincts dans 33 cas (rotation 21, swrev 8, autre 4).
- **3 autres** :
  - 549 est un double pompage (blocs $L^6R$ et ses partenaires) ;
  - 575 est la base d'une insertion : $RLRRRL$ et $LLLRLR$, avec $s_1=6808$ ;
  - 1161 est la base d'une insertion de longueur 7.
- **3 restent orphelines** : 3591 $(523,656)$, 4235 $(586,656)$, 7791 $(947,1045)$.
  - 4235 et 7791 ont le même gabarit : $[x,4,2,2,y,z]\sim[x-1,2,5,y,2,z]$. Mais ce n'est pas une famille (§1).

**Les 19 restantes (avec leurs miroirs) : 2832, 4235 (×2), 6120, 7791 (×2), 8509, 9264, 9325, 10823, 11526, 11880.** Elles sont non expliquées par :
- le pompage à 1 bloc (toutes longueurs) ;
- le pompage à 2 blocs (longueur ≤ 30) ;
- l'insertion (bloc ≤ 15) ;
- l'échange pur.

Ce sont des candidates sporadiques (CONJECTURÉ), ou des insertions de blocs plus longs, ou des pompages à 3 blocs (non testé).

## 5. Ce qui reste ouvert
1. Prouver que toute famille de pompage non triviale a $\gcd(s_t)>1$. Identifier le premier porteur à partir de $(A,B,C)$.
2. Classer les « coïncidences de traces » $\operatorname{tr}M_B=\operatorname{tr}M_{B'}$ qui ne viennent ni d'une rotation ni de swrev : 1 228 cas. C'est le même problème, un cran plus bas.
3. Les 19 dernières : tester l'insertion de 2 blocs, les blocs plus longs et le pompage à 3 blocs.
4. Le lien avec le type mixte « Jones = $q$-dénominateur » (`cases/REPORT.md`) n'est **pas étudié**.

## Fichiers
- `word.py` : modèle $L/R$.
- `pump2.py`, `pump3.py` : pompage à 1 bloc. Sortie dans `p_all.txt`.
- `pump2b.cpp` : 2 blocs. Sortie dans `rest1_p2.txt`.
- `pumpins.cpp` : insertion. Sorties dans `rest1_ins.txt`, `rest2_ins13.txt`, `rest3_ins15.txt`.
- `verify.py`, `verall.py`, `verins.py` : vérification exacte. Sorties `verified_*.txt`.
- `rest4.txt` : les 19 restantes.
- `aff.py` : affine à coefficients ≤ 3.
- `fam169.py`, `famshow.py`, `insshow.py`, `basestat.py`, `gcdfam.py` : analyses.
- `swapchk.py` : test d'échange pur.
- `ppow.cpp` : recensement de $\ell^e$. Sorties `pp2*.txt`, `pp3.txt`, `pp4.txt`.
- `crit.py` : critères arithmétiques.

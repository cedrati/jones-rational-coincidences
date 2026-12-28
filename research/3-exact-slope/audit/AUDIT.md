# Audit contradictoire — note 43 (`derivees/REPORT.md`, `briques/REPORT.md`)

*Arbitre, 28 déc. 2026. Dossier : `/home/claude/note44_pente/arbitre/`. Tous les programmes ont été écrits de zéro : `aud.cpp`, `fams.py`, `ex.py`, `laws.py`. Rien n'a été écrit ailleurs, rien n'a été publié.*

**Méthode.** Mon code calcule $S_{a/s}$ de deux façons indépendantes.
- Récurrence directe chiffre par chiffre sur la fraction continue négative de $1+a/s$, avec $M(c)=([c]_q,-q^{c-1};1,0)$ et $S$ le coin inférieur gauche (fonction `Sdirect`).
- Fraction continue régulière avec la forme close $M(2)^k=([k+1],-q[k];[k],-q[k-1])$ (fonction `Sexact`).

Les deux ont été comparées pour tous les $s<400$, sans aucune différence. J'en ai aussi tiré des jets exacts en $q=1+h$ jusqu'à l'ordre 4 (int128), comparés aux polynômes exacts pour tous les $s<2000$ : 0 écart. Enfin, un hachage en 2 points modulo $2^{61}-1$ (points différents de ceux de `census.cpp`) sert de filtre. Le résultat est rigoureux dans les deux sens. Si deux hachages diffèrent, les polynômes diffèrent. Si deux hachages coïncident, j'ai revérifié l'égalité en polynômes entiers exacts : 48 553 comparaisons, 0 échec, aucune paire triviale.

**Recalcul complet.** Pour $s<12000$, mes classes d'égalité sont **identiques ligne à ligne** à `eq12000.txt` (48 050 classes). Pour $s<2000$, je les ai aussi obtenues en polynômes exacts, sans hachage, et elles sont identiques aussi.

---

## 1. Pente exacte $2S'(1)=Ns+a^*-a$ — **CONFIRMÉ (calcul et preuve)**

**Calcul exact, tous les $s<2000$ (1 215 787 fractions), 0 échec pour chacun des énoncés suivants :**
- $2S'(1)=Ns+a^*-a$, où $N$ est le degré effectif du polynôme exact ;
- $N=\sum_{i\ge2}(c_i-1)$ ;
- $N=$ (somme des quotients partiels de $s/a$) $-1$ ;
- $S(0)=1$, $S$ unitaire, $S(1)=s$, coefficients $\ge0$ ;
- la matrice entière $\prod(c_i,-1;1,0)$ vaut $\begin{pmatrix}a+s&\ast\\ s&a^*-s\end{pmatrix}$, de déterminant 1.

**Relecture de la preuve de `derivees` :**
- **P1** (constante 1, unitaire, $N=\sum_{i\ge2}(c_i-1)$) : **correcte.** L'inégalité de degrés utilise $d_{j+1}>d_{j+2}$, qui est vraie car $c_{j+1}\ge2$. Le cas de bord $R_{l+2}=0$ est trivial.
- **F1** : **correcte, mais elle s'appuie sur le « lemme 2 du README » pour la formule de dérivation.** Je la redonne de façon autonome ci-dessous. L'entrée inférieure droite vaut bien $D=-C'=a^*-s$, ce qui est la valeur annoncée.
- **$N=\sum$ quotients partiels $-1$** : le rapport le donne seulement comme CALCULÉ. Je le **prouve** ci-dessous.

**Preuve complète (de l'arbitre).**

*(a) Formule de dérivation.* En $q=1$, on a $M(c)=(c,-1;1,0)$ et $M'(c)=(\binom c2,-(c-1);0,0)$. Un calcul direct donne
$$2M'(c)=(c-1)M(c)+M(c)Z-ZM(c),\qquad Z=(1,-1;1,0).$$
Par la règle de Leibniz, les termes $\pm ZM$ se télescopent, et pour $M=\prod M(c_i)$ on obtient $2M'=kM+MZ-ZM$, avec $k=\sum_i(c_i-1)=N+1$ (car $c_1=2$). On écrit $M(1)=(A,B;C,D)$. Le coin $(2,1)$ donne $2S'(1)=kC+(C+D)-A$.

*(b) La matrice entière.* On pose $Q_0=0$, $Q_{-1}=-1$ et $Q_j=c_jQ_{j-1}-Q_{j-2}$. La ligne du bas de $M(1)$ est $(Q_l,-Q_{l-1})$. Comme $c_j\ge2$, on a $Q_j-Q_{j-1}\ge Q_{j-1}-Q_{j-2}\ge\dots\ge1$, donc $0<Q_1<\dots<Q_l$. La première colonne est (numérateur, dénominateur) de $[[c_1..c_l]]=1+a/s$. Ces deux nombres sont premiers entre eux, puisque $\det=1$. Donc $A=a+s$ et $C=s$.

Comme $a/s\notin\mathbb Z$, on a $l\ge2$, d'où $1\le Q_{l-1}\le s-1$. De $AD-BC=1$ on tire $aD\equiv1\pmod s$. Avec $-s<D<0$, on obtient $D=a^*-s$. Par conséquent $2S'(1)=(N+1)s+s+a^*-s-(a+s)=Ns+a^*-a$. ∎

*(c) $N=\sum$ quotients partiels de $s/a$ moins 1.* On écrit la fraction continue négative par blocs :
$$x=[[c_1,2^{n_1-1},d_2,2^{n_2-1},\dots,d_r,2^{n_r-1}]],\qquad d_i\ge3,\ n_i\ge1.$$
Soit $u_k=[[2^k,w]]$. Par récurrence, $1/(u_k-1)=k+1/(w-1)$. On en déduit $[[c,2^{n-1},w]]=c-1+1/(n+1/(w-1))$, et en fin de chaîne $d-1/[[2^{n-1}]]=d-1+1/n$. Par conséquent
$$x=[c_1-1;\,n_1,\,d_2-2,\,n_2,\dots,d_r-2,\,n_r]\quad\text{(régulière)}.$$
Comparons les contributions de chaque bloc :
- premier bloc : $(c_1-1)+(n_1-1)$ du côté négatif, contre $(c_1-1)+n_1$ du côté régulier ;
- blocs suivants : $(d_i-1)+(n_i-1)=(d_i-2)+n_i$ des deux côtés.

Donc $\sum_i(c_i-1)=\sum(\text{quotients réguliers de }x)-1$. Pour $x=1+a/s=[1;\,\text{qp de }s/a]$, le chiffre $c_1=2$ contribue 1, d'où $N=\sum\mathrm{qp}(s/a)-1$. ∎ (Cela redonne aussi la règle de conversion utilisée dans `symfam.py` : $2,\,2^{a_1-1},\,a_2+2,\,2^{a_3-1},\dots$, avec un dernier chiffre $a_r+1$ si $r$ est pair.)

## 2. Conséquence $a^*-a=b^*-b$ dans $\mathbb Z$ et comptes — **CONFIRMÉ**

- **Implication.** Elle découle immédiatement de §1 : à $S$ égal, $N$ et $S'(1)$ sont égaux. L'invariant est compatible avec le choix des représentants $\{a,-a^{-1}\}$, car $a'=s-a^*$ et $a'^*=s-a$ donnent $a'^*-a'=a^*-a$ exactement. Enfin, $a^*-a\equiv b^*-b\pmod s$ équivaut à $s\mid(a-b)(ab+1)$ : il suffit de multiplier par $ab$.
- **Exemples de stricte supériorité.** $s=72$, $(47,11)$ : la paire est autorisée, $N=12$ des deux côtés, $\sigma_1=-24$ contre $48$. $1/8$ contre $3/8$ : $N=7$ contre $4$, $\sigma_1=0$ des deux côtés. Le rapport écrit « $N=4$ contre 7 », ordre inversé sans conséquence. $s=77$, $(8,15)$ : $N=13$, $\sigma_1=21$, $\sigma_2=2965$ contre $2485$. Je confirme que c'est **le plus petit** cas (recherche exhaustive).
- **Comptes pour $s<3000$**, mêmes conventions que `census.cpp` (représentants $a\le -a^{-1}\bmod s$, paires dans une même classe de $a^{-1}-a$ mod $s$) :

| | autorisées | même $N$ | même $\sigma_1$ | même $(N,\sigma_1)$ | **exclues par la règle exacte** | même $S$ |
|---|---|---|---|---|---|---|
| $s<3000$ | 932 679 | 46 250 | 577 465 | 41 924 | **890 755 (95,5 %)** | 6 318 |
| 3000–9000 | 9 071 669 | 355 511 | 5 683 377 | 324 921 | 8 746 748 | 26 026 |
| 9000–12000 | 8 528 758 | 302 092 | 5 361 386 | 276 584 | 8 252 174 | 16 790 |

  Ces chiffres sont identiques à ceux du tableau de `derivees`. De même, « même $S'(1)$ » = 56 307 pour $s<3000$, dont 14 383 hors $(N,\sigma_1)$ égal, comme annoncé. Toutes les paires d'égalité de $S$ vérifient $(N,\sigma_1)$ égal : 0 violation pour $s<12000$.

## 3. Formule de la case — **CONFIRMÉE (identité triviale et exacte)**

Définitions, tirées du REPORT et de `slotcheck.py` :
- $T_q=(q,1;0,1)$ et $S_q=(0,-q^{-1};1,0)$, d'où $M(c)=T_q^cS_q$ (je l'ai vérifié) ;
- $X$, $Y$ sont des produits de ces matrices, $S(\cdot)$ est le coin $(2,1)$ ;
- $(S_X,D_X)$ est la ligne du bas de $X$ et $(R_Y,S_Y)$ la première colonne de $Y$.

Dans `slotcheck.py`, on prend $Y=q\,S_qY_r$, ce qui donne $(R_Y,S_Y)=(-Y_{r,21},\,qY_{r,11})$. C'est cohérent avec le facteur $q$ ajouté au membre de gauche.

*Preuve.* On a $T_q^k=(q^k,[k];0,1)$. Donc $(XT^kY)_{21}=S_X(q^kR_Y+[k]S_Y)+D_XS_Y$. On multiplie par $q-1$ et on utilise $(q-1)[k]=q^k-1$ :
$$q^kS_X\big(S_Y+(q-1)R_Y\big)-S_Y\big(S_X+(1-q)D_X\big).\ ∎$$
L'identité vaut pour **toutes** matrices $2\times2$ $X$, $Y$ : je l'ai vérifiée symboliquement avec des entrées génériques et $K=q^k$. Je l'ai aussi testée sur 300 mots aléatoires en $T_q$, $S_q$ : 300/300.

**Ce qui ne relève que du calcul.** L'identification de $J^c$, $J^r$ à des polynômes de Jones est seulement CALCULÉE ($s\le150$), et je ne l'ai pas re-testée.

## 4. Familles — **Théorèmes A et B CONFIRMÉS ; lois de congruence 3q, 4p, 5q CONFIRMÉES sur les données ; loi 7q FAUSSE telle qu'énoncée (2 exceptions)**

- **Solidité des preuves symboliques.**
  - `sym3.py` et `symfam.py` ne reposent **pas** sur l'argument « deux valeurs consécutives suffisent ». Ce sont des identités de fractions rationnelles en variables indépendantes ($q$, $K=q^k$, $P=q^p$, $M=q^m$), obtenues avec $M(2)^j=P\,\mathrm{diag}(1,q^j)P^{-1}$ et $M(c)=((C-1)/(q-1),-C/q;1,0)$. Les dénominateurs ne dépendent que de $q$, donc la spécialisation est légitime pour tous les entiers où les chiffres sont $\ge1$ : $k\ge1$, ou $p\ge3$ et $m\ge1$.
  - La conversion régulière → négative de `S_cf` est correcte pour les **deux** parités, contrairement à ce que dit son commentaire (« odd length assumed »). Je l'ai prouvée en §1(c).
  - J'ai refait les identités moi-même (`fams.py`, `sp.cancel`, code indépendant) : différence 0 pour A, pour la forme close $(q^2-q+1)[k+1][k+2][k+3]$, et pour les deux familles B.
  - Vérification numérique exacte : A pour $k=1..40$, B pour $p=3..15$ et $m=1..25$ (650 cas). Dans tous les cas : $S$ égaux, $s=pQ$, paire non triviale, et les factorisations de $b-a$ et $ab+1$ sont exactes. Pour $p=3$, $m=1$ : $(11,20)$ en 51 et $(13,16)$ en 57.
  - L'argument de non-trivialité ($F\equiv\mp2\pmod p$, $p\ge3$) est correct.
- **« Deux valeurs consécutives suffisent »** (`fam1.py`, `famM.py`) : **correct.** Chaque case mobile est un facteur $M(c+t)$ ou $M(2)^{k+t}$, dont les entrées sont affines en $Q=q^t$ à coefficients dans $\mathbb Q(q)$. $S$ est donc un polynôme en $Q$ de degré $\le$ (somme des directions). `famM`/`famK` testent $t=0..\deg$, soit $\deg+1$ valeurs distinctes de $Q$ : c'est suffisant.
  - **Réserve.** Avec une direction de coefficient 2, le degré est la *somme* des directions, pas le nombre de cases. L'exemple 228 annoncé « prouvé » n'a aucun script dans `briques/`. Je l'ai **prouvé** moi-même par une identité symbolique en $X=q^t$ (différence 0), et vérifié pour $t=0..11$.
- **Lois de congruence**, sur `eq12000.txt` et sur mon recalcul indépendant (identique) pour $s<12000$, et aussi en restreignant à $s<6000$ :
  - $3q$ ⟺ $q\equiv\pm1 \pmod 9$ : 550 premiers, 182 coïncidences, **0 exception**.
  - $5q$ ⟺ $q\equiv\pm1\pmod{25}$ : 357 premiers, 34 coïncidences, **0 exception**.
  - $4p$ ⟺ $p\equiv\pm1\pmod{16}$, $p\ne17$ : 430 premiers, 104 coïncidences, **0 exception**.
  - $7q$ ⟺ $q\equiv\pm1,\pm2\pmod7$ : **2 exceptions**, $q=2$ ($s=14$) et $q=5$ ($s=35$). Les deux sont dans la plage annoncée, et aucune n'a de coïncidence ; $s=14=2\cdot7$ est d'ailleurs exclu par le cas $2p$ prouvé. L'énoncé « 0 exception » est donc **faux**. Il devient vrai, sur les données, pour $q\ge7$ (173 coïncidences sur 267 premiers).
- **Sens « ⇐ » via le Théorème B :** correct pour $p=3,4,5$. Tous les premiers $\equiv\pm1$ modulo $p^2$ dépassent le seuil $2p^2\mp1$, sauf $17$ pour $p=4$. Mais « l'exception 17 s'explique » est **surinterprété** : le théorème ne couvre pas 68, et l'absence de coïncidence en 68 n'est que calculée. Le sens « ⇒ » reste NON PROUVÉ.

## 5. Affirmations de `derivees` sur les exemples — **CONFIRMÉES**

- **Plus petit $s$ avec $S'(1)$, $S''(1)$ égaux** (convention census, paires autorisées) **mais $S$ différent :** $s=303$, $(224,22)$, avec $N=21/20$ et $\sigma_1=-201/102$. Confirmé. Il y a 150 tels couples pour $s<3000$.
- **Plus petit $s$ avec $(N,\sigma_1,\sigma_2)$ égaux mais $S$ différent :** $s=656$. Mon programme sort d'abord le miroir $(361,279)=(169^*,87^*)$, avec $\sigma_1=-192$ et $\sigma_3=-21888/-16128$, ce qui équivaut à $(169,87)$ avec $\sigma_1=192$. Confirmé.
- **Les 9 couples avec $(N,\sigma_1,\sigma_2,\sigma_3)$ égaux mais $S$ différent, $s<12000$ :** mon balayage exhaustif retrouve **exactement** les 9 couples, plus leurs 9 miroirs, et aucun autre. À chaque fois, seul $\sigma_4$ diffère. Les valeurs de $N$ et les colonnes de pgcd du tableau sont exactes.
  - Petite imprécision : pour 3196, 3960, 8052 et 9538, on a $\gcd(a-b,s)\cdot\gcd(ab+1,s)=2s$, car le facteur 2 est partagé. « Mixte au sens chinois » est donc vrai seulement au sens où chaque puissance de premier impair divise un des facteurs.
- **Tableau des $\sigma$ :** les comptes « $+\sigma_2$ », « $+\sigma_3$ », « $+\sigma_4$ », « même $S$ » sont tous reproduits (6 400 / 6 318 / 6 318 / 6 318 ; 26 534 / 26 036 / 26 026 / 26 026 ; 17 040 / 16 798 / 16 790 / 16 790).

## Bilan

| point | verdict |
|---|---|
| 1. $2S'(1)=Ns+a^*-a$ | confirmé : calcul exact pour $s<2000$ et preuve correcte. La preuve du rapport s'appuie sur le lemme du README, que j'ai redonné de façon autonome. $D=a^*-s$ est confirmé. |
| 1'. $N=\sum\mathrm{qp}(s/a)-1$ | calculé dans le rapport, **prouvé ici** (§1(c)) |
| 2. $a^*-a$ invariant dans $\mathbb Z$, strictement plus fort | confirmé ; 890 755 paires autorisées exclues pour $s<3000$ |
| 3. Formule de la case | confirmée (identité $2\times2$ générale) |
| 4. Théorèmes A, B | confirmés (identités symboliques en variables indépendantes, refaites) |
| 4. Lois 3q, 4p, 5q | confirmées numériquement, $s<12000$ ; sens ⇒ non prouvé |
| 4. Loi 7q | **fausse telle qu'énoncée** (q = 2, 5) ; vraie sur les données pour $q\ge7$ ; non prouvée |
| 4. Famille 228 à coefficient 2 | annoncée prouvée sans script ; **prouvée ici** |
| 5. 303, 656, les 9 couples | confirmés (recalcul exhaustif indépendant) |

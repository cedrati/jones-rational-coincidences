# Audit adversarial des rapports de la nuit (arbitre2, 28 déc. 2026)

*Dossier : `research/4-laws-and-gestures/arbitre2/`. Tous les programmes sont écrits ici, de zéro. Le code des agents a seulement été lu pour comprendre leurs définitions. Une seule exception : `famif.py` a été lancé (en lecture seule, avec `-B`) pour obtenir la liste des familles 11q ; chaque famille est ensuite revérifiée par mon propre code. Rien n'a été écrit ailleurs, et rien n'a été publié.*

Verdicts : **CONFIRMÉ**, **FAUX**, **NON PROUVÉ**. Statuts : PROUVÉ / CALCULÉ / CONJECTURÉ.

## Outils indépendants

- **`mylib.py`.** Calcul exact (python-flint) de quatre objets :
  - $S$ par la définition : fraction continue négative de $a/s+1$, sans conversion ;
  - $S$ rapide, par ma propre conversion régulière → négative. Elle est identique à la définition sur les 4 353 fractions avec $s<120$, et le Théorème 5 est vérifié pour $s<300$ ;
  - $J$ de la note A, par $\rho(S),\rho(T)$ et une décomposition d'Euclide ;
  - un second calcul de Jones, entièrement indépendant : le crochet de Kauffman des enchevêtrements rationnels.
- **Accord des deux calculs de Jones.** Le $J$ de la note A et le crochet de Kauffman coïncident exactement, dans la même orientation, sur les **32 364 nœuds $p<400$**.
- **`sym.py`.** Mon propre moteur symbolique : les exposants sont des symboles indépendants, avec la forme close de $M(2)^k$, valable aussi pour $k=0$. Il est validé sur 30 fractions continues aléatoires.
- **`arb_cert.cpp`.** Recensement par hachage de $S$ (deux points mod $2^{61}-1$). Il regroupe **tous** les représentants par valeur de hachage, sans utiliser d'invariant pour former les groupes. Il vérifie ensuite que les paires de même hachage ont le même $(N,a^*-a)$.
- **`census3000.cpp`.** Deux recensements pour $s<3000$ : SS par hachage, à renversement près, et JJ par le crochet exact.

---

## A. loi3q (REPORT.md, REPORT2.md)

**A1. Théorème B, famille C, famille 7 du coordinateur : CONFIRMÉ (PROUVÉ).**
- Les quatre différences $S_L-S_R$ sont nulles comme fractions rationnelles en $q$ et en les symboles indépendants $P=q^p$, $M=q^m$, $Y=q^y$, $T=q^t$.
- Elles sont donc nulles pour toute valeur des paramètres où la fraction continue est valide ($p\ge3$, $m\ge1$, $y\ge2$, $t\ge1$). Les seuls dénominateurs sont des puissances de $q$ et de $(q-1)$.
- L'argument symbolique des agents est donc correct.
- **Non-trivialité.** Je l'ai revérifiée pour toutes les valeurs du paramètre :
  - $a\neq b$ toujours ;
  - $(ab+1) \bmod L$ est constant non nul sur une période complète de $t$ : pour B avec $p=3,4,5$, et pour C avec $y=2,\dots,5$.

**A2. Sens « si » de 3q, 4q et 5q : CONFIRMÉ (PROUVÉ).** L'arithmétique des seuils est correcte : il n'y a aucun premier $\equiv\pm1 \pmod{L^2}$ sous $2L^2\mp1$, sauf 17 pour $L=4$.

**A3. Sens « si » de 7q et 11q : CONFIRMÉ (PROUVÉ).**
- **Familles.** Les 4 familles pour 7 et les 6 familles pour 11 sont des identités symboliques en $T$. Leurs dénominateurs sont $s=7(14t+q_0)$, $11(11t+q_0)$ et $11(22t+q_0)$, avec les $q_0$ annoncés. Toutes sont non triviales pour tout $t\ge0$.
- **Deux familles pour 7 demandent un argument de plus.** Ce sont $q_0=29$ et $q_0=27$. On y a $7\mid ab+1$ et $q\mid a-b$. Comme $a\equiv b\equiv\pm2 \pmod q$, on obtient $ab+1\equiv5 \pmod q$, et $q\ge27$ ne peut pas diviser 5.
- **Couverture.** Les premiers non couverts sont exactement 13 et 19 pour 7, et 13 et 17 pour 11.
- **Paires explicites.** 91:(19,32), 133:(29,36), 143:(53,64) et 187:(32,43) sont vérifiées en exact.
- **Cas exclus.** Une recherche exhaustive exacte ne trouve **aucune** coïncidence pour $s=8, 14, 22, 35, 55, 68$.
- L'énoncé corrigé, avec $q\notin\{2,5\}$, est donc juste.

**A4. Le « seulement si » certifié (cert3q.cpp).**
- **Logique : CONFIRMÉE.**
  - Les représentants $a\le -a^{-1}$ sont légitimes (KMRWY 3.5). Deux représentants distincts donnent une paire non triviale.
  - $(N,a^*-a)$ est un invariant prouvé (Th. 5 et Cor. 6, pour $0<a,b<s$).
  - Des hachages distincts donnent des polynômes distincts, par le morphisme $\mathbb Z[x]\to\mathbb F_P$.
  - Seule la direction sûre est utilisée.
  - Le seul point de confiance est la correction de `Sval`.
- **Recalcul indépendant** (`arb_cert`, regroupement par hachage seul, autres points d'évaluation) :

| cas | premiers | paires de même hachage, mauvaises classes | bonnes classes | paires violant $(N,a^*-a)$ |
|---|---|---|---|---|
| 3q, q<20 000 | 2 261 | **0** | 44 114 | 0 |
| 3q, q<100 000 | 9 591 | **0** | **429 138** (identique à l'agent) | 0 |
| 5q, q<10 000 | 1 228 | **0** | 1 444 | 0 |
| 5q, q<40 000 | 4 202 | **0** | **7 422** (identique) | 0 |
| 4q, q<50 000 | 5 132 | **0** | **32 696** (identique) | 0 |

- **Autres contrôles.**
  - Pour 3q avec $q<4000$, je trouve 4 772 paires, comme annoncé.
  - Pour $s<600$, mes paires sont identiques à celles de `eq12000.txt` : 82/82 pour 3q, 2/2 pour 5q, 16/16 pour 4q.
  - Dans les bonnes classes, **toutes** les valeurs de $s$ ont une coïncidence, sauf une seule : $s=68$.
- **L'affirmation sur 68 : CONFIRMÉE.** Les 16 représentants ont des $(N,a^*-a)$ deux à deux distincts, donc il n'y a aucune paire candidate. Une recherche exhaustive exacte donne 0 coïncidence.
- **Conclusion.** Les lois 3q ($q<10^5$), 4q ($q<5\cdot10^4$) et 5q ($q<4\cdot10^4$) sont des théorèmes sur ces intervalles. Pour tout $q$, elles restent **NON PROUVÉES**, comme les agents le disent.

**A5. Remarques secondaires.**
- Le §4.3 de REPORT.md (« aucun invariant de congruence ne suffit ») est étiqueté PROUVÉ. C'est en fait un argument d'existence esquissé (« pour $q$ assez grand, il existe… »), sans preuve écrite complète : **NON PROUVÉ** en l'état.
- Le §4.4 est correct : le groupe $(2,3,d)$ est fini exactement pour $d\le5$.

---

## B. seuil (REPORT.md, Jones)

**B1. 3r n'a jamais de jumeaux : CONFIRMÉ (PROUVÉ).**
- L'argument est le suivant. Modulo 3, on a $q^{-1}\equiv q$. La note A donne alors $q'\equiv q$ ou $q^{-1} \pmod{3r}$, ce qui signifie le même nœud. Pour le miroir, on remplace $q'$ par $-q'$.
- Il faut supposer $r\ne2,3$.
- Le recensement ne contient aucun $3r$ sur les 858 premiers $r$.

**B2. 5r a des jumeaux ⟺ $r\equiv\pm1 \pmod{25}$.**
- **« ⇐ » : CONFIRMÉ (PROUVÉ).**
  - Mes deux calculs de Jones donnent $J_{F_1}=J_{G_1}$ et $J_{F_2}=J_{G_2}$ exactement, pour $m=1..20$, avec la **même** unité $(+1,u^0)$. Les déterminants sont $5(25m+26)$ et $5(25m+24)$.
  - Pour passer à tout $m$ : on écrit le chiffre $m$ comme $T^m$ (ou une conjuguée de $L^m$) entre deux matrices de $SL_2$ fixes. Alors $J(m)=c_1u^m+c_2u^{-m}$. Deux valeurs consécutives avec la même unité suffisent, car le déterminant vaut $u^{-1}-u$.
  - **Non-trivialité pour tout $m$ (PROUVÉ ici).** Pour $F_1$, $r\mid qq'-1$ et $q\equiv q'\equiv2 \pmod 5$, donc $qq'\equiv4\not\equiv1$. Pour $F_2$, $q\equiv q'\equiv3$. Et $q\neq q'$. Le rapport ne l'avait que CALCULÉ.
- **« ⇒ » : CALCULÉ seulement.** Le recensement donne 50 premiers dans la classe sur 50, et 0 en dehors, sur 499.

**B3. 7r : CONFIRMÉ (CALCULÉ, $p<20000$), à une précision près.**
- Dans les classes $\pm1,\pm2 \pmod 7$, les premiers sans jumeau sont 13, 19, 29, 71 et 659, plus 2 et 5.
- $r=5$ donne $35=5\cdot7$ : c'est un cas de la loi 5r. Et $r=2$ donne un $p$ pair. La liste est donc juste avec la convention $r>\ell$.
- Il n'y a aucun jumeau pour $r\equiv\pm3$.

**B4. Les décomptes « bloqués » : le rapport seuil est FAUX pour ≥23, et ETAT.md n'est pas reproductible.**
- Recomptage direct sur `obstruction/results.txt` et `finer/finer_results.txt` (`blocked.py`) :

| définition | total | facteur 17 (322 paires) | ≥23 (1 067 paires) |
|---|---|---|---|
| **bloquée = les deux orientations DIFF** (note C) | 1 015 | **12** | **367** |
| idem avec le test fin (note E) | **1 052** | **12** | **367** |
| au moins une orientation DIFF (lignes à 2 jetons dans finer) | 1 299 | 12 | 440 |

- **Ce que compte l'agent.** Ses « 1 299 bloquées » et ses « 440 » comptent les paires dont la **première orientation testée** est DIFF, et non les paires bloquées. Le vrai nombre est **367** pour ≥23 ; pour 17, 12 est juste. Ses statistiques b.2 sur les paires « bloquées » sont donc calculées sur un ensemble faux : « 1 299 → 110 », « ≥23 : 21 sur 440 ». Il faut les refaire avec les 1 052 paires.
- **ETAT.md (23 et 557).** Je n'ai pu reproduire ces nombres avec **aucun** fichier présent. J'ai essayé `an.py` (y compris son regroupement $p=mn$ non premier, qui donne 14/525 et 625/1771), `sm.txt` et `sm200.txt` (orientations, paires, $b\le70$), et une vingtaine d'autres fichiers de note40. Ils viennent probablement d'un fichier ou d'un script disparu (`/tmp/an.py`). **Les bons nombres de paires bloquées sont 12 et 367.**
- **Erreur mineure.** La ligne « $\ell=29$ : DIFF 392, same 501 » porte en réalité sur $\ell\ge29$ ; pour $\ell=29$ seul, c'est 37 et 129. Les autres chiffres de l'orientation $b=\ell$ sont confirmés : 228, 1 693, 1 274, 361, 379 « same » ; 310/12 pour 17 ; 126/48 pour 23.
- **Les nombres publiés 928 (note C) et 965 (note E) : CONFIRMÉS.** J'ai fait l'union-find des paires non bloquées dans chacun des 31 972 groupes du recensement :
  - test C : 0, 77 et 851 groupes non connexes (moins de 900, 900–4 999, 5 000–19 999), soit **928** ;
  - test E : 0, 80 et 885, soit **965**.

  Les nombres publiés sont cohérents avec les fichiers de résultats.

**B5. $\Gamma_{n/b}$ conjugué à $\Gamma_0(b^2)$, et les genres : CONFIRMÉ.**
- **Conjugaison.** La matrice $\begin{pmatrix}b&n\\0&b\end{pmatrix}$ a une forme de Smith $(1,b^2)$. Le réseau correspondant est cyclique d'indice $b^2$, donc son stabilisateur est conjugué, dans $SL_2(\mathbb Z)$ même, à $\Gamma_0(b^2)$. Son indice est $b(b+1)$, ce qui redonne 552, 870, 992 et 1 722.
- **Genres.** La formule standard ($\mu/12$, $\nu_2$, $\nu_3$, pointes) donne **0, 1, 6, 8, 17, 22, 35** pour $b=5,7,11,13,17,19,23$. Contrôles : $X_0(11)=1$, $X_0(37)=2$, $X_0(49)=1$.
- **Contrôle supplémentaire (`weights.py`).** J'ai calculé le rang des poids de la note C sur les lacets fermés de $\Gamma_t$. Il vaut 0, 0, 2, 12, 16 pour $b=3,5,7,11,13$, soit $2g$. Pour $b=5$, l'obstruction est donc identiquement nulle. Cela confirme « aucun 5r bloqué dans l'orientation $b=5$ ».

**B6. Pente exacte de Jones : CONFIRMÉE numériquement, NON PROUVÉE.**
- Deux identités sont testées : $\sum_k(k-\frac{m+M}2)c_k=q+\bar q-p$ et $M-m=2c(p/q)$.
- Elles valent sans exception sur **20 668 nœuds** : tous les $p<300$, et environ 3 000 nœuds aléatoires avec $p<40\,000$. Elles valent aussi sur 1 442 entrelacs ($p$ pair $<120$).
- Le lemme de centrage reste non prouvé, comme le dit l'agent.

---

## C. cases (REPORT.md)

**C1. Famille dorée : CONFIRMÉE numériquement, reste CONJECTURÉE.**
- L'énoncé : si $a^2+a\equiv1 \pmod s$, alors $J_a=\Sigma_{a-1}$ à unité près, dans la même orientation. Ici $J_a$ est le Jones de la note A du nœud $s/(-a)$.
- Tests :
  - exhaustif pour $s<1500$ : 389/389 ;
  - **150/150** valeurs aléatoires de $s$ dans $[3000,\ 3\cdot10^6]$, produits de 1 à 3 premiers $\equiv\pm1 \pmod 5$, parfois multipliés par 5. Le plus grand est $s=2\,967\,845$.
- **Remarque.** L'hypothèse $\gcd(a-1,s)=1$ est automatique : si $p\mid a-1$, alors $a^2+a-1\equiv1 \pmod p$. Elle peut être retirée. De même, $5^2\nmid s$ et $s$ est impair.

**C2. Les décomptes du recensement : CONFIRMÉS** (`census3000.cpp`, 54 s, 688 283 orbites sous $V$).
- SS : **3 187** paires d'orbites.
- JJ, $s$ impair : **1 807**. Les 1 767 groupes sont identiques un à un à ceux de `coincidences.txt.gz` (les deux différences d'ensembles sont vides).
- JJ, $s$ pair : 1 007, comme annoncé.

## Fichiers

`mylib.py`, `test_lib.py`, `sym.py`, `nontriv.py`, `small_s.py`, `arb_cert.cpp` (sorties `run3.txt`, `run3b.txt`, `run4.txt`, `run5.txt`, `run5b.txt`, `v3.txt`, `v4.txt`, `v5.txt`), `cmp_eq.py`, `jones_fam.py`, `census_laws.py`, `blocked.py`, `etat_check.py`, `etat2.py`, `scanfiles.py`, `groups.py`, `orient.py`, `genus.py`, `weights.py`, `slope.py`, `golden.py`, `census3000.cpp` (sortie `jj3000.txt`).

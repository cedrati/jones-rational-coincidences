# Profondeur des empreintes : combien d'informations faut-il ?

*28 décembre 2026. Travail d'IA (Claude), relu par aucun humain. Calculs dans ce dossier ; les chemins écrits dans les scripts renvoient à l'environnement de travail.*

**La question.** Pour deux fractions $a/s$ et $b/s$ qui ont déjà le même degré $N$ et le même entier $a^\ast-a$ (corollaire 6 de la note sur les dénominateurs, vérifié par Lean), combien de dérivées de $S$ en $q=1$ faut-il pour les distinguer, quand leurs polynômes diffèrent ? Et que disent les valeurs de $S$ aux racines de l'unité ?

## 1. Quatre dérivées suffisent jusqu'à 30 000 (CALCULÉ)

Programme `depth.cpp` : un représentant par classe $\lbrace a,-1/a\rbrace$, regroupement par $(N, a^\ast-a)$, égalité de $S$ testée par hachage en deux points modulo $2^{61}-1$, puis premier ordre $k$ où les dérivées diffèrent (jets exacts modulo deux grands premiers). Sorties `w*.txt` (témoins) et `h*.txt` (histogrammes).

| Dénominateurs | Paires à départager | Séparées à l'ordre 2 | à l'ordre 3 | à l'ordre 4 | à l'ordre ≥ 5 |
| --- | --- | --- | --- | --- | --- |
| $s<3000$ | 35 606 | 35 524 | 82 | 0 | 0 |
| $3000\le s<12000$ | 558 689 | 557 931 | 740 | 18 | 0 |
| $12000\le s<22000$ | 1 381 355 | 1 380 333 | 976 | 46 | 0 |
| $22000\le s<30000$ | 1 663 198 | 1 662 334 | 832 | 32 | 0 |

- Jusqu'à 12 000, ces nombres coïncident avec ceux de l'agent « dérivées » et de l'arbitre (`../2-composite-denominators/derivees/`, `../3-exact-slope/audit/`).
- **Les 96 paires de l'ordre 4** vont par deux (miroir $a\mapsto a^\ast$) : 48 dénominateurs. Toutes sont « mixtes » : une partie de $s$ divise $a-b$, une autre $ab+1$. Leurs dénominateurs ont souvent 3 ou 4 facteurs premiers distincts (premier : $3196=2^2\cdot17\cdot47$).
- Rien ne dit que quatre dérivées suffisent au-delà de 30 000.

## 2. Valeurs aux racines de l'unité (`roots.py`, `mob.py`)

Pour des paires de même $(N, a^\ast-a)$ et de polynômes différents, on compare $S$ modulo $\Phi_d$, exactement.

| Racine | Résultat | Statut |
| --- | --- | --- |
| $q=-1$, $\zeta_3$, $i$ | toujours égales (près de 10 000 paires, $50\le s<3000$) | CALCULÉ |
| $\zeta_5$ | égales **sauf si $5\mid s$** : 0 exception sur 15 156 paires avec $5\nmid s$ | CALCULÉ |
| $\zeta_6$ et au-delà | égales dans environ 20 % des cas seulement | CALCULÉ |

**Une explication (raisonnement, non rédigé).** Pour $n\le5$, la clôture normale de $T^n$ dans $\mathrm{SL}_2(\mathbb Z)$ est le sous-groupe de congruence $\Gamma(n)$, au signe près ; c'est faux pour $n\ge6$ (fait classique). L'évaluation en $\zeta_n$ ne dépend donc, pour $n\le5$, que de la matrice modulo $n$ et du degré. Test : quand $d\nmid s$, avoir le même $N$ modulo $2d$ et le même $a^\ast-a$ modulo $d$ suffit-il ? **Oui pour $d=3$ (0 exception sur 3 187 155 paires) et $d=5$ (0 sur 1 263 538), $s<1500$.** Non pour $d=6$, comme prévu. Pour $d=4$ le test échoue (51 %) : il demande sans doute une donnée plus fine (modulo 8), non testée.

**Ce qui était connu.** Kogiso et al. (arXiv:2403.08446, § 7) montrent que $S(-1)$, $S(\zeta_3)$, $S(i)$ ne prennent qu'un petit nombre de valeurs, que leurs résultats ne s'étendent pas aux ordres $\ge5$, et que les valeurs en $\zeta_6$ forment un ensemble infini.

### 2 bis. Pourquoi la coupure est entre 5 et 6 : la représentation devient finie (ajout du 28 décembre 2026)

**Le calcul (CALCULÉ, `finite.py`, `finite.log`).** On compte les éléments du groupe engendré par $\rho(S)$ et $\rho(T)$ quand $u=e^{i\pi/n}$, c'est-à-dire $q=u^2=\zeta_n$.

| $n$ | 2 | 3 | 4 | 5 | 6 à 12 |
| --- | --- | --- | --- | --- | --- |
| Taille du groupe | 12 | 24 | 48 | 120 | plus de 3 000 (infini) |

À un signe près, ce sont les groupes $S_3$, $A_4$, $S_4$, $A_5$ : les groupes de symétrie du triangle, du tétraèdre, de l'octaèdre et de l'icosaèdre.

**Pourquoi (fait classique, PROUVÉ dans la littérature).** En $u=e^{i\pi/n}$, la matrice $\rho(T)$ a pour valeurs propres $u$ et $u^{-1}$, donc $\rho(T)^n=-I$. L'image de $\rho$ est ainsi, au signe près, un quotient du groupe triangulaire $\mathrm{PSL}_2(\mathbb Z)/\langle\langle T^n\rangle\rangle$, de type $(2,3,n)$. Ce groupe est fini exactement pour $n\le5$ : c'est le théorème de Coxeter (1957) sur les quotients du groupe de tresses à trois brins, qui sont finis seulement pour les solides de Platon. Pour $n\ge6$, il est infini ; pour $6\le n\le12$, le calcul trouve plus de 3 000 éléments dans l'image, ce qui est cohérent avec une image infinie mais ne la prouve pas.

**Lien avec le tableau ci-dessus (ESQUISSE, non rédigée).** Quand l'image est finie, $\rho(\gamma)$ en $\zeta_n$ ne prend qu'un nombre fini de valeurs, déterminées par l'image de $\gamma$ dans un groupe fini. Les polynômes évalués en $\zeta_n$, à une puissance de $u$ près, ne peuvent donc prendre qu'un petit nombre de formes, et beaucoup d'égalités deviennent forcées. C'est la même coupure que celle du paragraphe précédent ($\Gamma(n)$ pour $n\le5$) et que celle des surfaces repliées (tétraèdre, octaèdre, icosaèdre). Il reste à écrire l'argument, en particulier le rôle du degré $N$ et de la puissance de $u$.

**Remarque sur le nombre d'or.** En $n=5$, $u^2+u^{-2}=1/\varphi$ et les « entiers quantiques » vérifient $[2]=[3]=\varphi$ : c'est le point dit « de Fibonacci », classique en théorie quantique des nœuds. Le cas icosaédrique est donc le cas doré. Cela ne dit rien du théorème doré lui-même, qui est vrai pour tout $u$.

## 3. Idées testées et réfutées

- **Un « effet Möbius » propre aux 96 paires de l'ordre 4** (égalité à un signe ou une rotation près aux racines de l'unité) : leurs profils sont ceux des paires ordinaires de même $(N, a^\ast-a)$. **Réfuté.**
- **Une coupure entre le carré ($i$) et le pentagone ($\zeta_5$)** : fausse ; $\zeta_5$ se comporte comme les petites racines dès que $5\nmid s$. La coupure est entre 5 et 6.
- **« $\zeta_5$ diffère seulement si $a\equiv b \pmod 5$ »** : observation exacte, mais conséquence de la vraie règle ($5\mid s$).

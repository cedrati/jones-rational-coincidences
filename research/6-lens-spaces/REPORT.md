# Note 48 — Jumeaux de Jones rationnels et espaces lenticulaires

> **Mise à jour du 28 décembre 2026 (après ce rapport).** Le théorème 1 de la note A est maintenant vérifié par Lean ([`lean/NoteA.lean`](../../lean/NoteA.lean), `theorem_1`). Les mentions « pas vérifiée par Lean » ci-dessous datent d'avant. Whitehead et Reidemeister–Brody restent hors de Lean.

*28 décembre 2026. Travail d'IA (Claude), relu par aucun humain. Nous ne prétendons pas que c'est nouveau.*

Dossier : `/home/claude/note48_lenticulaires/`. Rien n'a été écrit dans `/home/claude/jones`, rien n'a été poussé ni publié.

## 0. L'énoncé

> **Théorème.** Soit $p\ge3$ **impair**, et soient $K(p/q)$ et $K(p/r)$ deux nœuds rationnels distincts (un nœud et son miroir comptent comme distincts) qui ont le même polynôme de Jones, à une unité $\pm u^k$ près. Alors :
> 1. $qr$ est un carré modulo $p$. Donc les revêtements doubles ramifiés $L(p,q)$ et $L(p,r)$ sont **homotopiquement équivalents, et même par une équivalence qui préserve l'orientation** : leurs formes d'enlacement $x,y\mapsto qxy/p$ et $x,y\mapsto rxy/p$ sont isomorphes ;
> 2. $L(p,q)$ et $L(p,r)$ ne sont **pas homéomorphes**, même si l'on autorise un renversement d'orientation.

L'hypothèse « ni égaux ni miroirs » de l'énoncé de départ peut être affaiblie en « distincts » : le cas miroir est exclu tout seul (voir l'étape 4).

**Statut : PROUVÉ sur papier**, à partir de trois éléments : le théorème 1 de la note A (preuve écrite, relue seulement par des IA, pas vérifiée par Lean) ; son corollaire 4 (déjà publié par Ren et Yanagawa) ; et deux classifications classiques (Whitehead ; Reidemeister–Brody). **Le cœur arithmétique est vérifié par Lean** (§2). Le calcul **confirme** le théorème sur les 32 793 paires de jumeaux de `coincidences.txt.gz` (§3).

## 1. Vérification des étapes, avec les conventions

**Conventions.** Par Hodgson–Rubinstein, le revêtement double ramifié de $K(p/q)$ est $L(p,q)$. Le miroir correspond à $q\mapsto -q$, et $L(p,-q)=-L(p,q)$. Le recensement code le miroir par un signe $-$. Les énoncés « $q$ et $r$ » s'entendent avec ces signes.

**Étape 1 (note A, théorème 1).** Si $J(p/q)\sim J(p/r)$, alors $p\mid(r-q)(qr-1)$. La preuve compare les traces modulo $p$ : $q+q^{-1}\equiv r+r^{-1}$. La condition ne dépend pas des représentants choisis. Remplacer $r$ par $r^{-1}$ donne $r^{-2}(1-qr)(q-r)$, donc la même divisibilité. Changer le signe de $r$, en revanche, la change : la condition porte sur les fractions **avec leurs signes**. **CALCULÉ** : la condition, avec les signes du fichier, est vraie pour les 32 793 paires.

**Étape 2 (arithmétique).** Pour tout premier $\ell\mid p$, $\ell$ divise $r-q$ ou $qr-1$. Dans le premier cas $qr\equiv q^2$ avec $\ell\nmid q$, dans le second $qr\equiv1$. Donc $qr$ est un carré non nul modulo $\ell$. Puisque $\ell$ est impair, on remonte à $\ell^e$ (Hensel : $2n$ est inversible), puis on recolle par les restes chinois. **PROUVÉ et vérifié par Lean.** L'hypothèse utile est seulement $\gcd(q,p)=1$ : celle sur $r$ en découle.

**Étape 3 (Whitehead).** $L(p,q)\simeq L(p,r)$ si et seulement si $qr\equiv\pm n^2 \pmod p$, et par une équivalence qui préserve l'orientation si et seulement si $qr\equiv n^2$. Ce résultat classique vaut pour tout $p$. Ici on obtient le signe $+$ : c'est la **version orientée**. Elle est strictement plus forte quand $-1$ n'est pas un carré modulo $p$, c'est-à-dire quand $p$ a un facteur premier $\equiv 3 \pmod 4$. C'est le cas de **31 090 paires sur 32 793** (CALCULÉ). En termes de formes : $r=qm^2$ avec $m=n/q$, et $x\mapsto mx$ envoie l'une sur l'autre.

**Étape 4 (non-homéomorphie). Correction de l'esquisse.** On n'a pas besoin de la direction difficile du théorème de Schubert. Il suffit de deux choses :
- **Reidemeister–Brody** (direction difficile pour les espaces lenticulaires) : $L(p,q)\cong L(p,r)$ entraîne $r\equiv\pm q^{\pm1}$ ;
- **Schubert, direction facile** : si $r\equiv q^{\pm1}$, c'est le même nœud ; si $r\equiv -q^{\pm1}$, c'est son miroir.

Les deux nœuds étant distincts, il reste le cas miroir. Mais alors le polynôme de Jones est symétrique. Par le corollaire 4 de la note A (Ren–Yanagawa, arXiv:2502.02974, th. 4.12), le nœud est amphichiral, donc égal à son miroir : contradiction. **PROUVÉ.** **CALCULÉ** : aucune des 32 793 paires n'a $r\equiv\pm q^{\pm1}$, ni aucune relation de miroir.

**Données (CALCULÉ, `check_census.py`)** : sur les 32 793 paires, la condition de la note A (avec signes) est vraie 32 793 fois, $qr$ est un carré 32 793 fois, et il y a 0 homéomorphisme.

### Le cas des entrelacs ($p$ pair)

- **Le cœur arithmétique est FAUX pour $p$ pair** (PROUVÉ, par contre-exemple). Pour $p=8$, $q=1$, $r=5$ : $(5-1)(5-1)=16\equiv0 \pmod 8$, mais ni $5$ ni $-5$ n'est un carré modulo 8. Donc $L(8,1)\not\simeq L(8,5)$. Même chose pour $p=16$, $q=1$, $r=5$. La raison : Hensel échoue en 2, car les carrés impairs modulo $2^e$ ($e\ge3$) sont exactement les entiers $\equiv1 \pmod 8$. Pour $p$ pair $<3000$, **78 302 paires de classes** vérifient la condition de la note A sans être homotopiquement équivalentes.
- **Les jumeaux pairs, eux, sont tous homotopiquement équivalents** (CALCULÉ). Les 1007 paires JJ paires de `note45/cases/c3000_pairs.txt` vérifient toutes la note A et ont toutes $qr$ carré modulo $p$, donc $qr\equiv1 \pmod{\gcd(8,2^{v_2(p)})}$. Aucune n'est homéomorphe. Pour 31 d'entre elles, la puissance de 2 se partage entre les deux facteurs, par exemple $(256,47,79)$.
- **CONJECTURÉ** : le théorème vaut aussi pour les entrelacs rationnels, avec l'orientation du polynôme `J` utilisée là-bas. Cette orientation n'est pas vérifiée (voir note 45). Il manquerait une congruence 2-adique supplémentaire, que la seule trace modulo $p$ ne fournit pas. Nous ne l'avons pas trouvée.
- Remarque : pour les entrelacs, l'énoncé doit préciser l'orientation des composantes, puisque le polynôme de Jones en dépend. Jost et Lewark (arXiv:2601.16588, ex. 5.3) montrent aussi que, pour les entrelacs, certaines valeurs de $V$ ne sont pas déterminées par le revêtement double.

## 2. Lean ([`lean/Lens.lean`](../../lean/Lens.lean), sortie dans [`lean/compilation_lens.log`](../../lean/compilation_lens.log))

Lean 4.37, Mathlib b19a33db, `lean -M 5500 Lens.lean`. **Aucun `sorry`.** `#print axioms` donne seulement `[propext, Classical.choice, Quot.sound]` pour les trois théorèmes. SHA-256 du fichier : `255c5c2c…dd00`.

| Énoncé | Contenu |
| --- | --- |
| `Lens.lift` | Hensel élémentaire : si $l\mid n^2-u$, avec $n$ et $2$ premiers à $l$, il existe $m$ premier à $l$ avec $l^{k+1}\mid m^2-u$. Témoin explicite : $m+l^{k+1}t$ |
| `Lens.prime_pow_case` | Le cas $p=\ell^k$ |
| `Lens.crt_step` | Restes chinois pour « être un carré modulo » |
| **`Lens.square_of_dvd`** | $p$ impair, $\gcd(q,p)=1$, $p\mid(r-q)(qr-1)$ $\Rightarrow$ $\exists n,\ p\mid n^2-qr$. Récurrence par `Nat.recOnPosPrimePosCoprime` |
| `Lens.isSquare_zmod` | La même chose dans `ZMod p` : `IsSquare (q*r : ZMod p)` |
| **`Lens.square_of_trace`** | Le pont avec l'étape 5 de la note A : si $p\mid qd+1$, $p\mid rd'+1$ et $p\mid(d-q)-(d'-r)$ (égalité modulo $p$ des traces des deux matrices de première colonne $(-q,p)$ et $(-r,p)$, de coins inférieurs droits $d$ et $d'$), alors $qr$ est un carré modulo $p$ |

**Ce que Lean ne dit pas :**
- les étapes 1 à 4 de la note A (l'égalité des polynômes de Jones entraîne l'égalité des traces modulo $p$). Elles ne sont pas formalisées dans `/home/claude/jones/lean`, et `THEOREM.md` le dit : « Not yet checked by Lean » ;
- le corollaire 4 ;
- les théorèmes de Whitehead, de Reidemeister–Brody et de Hodgson–Rubinstein.

## 3. Réciproque : la condition est nécessaire, très loin d'être suffisante

Le programme `lenspairs.c` compte les paires non ordonnées de classes d'espaces lenticulaires (classe de $q$ = $\lbrace \pm q^{\pm1}\rbrace$), pour $3\le p<3000$. Sortie dans `lenspairs_3000.txt`, environ 11 s. Les jumeaux viennent de `join.py`. **CALCULÉ :**

| $p<3000$ | Paires h.é. non homéomorphes | Paires qui vérifient la note A (pour un choix de signe) | dont h.é. | Paires de jumeaux de Jones |
| --- | --- | --- | --- | --- |
| impair | 52 459 270 | 195 968 | 195 968 (100 %, théorème) | **1 807** |
| pair | 10 237 148 | 218 424 | 140 122 | **1 007** (toutes h.é.) |

- **Impair :** jumeaux / paires h.é. ≈ $3{,}4\times10^{-5}$ ; jumeaux / paires de la note A ≈ 0,9 % ; paires de la note A / paires h.é. ≈ 0,37 %. Donc l'homotopie est très loin de suffire. Même la condition de la note A, qui est bien plus fine, ne donne un jumeau qu'une fois sur 110 environ.
- **Exemple :** pour $p=943$, il y a 12 100 paires h.é. non homéomorphes, 95 paires qui vérifient la note A, et 2 paires de jumeaux : $(173,196)$ et $(168,332)$.
- **Le meilleur rapport** est atteint pour $p=130$ : 1 jumeau sur 3 paires de la note A. Le cas impair suivant est $p=49$ : 1 sur 6.
- **Les jumeaux de 1807 et 1007** sont exactement ceux du recensement et de `c3000_pairs` (même nombre de paires de classes).

Il y a donc une hiérarchie stricte : jumeaux de Jones ⊂ note A (avec signes) ⊂ h.é. orientée ⊂ h.é. Le théorème est la **flèche « note A ⇒ h.é. orientée »**.

## 4. Littérature (WebSearch/WebFetch seulement, lecture partielle)

- **Lewallen, arXiv:1407.0769** (« Floergåsbord », thèse, Princeton). Le chapitre 3 donne une formule « purement topologique » du polynôme de Jones de $K(p,q)$. Elle utilise une fonction $I_{p,q}:\mathbb Z/p\to\mathbb Z$, construite à partir des invariants $d$ (Heegaard Floer) et $\rho$ (Atiyah–Patodi–Singer / Casson–Gordon) de $L(p,q)$, avec la signature et une somme sur les orientations relatives. C'est la direction *lenticulaire ⇒ Jones*, pas la nôtre. Nous n'avons lu que le résumé.
- **Lickorish–Millett (1986)** : $V(e^{i\pi/3})=\pm i^{c-1}(i\sqrt3)^{\dim H_1(\Sigma_2;\mathbb F_3)}$, et $V(i)$ donne l'invariant d'Arf.
- **Jost–Lewark, arXiv:2601.16588 (2026)**. Pour tout nœud, $V_K(e^{2\pi i/6})$ est entièrement déterminé par $H_1(D_K)$ et sa forme d'enlacement. Leur théorème 1.1 donne le signe par $(-1)^{\alpha+\dim H_1(D_K;\mathbb F_3)+\sum_k r_{3,k}}$, avec les invariants de Wall $r_{p,k}$. Le polynôme de Jones ne fixe donc que la **parité de $\sum_k r_{3,k}$**, pas la partie 3-primaire de la forme. Encore la direction *forme ⇒ Jones*.
- **Kanenobu (PAMS 110, 1990)** : pour les nœuds et entrelacs à 2 ponts, le polynôme $Q$ se calcule à partir du polynôme de Jones. **Rong (Indiana Univ. Math. J. 40, 1991)**, d'après Stoimenow (math/0405076) : le signe de $Q_K((\sqrt5-1)/2)$, pour $5\nmid\det K$, s'interprète par la forme de Goeritz. En combinant les deux, le polynôme de Jones d'un nœud à 2 ponts donne une information de type « symbole de Legendre en 5 ». C'est cohérent avec notre résultat, mais beaucoup plus faible. Nous n'avons pas lu Rong.
- **Dedekind :** Jabuka–Robins–Wang (arXiv:1103.0370) et Girstmair (arXiv:1304.4716, 2102.06374) ont la même divisibilité pour l'égalité de sommes de Dedekind. Mais **nous n'y avons pas trouvé** la conséquence « $qr$ est un carré », ni « les espaces lenticulaires sont h.é. ». Le même argument s'y applique mot pour mot ($p$ impair) : des sommes de Dedekind égales entraînent des espaces lenticulaires h.é. de façon orientée. Ce n'est pas vérifié dans les textes complets.
- **Question générale** : le polynôme de Jones détermine-t-il la forme d'enlacement de $\Sigma_2$ pour **tous** les nœuds ? **Nous n'avons trouvé ni preuve ni contre-exemple.** Ce qui est connu : $|H_1|=|V(-1)|$, $\dim H_1(\cdot;\mathbb F_3)$, Arf, et la parité de $\sum r_{3,k}$. Jost–Lewark présentent l'interprétation 3-dimensionnelle de Jones comme un problème ouvert fondamental. Pour les nœuds à 2 ponts, notre énoncé dit oui (pour $p$ impair) : le polynôme de Jones détermine la forme à isomorphisme près. Nous ne savons pas si cette remarque est dans la littérature. **Recherche non exhaustive.**

## 5. Fichiers

- `/home/claude/note48_lenticulaires/Lens.lean`, `lean_output.log` : la preuve Lean.
- `check_census.py` : les 32 793 paires impaires.
- `check_even.py`, `even2.py` : les 1007 paires JJ paires.
- `lenspairs.c`, `lenspairs_3000.txt`, `join.py` : la réciproque (§3).

## 6. Résumé (15 lignes)

1. PROUVÉ : si $p$ est impair et $K(p/q)\ne K(p/r)$ ont le même polynôme de Jones, alors $qr$ est un carré modulo $p$.
2. Donc $L(p,q)$ et $L(p,r)$ sont h.é. en préservant l'orientation : même forme d'enlacement.
3. Et ils ne sont pas homéomorphes, par Reidemeister–Brody et le corollaire 4 (Ren–Yanagawa) ; Schubert n'est utile que dans sa direction facile.
4. L'hypothèse « non miroirs » est superflue : un miroir de même polynôme est amphichiral, donc égal.
5. Le cœur arithmétique (note A ⇒ carré) est vérifié par Lean, sans `sorry` : `Lens.square_of_dvd`, `isSquare_zmod`, `square_of_trace`.
6. Lean ne vérifie pas que l'égalité des polynômes de Jones entraîne l'égalité des traces (note A, preuve papier), ni les classifications classiques.
7. CALCULÉ : 32 793/32 793 paires vérifient « $qr$ carré » avec leurs signes ; 0 homéomorphisme.
8. La version orientée apporte vraiment quelque chose pour 31 090 paires (où $-1$ n'est pas un carré modulo $p$).
9. Pour $p$ pair, le cœur arithmétique est FAUX : $p=8$, $q=1$, $r=5$ vérifient la note A, mais $L(8,1)\not\simeq L(8,5)$.
10. Pourtant les 1007 jumeaux pairs ($p<3000$) sont tous h.é. : CONJECTURÉ pour les entrelacs, il manque une congruence en 2.
11. Réciproque, $p$ impair $<3000$ : 52,5 millions de paires h.é. non homéomorphes, 196 000 paires de la note A, 1807 jumeaux.
12. Donc la condition est nécessaire, mais très loin d'être suffisante : environ $3\times10^{-5}$ des paires h.é., 0,9 % des paires de la note A.
13. Littérature : Lewallen et Jost–Lewark vont dans le sens forme/lenticulaire ⇒ Jones ; Lickorish–Millett ne donnent que $\mathbb F_3$ et Arf.
14. Nous n'avons trouvé nulle part l'énoncé « Jones détermine la forme d'enlacement de $\Sigma_2$ » pour les nœuds à 2 ponts, ni en général ; la recherche n'est pas exhaustive.
15. Nous ne revendiquons pas la nouveauté ; l'argument s'applique aussi aux sommes de Dedekind égales (Jabuka–Robins–Wang).

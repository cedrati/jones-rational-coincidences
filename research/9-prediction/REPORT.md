# Note 51 : test de prédiction à l'aveugle — quels mondes de parents bloquent ?

> **Archive, 28 décembre 2026.** Les chemins `/home/claude/…` désignent l'environnement de travail ; les fichiers binaires (`.pkl`, l'exécutable `probe`) ne sont pas archivés.

*Agent de recherche, 28 déc. 2026. Dossier : `/home/claude/note51_prediction/`. J'ai lu `note47_trous`, `note42_seuil`, `jones/twins` et `jones/census` sans rien y écrire. Rien n'a été publié. Chaque exécution a pris moins de 4 min.*

Statuts : **PROUVÉ**, **CALCULÉ** (exact, recensement p < 20 000), **CONJECTURÉ**.

## 0. Réponse courte

- **Aucune règle arithmétique simple ne bat les références** : fraction continue, q² ≡ ±1, n du monde, genre.
- **Une règle calculable à partir du seul parent les bat nettement** : la règle **R08**, figée avant de voir le test, qui ne lit pas le recensement.
  - Elle énumère les éléments du groupe G_κ du monde dont le coefficient c vaut au plus 1 000.
  - Elle prédit BLOQUANT si la partie V₊ de leur image dans H₁(X₀(b²)) est non nulle, c'est-à-dire si un d = (1+σ_*)[x] est non nul.
- **Résultats sur le test** (81 mondes déterminés, 31 < c ≤ 60) :

| règle | VP | FP | FN | VN | exactitude équilibrée |
|---|---|---|---|---|---|
| **R08 (figée)** | 7 | **0** | 7 | 67 | **0,750** |
| b ≥ 23 | 13 | 42 | 1 | 25 | 0,651 |
| b premier ≥ 23 | 11 | 38 | 3 | 29 | 0,609 |

- **Précision 100 %, rappel 50 %.**
- Avec une échelle plus grande (C = 2 000, puis 5 000), le rappel monte à 11/14, puis 12/14, **toujours sans faux positif**. Ce sont des analyses a posteriori, non figées.

## 1. Protocole et étiquettes (CALCULÉ)

- **Paire bloquée.** Sa ligne de `obstruction/results.txt` a deux jetons, tous deux DIFF (test de la note C dans les deux orientations). Cela donne 1 015 paires.
- **Monde d'une orientation.** C'est la clé (b, n, κ) de `kappa.key`, copiée de note47 (`keys.pkl`, 65 586 orientations, aucune clé vide).
- **Parents.** Ce sont toutes les fractions c/q avec 3 ≤ c ≤ 60 et pgcd(c, q) = 1, nœuds et entrelacs (`parents.py`).
  - L'unité est le **monde** K = clé(c/q). Plusieurs fractions peuvent donner le même monde ; c_min est la plus petite.
  - Les mondes à b pair sont écartés, car le recensement ne contient pas d'orientation à b pair.
  - On obtient 211 mondes à b impair.
  - Un parent est « impropre » si b ≠ c_min, par exemple 34/5, dont le monde est à b = 17.
- **Étiquettes.** Une paire appartient à K si l'une de ses orientations est dans K.
  - **BLOQUANT** : au moins une paire bloquée.
  - **NON BLOQUANT** : au moins N0 = 5 paires, aucune bloquée.
  - **INDÉTERMINÉ** : sinon.
- **Découpage.**
  - Entraînement : c_min ≤ 31, soit 56 mondes (44 déterminés : 3 BLOQUANTS, 41 NON BLOQUANTS).
  - Test : 31 < c_min ≤ 60, soit 155 mondes (81 déterminés : 14 BLOQUANTS, 67 NON BLOQUANTS, et 74 indéterminés).
- **Ordre des étapes, vérifiable par les dates des fichiers.** L'heure de `rule.txt` est en UTC (13:58:37Z) ; les autres heures sont locales (UTC+1).
  1. `features.pkl` (14:57:51)
  2. `candidates.txt` (14:58:24)
  3. `labels_train.pkl` (14:58:25)
  4. `rule.txt`, figé à 13:58:37Z, avec les empreintes dans `frozen.sha256`
  5. `labels_test.pkl` (14:58:51), par un script séparé, `label_test.py`
  6. `posthoc.pkl` (15:03)
- **Choix de la règle.** Il est mécanique : `select_rule.py` prend la meilleure exactitude équilibrée sur l'entraînement parmi 14 candidates déclarées d'avance. En cas d'égalité, la première de la liste l'emporte ; les références sont en tête.
  - R08, R09, R11 et R13 font toutes 3/3 et 0 FP à l'entraînement. R08 l'emporte car elle vient en premier dans la liste.
- **Biais à déclarer honnêtement.** Avant d'écrire la liste, j'avais lu `note42/spec.txt`, comme le demandait la consigne. Ce fichier nomme les parents « spéciaux » jusqu'au déterminant 200, dont 37/13, 41/6, 41/13, 43/9, … Ce sont des mondes avec au moins une orientation DIFF.
  - Le test n'est donc pas parfaitement aveugle pour moi.
  - Les règles fondées sur la sonde ne sont pas tirées de cette liste : leurs seuils sont fixes (C = 500, 1 000, 2 000).

## 2. La sonde intrinsèque de G_κ (`probe.cpp`)

- **Ce qu'elle fait.** Pour chaque b, elle parcourt c = b·m ≤ C, a mod c, et t = n/b. Elle garde x = (a, β ; c, δ) si deux conditions sont remplies :
  - T^t x T^{−t} est entière ;
  - la clé (b, n, κ) de x, calculée par la même représentation de Jones modulo 2⁶¹−1 que `kappa.py`, est celle d'un monde parent.
- **Elle ne lit jamais le recensement.** Elle trouve aussi les entrelacs (c pair).
- **Contrôle (`check_probe.py`).** Pour C = 1 000, 2 000 et 5 000, la sonde retrouve toutes les orientations du recensement dont c ≤ C et tous les parents : 0 manquant sur 352, 1 028 et 4 079 orientations, et 0 sur 890 parents.
- **Calcul des vecteurs (`features.py`).** Pour chaque élément, on calcule la classe [x] et le vecteur d = [x] − [h^τ] dans H₁(X₀(b²)), à partir du point (b : n), comme dans `note47/dvec.py`.
- **On en tire trois grandeurs :**
  - le rang de l'image, noté img(C) ;
  - le rang de span{d} = (1+σ_*)(image), noté V₊(C) ;
  - le nombre d'éléments séparés.
- **On retrouve note47.** 23/4 a img 7 et V₊ 2 ; 29/5 a V₊ 4 ; 29/9 a V₊ 2 (note47 donnait 1, sans les entrelacs) ; tous les 31/k ont V₊ 0 ; 34/5 a V₊ 2 dès c ≤ 1 000, grâce à des éléments d'entrelacs.

## 3. Résultats

### 3.1 Entraînement (`rule.txt`)

| règle | VP | FP | FN | VN | équilibrée |
|---|---|---|---|---|---|
| b ≥ 23 | 3 | 17 | 0 | 24 | 0,793 |
| b premier ≥ 23 | 3 | 15 | 0 | 26 | 0,817 |
| fraction continue de longueur 2 et b ≥ 23 | 2 | 7 | 1 | 34 | 0,748 |
| q² ≡ ±1 | 0 | 3 | 3 | 38 | 0,463 |
| n ≤ 2 et b ≥ 23 | 2 | 2 | 1 | 39 | 0,809 |
| V₊(500) > 0 | 2 | 0 | 1 | 41 | 0,833 |
| **V₊(1000) > 0 (R08, figée)** | 3 | 0 | 0 | 41 | 1,000 |
| img(2000) ≥ 5 | 3 | 0 | 0 | 41 | 1,000 |

### 3.2 Test (`label_test.log`)

| règle | VP | FP | FN | VN | équilibrée | exactitude |
|---|---|---|---|---|---|---|
| **R08 figée** | 7 | 0 | 7 | 67 | **0,750** | 0,914 |
| b ≥ 23 (= genre ≥ 30) | 13 | 42 | 1 | 25 | 0,651 | 0,469 |
| b premier ≥ 23 | 11 | 38 | 3 | 29 | 0,609 | 0,494 |
| propre et premier ≥ 23 | 11 | 36 | 3 | 31 | 0,624 | 0,519 |
| n ≤ 2 et b ≥ 23 | 4 | 2 | 10 | 65 | 0,628 | 0,852 |
| fraction continue de longueur 2 et b ≥ 23 | 1 | 11 | 13 | 56 | 0,454 | 0,704 |
| q² ≡ ±1 | 0 | 0 | 14 | 67 | 0,500 | 0,827 |

- **Les règles arithmétiques s'effondrent ou ne battent pas les références.** C'est **CALCULÉ**. Par exemple, la règle « fraction continue [m, m−1] » qui semblait sortir de 23/4 et 29/5 ne survit pas.
- **R08 bat les deux références** en exactitude équilibrée (+0,10) et en exactitude (+0,44).
- **Le rappel est sa faiblesse.** Ses 7 FN sont 37/13, 50/13, 41/6, 41/13, 53/11, 53/12 et 53/17.
- **Robustesse.** Les mêmes conclusions tiennent avec N0 = 10 et N0 = 20 (`posthoc.log`). Avec N0 = 20, la référence b ≥ 23 monte à 0,831, et R08 reste à 0,750 : à ce seuil, R08 **ne bat plus** la référence en exactitude équilibrée. Elle n'a toujours aucun FP.
- **Étiquette « future ».** On ne compte que les paires avec p > 1 000, donc au-delà de l'échelle de la sonde. Les étiquettes et les scores sont identiques : la sonde ne lit donc pas la réponse dans les petits p.

### 3.3 A posteriori (non figé, `posthoc.py`)

- **Le rappel monte avec l'échelle**, sans aucun FP :
  - V₊(2000) > 0 : 11/14 ;
  - V₊(5000) > 0 : 12/14 ;
  - img(5000) ≥ 5 : 13/14, avec 1 FP (51/11, b = 17 : img 6, V₊ 0).
- **Une échelle proportionnelle à b fait moins bien.** Avec C = 40b, on obtient 9/14 ; avec C = 80b, 11/14.
- **Les deux échecs restants** sont 37/13 et 53/17. Chacun n'a qu'**une** paire bloquée, à p = 19 721 et 16 907, et V₊(5000) = 0.
- **Sur les 211 mondes**, 15 ont V₊(5000) > 0, et **les 15 sont BLOQUANTS**. Les 74 mondes de test indéterminés ont tous V₊ = 0.
- **La sonde voit le blocage avant le recensement.** Dans 14 des 17 mondes BLOQUANTS, elle trouve un élément séparé à un c plus petit que la première paire bloquée. Exemple : 34/5, avec des entrelacs avant 6 511.

## 4. Statuts

- **PROUVÉ (condition nécessaire, lecture de note47).** Si (1+σ_*)(I_κ) = 0, où I_κ est l'image de tout G_κ, alors aucun élément du monde n'a d ≠ 0. Le monde n'a donc aucune orientation DIFF et ne peut pas bloquer.
  - Ce n'est pas en soi une règle de prédiction, car I_κ est l'image du groupe infini G_κ.
  - La réciproque n'est pas prouvée : il faudrait que l'autre orientation d'une paire soit aussi DIFF.
- **CALCULÉ.**
  - Les tableaux ci-dessus.
  - « V₊ sondé > 0 ⇒ BLOQUANT » vaut sans exception : 15 mondes sur 15, pour C ≤ 5 000.
  - La règle figée bat les références au seuil N0 = 5 et à N0 = 10, mais pas à N0 = 20.
  - Aucune règle arithmétique testée ne les bat.
- **CONJECTURÉ.**
  - Un monde bloque si et seulement si (1+σ_*)(I_κ) ≠ 0.
  - Cette partie V₊ est atteinte par des éléments de G_κ dont le c est petit devant le premier blocage, mais pas toujours : 37/13 et 53/17 en sont les contre-exemples à l'échelle 5 000.
- **Limite.** La sonde est un critère *calculatoire*, pas une formule fermée en b/k. Elle dit « l'obstruction déjà visible à petite échelle persiste et produit des paires bloquées ». Elle ne dit pas *pourquoi* 23/4 a une partie V₊ et 23/7 non : cette question reste ouverte.

## Fichiers

- `keys.py` → `keys.pkl` : les mondes des orientations du recensement.
- `parents.py` → `units.pkl` : les mondes des parents.
- `probe.cpp`, `probe_{1000,2000,5000}.txt`, `check_probe.py` : la sonde et son contrôle.
- `features.py` → `features.pkl`, `features.log` : les caractéristiques des mondes.
- `candidates.txt`, `rules.py`, `select_rule.py`, `rule.txt`, `frozen.sha256` : les règles candidates et la règle figée.
- `label_lib.py`, `label_train.py`, `label_test.py` et leurs `.log` : les étiquettes et l'évaluation.
- `posthoc.py`, `posthoc.log` : les analyses a posteriori.
- `lib.py`, `kappa.py` : copiés de note47.

## Résumé (15 lignes)

1. J'ai étiqueté 211 mondes de parents c/q (c ≤ 60) avec le recensement p < 20 000. BLOQUANT : une paire DIFF dans les deux orientations. NON BLOQUANT : au moins 5 paires et aucune bloquée.
2. Entraînement (c ≤ 31) : 44 mondes déterminés, dont 3 bloquants (23/4, 29/5, 29/9). Test (31 < c ≤ 60) : 81 mondes déterminés, dont 14 bloquants.
3. J'ai déclaré 14 règles candidates à l'avance et choisi mécaniquement R08. Elle a été figée dans `rule.txt` avant le calcul des étiquettes de test, qui a été fait par un script séparé.
4. R08 utilise une sonde C++ qui ne lit pas le recensement. Elle énumère les éléments de G_κ avec c ≤ 1 000 et dit BLOQUANT si la partie V₊ de leur image dans H₁(X₀(b²)) est non nulle.
5. La sonde est validée : elle retrouve 100 % des orientations du recensement et des parents dont c ≤ C.
6. Test : R08 obtient 7 VP, 0 FP, 7 FN et 67 VN, soit une exactitude équilibrée de 0,750 et une exactitude de 0,914.
7. Références : « b ≥ 23 » donne 0,651 et 0,469 ; « b premier ≥ 23 » donne 0,609 et 0,494. R08 les bat à N0 = 5 et N0 = 10, mais pas à N0 = 20.
8. Les règles arithmétiques (fraction continue, q² ≡ ±1, n, genre) ne battent pas les références sur le test.
9. A posteriori : avec C = 2 000 puis 5 000, le rappel passe à 11/14 puis 12/14, toujours avec 0 faux positif.
10. « V₊ sondé > 0 ⇒ bloquant » vaut pour 15 mondes sur 15 (CALCULÉ).
11. Le sens réciproque, « V₊(I_κ) = 0 ⇒ jamais bloquant », est PROUVÉ via d = (1+σ)[g].
12. Les échecs restants, 37/13 et 53/17, n'ont qu'une paire bloquée tardive (p ≈ 17 000 à 20 000).
13. Biais déclaré : j'avais lu la liste spec.txt avant de figer, mais les seuils de la sonde n'en dépendent pas.
14. Le critère est calculatoire, pas une formule fermée en b/k. Pourquoi 23/4 et pas 23/7 reste ouvert.
15. Conjecture : un monde bloque si et seulement si (1+σ_*)(I_κ) ≠ 0, et une sonde à petite échelle suffit le plus souvent.

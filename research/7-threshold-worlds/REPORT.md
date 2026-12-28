# Note 47 : pourquoi les petits b ne bloquent (presque) pas — où vit la différence d

*Agent de recherche, 28 déc. 2026. Dossier : `/home/claude/note47_trous/`. J'ai seulement lu `/home/claude/jones` et `note44_pente/…`. Rien n'a été écrit ailleurs et rien n'a été publié. Tous les calculs sont exacts (entiers ou rationnels, python-flint). Chaque exécution a pris moins de 10 s.*

Statuts : **PROUVÉ** (preuve écrite ici), **CALCULÉ** (calcul exact sur le recensement, p < 20 000), **CONJECTURÉ**.

## 0. Résumé de la réponse

1. **Le sous-espace V_b existe, mais il n'explique rien (PROUVÉ et CALCULÉ).**
   - La symétrie en jeu est l'involution antiholomorphe σ = εU_t = (1, t ; 0, −1). Une fois transportée sur X₀(b²), elle vaut **ε·W_N** (Fricke composé avec z ↦ −z̄), et cela pour tout n.
   - On a toujours d = (1+σ_*)[g]. Donc d ∈ V_b = H₁(X₀(b²),ℚ)^{εW=+1}, qui est de dimension g, donc non nul dès b ≥ 7.
   - Les autres candidats échouent : ε seul, Fricke seul, partie nouvelle, partie ancienne, décomposition de Hecke.
2. **Ce qui gouverne le blocage, c'est la « taille homologique » du monde κ (CALCULÉ).**
   - Un monde κ, c'est (b, n, κ), avec son groupe G_κ ⊂ Γ_t.
   - Dans chaque monde, les classes [g] des jumeaux engendrent un sous-espace **minuscule** : rang 0 à 3 dans presque tous les mondes, même avec des centaines de jumeaux, alors que 2g vaut 2 à 134.
   - Ce sous-espace est très souvent la droite engendrée par la classe du nœud parent, sur laquelle φ est nul.
3. **Le seuil 23 (CALCULÉ).**
   - Pour b ≤ 19, aucun monde à parent propre (b/k) n'a d'image qui sorte de V₋. Tous ont φ_κ = 0.
   - Les rares blocages à b = 11, 13, 17, 19 viennent de mondes dont le parent a un déterminant multiple de b. Pour 17, c'est le parent **34/5**, un entrelacs à 2 composantes, dont les jumeaux commencent à p = 6 511.
   - À b = 23, le monde du parent propre **23/4** a une image de rang 7, dont la partie V₊ est de rang 2. Il fournit 48 des 48 orientations séparées des produits 23·r.

## 1. Cadre et vérification du code

- **`lib.py`.** Il construit le graphe des classes de Γ₀(N) sur P¹(ℤ/N), avec S : (c:d) ↦ (d:−c) et T : (c:d) ↦ (c:c+d).
  - Il calcule la marche d'un mot de la même façon que `obstruction.cpp`.
  - Il construit une base des poids : cycles fondamentaux du graphe des pointes, de dimension E − V + 1.
  - Il calcule les coordonnées d'une classe.
- **`dvec.py`.** Pour chaque paire du recensement et pour **les deux** orientations, il calcule b, n et le vecteur entier d = ⟨poids, chemin(g)⟩ − ⟨poids, chemin(h^τ)⟩, dans X₀(b²), en partant du point **P = (b:n)**.
- **Contrôles.**
  - Les marches de g et de h^τ se referment en P pour toutes les orientations (assertion).
  - Le verdict d ≠ 0 ⇔ DIFF coïncide avec `obstruction both` sur les 64 paires concernées (§2).
  - Le rang des classes des générateurs de Schreier vaut **2g** pour chaque b testé (assertion).

**Transport Γ_t → Γ₀(b²) (PROUVÉ).**
- Soient u, v tels que bu + nv = 1, et γ = (−v, u ; −b, −n). Alors γ⁻¹Γ₀(b²)γ = Γ_{n/b}, et la classe de base de Γ_t correspond au point (b:n).
- *Preuve.* Écrivons (b, n ; 0, b) = L·diag(1, b²)·R⁻¹ avec R = (u, −n ; v, b). Alors Γ_t = R Γ⁰(b²) R⁻¹, et Γ⁰ = SΓ₀S⁻¹.
- Pour p ≥ 5, le normalisateur de Γ₀(p²) dans SL₂(ℤ) est Γ₀(p²). L'identification H₁(X̄_t) ≅ H₁(X₀(b²)) est donc canonique, et l'on peut comparer des n différents.

## 2. Tâche 1 : le vecteur d, et le rang de son span (CALCULÉ, `dvec.py`)

Les deux orientations sont toujours calculées. « DIFF » compte les orientations avec d ≠ 0.

| b | g(X₀(b²)) | 2g | orientations | DIFF | rang span{d} |
|---|---|---|---|---|---|
| 3 | 0 | 0 | 11 443 | 0 | 0 |
| 5 | 0 | 0 | 1 718 | 0 | 0 |
| 7 | 1 | 2 | 7 011 | **0** | 0 |
| 9 | 4 | 8 | 1 051 | **0** | 0 |
| 11 | 6 | 12 | 4 531 | 18 | 2 |
| 13 | 8 | 16 | 1 376 | 2 | 2 |
| 15 | 19 | 38 | 67 | 28 | 9 |
| 17 | 17 | 34 | 1 214 | 24 | 5 |
| 19 | 22 | 44 | 1 437 | 18 | 10 |
| 21 | 41 | 82 | 150 | 44 | 19 |
| 23 | 35 | 70 | 690 | 137 | 11 |
| 25 | 48 | 96 | 229 | 81 | 19 |
| 27 | 64 | 128 | 122 | 25 | 14 |
| 29 | 58 | 116 | 592 | 127 | 16 |
| 31 | 67 | 134 | 558 | 174 | 24 |

- **Le rang 0 attendu pour b ≤ 13 est faux pour 11 et 13.** Il y a 18 et 2 orientations séparées. `results.txt` ne les montrait pas, car il saute la seconde orientation dès que la première est « same ».
- **Restriction aux produits p = ℓ·r (r premier > ℓ), orientation b = ℓ.** On retrouve exactement les chiffres de l'audit :

| ℓ | same / DIFF |
|---|---|
| 7 | 1 693 / 0 |
| 11 | 1 274 / 0 |
| 13 | 361 / 0 |
| 17 | 310 / 12 |
| 19 | 379 / 0 |
| 23 | **126 / 48** |
| 29 | 129 / 37 |
| 31 | 92 / 54 |

- **d prend très peu de valeurs.** Par exemple, b = 11 : 3 vecteurs distincts sur 18 ; b = 23 : 18 sur 137, avec des multiplicités 46, 33, 16, … Les DIFF se concentrent sur quelques classes n mod b : n ≡ −1 pour 17 ; n ≡ −2 pour 23 ; −1 et −4 pour 29.

## 3. Tâche 2 : les involutions et la partie nouvelle/ancienne (`analyse.py`, `sigma.py`, `hecke.py`)

### 3.1 La bonne symétrie (PROUVÉ)

- Note B donne h = U g U⁻¹, avec U = (1, t ; 0, 1), et h^τ = ε h⁻¹ ε, avec ε = diag(1, −1). Donc h^τ = σ g⁻¹ σ⁻¹, où **σ = εU = (1, t ; 0, −1)**.
- σ vérifie σ² = 1 et σΓ_tσ⁻¹ = Γ_t, car UΓ_tU⁻¹ = Γ_{−t} et εΓ_{−t}ε = Γ_t.
- Dans H₁(X̄_t, ℚ), on a [g⁻¹] = −[g]. D'où :

  **d = [g] − [h^τ] = (1 + σ_*)[g] ∈ V₊(σ).**

  Contrôle numérique : 300/300 tirages par b, pour b = 7, 11, 13, 17, 23.
- **Transport (PROUVÉ, calcul direct).** On a γ·(b, n ; 0, −b)·γ⁻¹ = (−ub², v(1+ub) ; nb², ub²). Multiplié à droite par (εW)⁻¹, il donne (−v(1+ub), u ; −uN, −n) ∈ Γ₀(N), de déterminant 1.
- Donc σ transporté vaut **ε·W_N modulo Γ₀(N), quel que soit n** (contrôle : 300/300).
- εW est une involution antiholomorphe, donc dim V₊ = dim V₋ = g. Calcul : 1, 6, 8, 17, 22, 35, 58, 67.

### 3.2 Les candidats rejetés (CALCULÉ)

- **ε seul (V₊) et Fricke seul.** Seulement 8/18 des d sont dans un espace propre de ε (b = 11) ; même chose pour Fricke. Les d sont tous dans V₊(εW), comme le prédit 3.1.
- **Dimensions de Fricke (+1) sur H₁** : 0 (b = 7), 4 (11), 6 (13), 14 (17), 18 (19), 30 (23), 52 (29), 60 (31). Rien ne s'annule pour 11, 13 ou 19 : ce n'est pas l'explication.
- **Partie ancienne/nouvelle.**

| b | dim H₁ nouvelle | dim H₁ ancienne |
|---|---|---|
| 7 | 2 | 0 |
| 11 | 8 | 4 |
| 13 | 16 | 0 |
| 17 | 30 | 4 |
| 19 | 40 | 4 |
| 23 | 62 | 8 |
| 29 | 108 | 8 |
| 31 | 126 | 8 |

  La partie ancienne est calculée par les deux applications de dégénérescence vers X₀(b).
  - L'hypothèse « d ∈ partie ancienne » est réfutée : b = 13 n'a pas de partie ancienne, et il a 2 d ≠ 0. Inversement, b = 9 a une partie ancienne (venant de X₀(27)) et 0 DIFF.
  - L'hypothèse « d ∈ partie nouvelle » est réfutée aussi. La part des d dans la partie nouvelle vaut 0/18 (11), 3/24 (17), 1/137 (23), mais 142/174 (31).
- **Décomposition de Hecke** (T₂, T₃, exacte). Pour b = 11, le span de d a dimension 2. Pourtant il a une composante non nulle dans **chacun** des 5 morceaux de Hecke. Le span de d n'est donc pas un sous-module de Hecke. La question n'est pas « quelle forme modulaire » : d vient de lacets particuliers.

## 4. Tâche 3 : la quantité qui gouverne le blocage

### 4.1 Les mondes κ (CALCULÉ, `world.py`, `span_g2.py`, `otherpar.py`)

- Le rapport κ est calculé par la fonction `al` de note44, en évaluant la représentation de Jones modulo 2⁶¹−1. Il range chaque orientation dans un monde (b, n, κ). Tout élément g d'un monde est dans G_κ.
- Pour chaque monde, on calcule le rang du span des classes [y] dans H₁. Ici y = g, ou h si le n brut vaut −n.
- **L'image est minuscule.**

| monde | orientations | rang des [y] |
|---|---|---|
| 11/2 | 3 474 | 1 |
| 11/3 | 665 | 1 |
| 13/2 | 604 | 3 |
| 17/3 | 581 | 3 |
| 19/4 | 668 | 3 |
| 19/3 | 430 | 1 |
| 23/4 | 183 | 7 |
| 23/7 | 103 | 2 |
| 29/5 | 147 | 11 |
| 29/9 | 107 | 4 |

  Pour b = 7, tous les mondes ont un rang ≤ 1.
- **Le lemme de rang 1 (PROUVÉ).**
  - Pour un parent x_P (matrice de b/k, prise dans Γ_t avec n = k + (−k)⁻¹ mod b), on a h^τ = x_P exactement, donc φ(x_P) = 0.
  - Si les classes d'un monde sont dans ℚ·[x_P], alors d = λ·φ(x_P) = 0.
  - Dans tous les mondes à parent propre de rang 1, le CALCUL montre que rang([y] + parents) = rang([y]). Ces mondes ne peuvent donc pas bloquer.
- **Les mondes qui bloquent sont peu nombreux et identifiés.** Dans l'orientation b = ℓ des produits ℓ·r, **toutes** les orientations séparées viennent des mondes suivants :

| ℓ | monde qui bloque | séparées / orientations du monde | autres mondes |
|---|---|---|---|
| 17 | **34/5** (un entrelacs) | 12/12 | 0 sur 310 |
| 23 | **23/4** | 48/65 | 0 sur 109 |
| 29 | **29/5** et **29/9** | 22/52 et 15/39 | 0 |
| 31 | **62/11** (+ quelques mondes sans petit parent) | 47/55 | — |

  Pour 7, 11, 13 et 19, aucun monde ne bloque.
- **Mondes à parent propre, rang de la partie V₊ (= rang de d).**

| b | rang V₊ |
|---|---|
| 7 à 19 | **0** pour tous |
| 23 | 2 (23/4) |
| 29 | 4 (29/5) et 1 (29/9) |
| 31 | **0** pour tous |

  Le cas 31 confirme la question ouverte de note44 : « 31 n'a pas de parent propre bloquant ». Il bloque par le monde du parent 62/11.

### 4.2 La quantité demandée

- La quantité qui vaut 0 pour b ≤ 19 et > 0 pour 23 est **Σ_{mondes à parent propre b/k} rang (1+σ_*)(I_κ)**, où I_κ = ℚ-span des classes de G_κ. Valeurs : 0, 0, 0, 0, 0 (b = 7 à 19), 2 (23), 5 (29), 0 (31).
- **Ce qu'elle prédit.**
  - Le nombre de DIFF à b fixé vaut la somme, sur les mondes où φ_κ ≠ 0, de leurs membres séparés. Pour 23, 121 des 137 DIFF sont dans 23/4.
  - « 17 rare » s'explique ainsi : le seul monde qui bloque, 34/5, n'a pas de parent propre, et ses membres sont grands (premier bloqué 6 511 = 17·383). Il n'y en a que 23 orientations sous 20 000.
- **Limite.** Cette quantité est **calculée sur les jumeaux du recensement**, pas dérivée d'un invariant intrinsèque de b. Elle reformule le blocage plus qu'elle ne le prédit a priori.
- **Négatifs.** Aucun des invariants suivants de b seul ne la prédit :

| invariant de b | valeurs (b = 7, 11, 13, 17, 19, 23, …) | pourquoi il échoue |
|---|---|---|
| genre de X₀(b²) | 1, 6, 8, 17, 22, 35 | — |
| dim V_b | égale au genre | — |
| genre de X₀⁺(b²) | 0, 2, 3, 7, 9, 15 | — |
| dimension ancienne | 0, 4, 0, 4, 4, 8 | 13 bloque avec 0 ; 9 a > 0 et 0 DIFF |
| genre de X₀(b) | 0, 1, 0, 1, 1, 2 | 11 et 19 valent 1 sans blocage ; 25 vaut 0 et bloque |

### 4.3 Différents n pour un même b (PROUVÉ et CALCULÉ)

- Les Γ_{n/b} sont tous conjugués à Γ₀(b²) par le γ explicite du §1. La symétrie σ_n se transporte en **la même** involution εW pour tous les n.
- La différence entre n ne tient donc pas à la géométrie. Elle tient aux mondes κ, c'est-à-dire aux groupes G_κ, qui eux dépendent de n.

## 5. Conclusion

- **PROUVÉ.**
  - d = (1+σ_*)[g], où σ est une involution antiholomorphe, conjuguée à ε·W_{b²} pour tout n.
  - Donc d ∈ V_b, de dimension exactement g(X₀(b²)), qui est > 0 pour b ≥ 7.
  - Lemme de rang 1 : un monde dont les classes sont proportionnelles à celle du parent ne bloque pas.
- **CALCULÉ.**
  - Les tableaux des §§2–4, avec les deux orientations.
  - Les d sont tous dans V₊(εW), et non dans les espaces propres de ε seul ou de Fricke seul.
  - Ni la partie nouvelle, ni la partie ancienne, ni Hecke ne les contiennent.
  - L'image des mondes dans H₁ est de rang ≤ 3 dans presque tous les mondes. Les seuls mondes qui bloquent sont 34/5 (pour 17), 23/4, 29/5, 29/9 et 62/11 (pour 31), plus quelques mondes de grand parent.
- **CONJECTURÉ.**
  - Le seuil 23 est une propriété des groupes minces G_κ, et non de la surface. Pour tous les parents propres b/k avec b ≤ 19, l'image I_κ de G_κ dans H₁(X₀(b²)) est contenue dans V₋(εW).
  - Pour 23/4, elle ne l'est pas.
  - Pourquoi ? C'est **ouvert**. Il faudrait calculer G_κ lui-même et ses générateurs, ce qui n'a pas été fait. Je n'ai pas trouvé de règle sur la fraction continue : [6,4], [6,5], [7,6] bloquent ; [5,4], [6,3], [8,4] ne bloquent pas.
- **Négatifs gardés.**
  - « Rang 0 pour b ≤ 13 » est faux : 11 et 13 ont des d ≠ 0 dans la seconde orientation, issus de mondes de parents 99/17, 110/19, etc.
  - Le genre, V_b, X₀⁺ et la partie ancienne/nouvelle n'expliquent pas le seuil.

## Fichiers

- `lib.py` : X₀(N), marches, poids, générateurs.
- `dvec.py` : d, sorties `d_<b>.pkl`.
- `analyse.py` : ε, Fricke, εW, ancien/nouveau.
- `hecke.py` : décomposition de Hecke.
- `sigma.py` : d = (1+σ)[g] et σ ≡ εW.
- `parents.py` : D_P = 0 pour les parents.
- `kappa.py` : `al` et `key`, copiés de note44.
- `world.py` : mondes, sortie `worlds.pkl`.
- `span_g.py`, `span_g2.py` : rang des classes par monde.
- `otherpar.py` : parents des mondes.
- `obstruction.cpp` : copie, recompilée pour le contrôle croisé.
- `diffs.txt`, `dp.txt` : contrôle croisé.

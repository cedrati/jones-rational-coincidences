# Audit contradictoire : dénominateurs des q-rationnels (28 déc. 2026)

Tout se trouve dans `research/2-composite-denominators/arbitre/`. Les programmes ont été écrits sans reprendre le code de `census.cpp` ni celui de `check.py`. J'ai seulement lu `census.cpp` pour connaître sa convention de représentants et sa définition de « allowed ».

## Méthode (indépendante)

- `poly.cpp` calcule des polynômes **exacts** à coefficients entiers (`vector<long long>`), sans aucun hachage. On prend x = a/s + 1, développé en fraction continue négative avec c_i ≥ 2. Le produit des matrices M(c) = ([c]_q, -q^(c-1); 1, 0) est fait **de gauche à droite**, avec la matrice 2x2 entière, alors que census.cpp et check.py utilisent la récurrence vectorielle de droite à gauche. S est l'entrée en bas de la première colonne. La multiplication par [c]_q se fait par sommes glissantes.
- `jets.cpp` calcule le développement de Taylor exact de S en q = 1+h jusqu'à l'ordre h^3 (`__int128`), par le même produit à gauche. Si les trois jets coïncident, il compare ensuite les polynômes exacts.
- La définition a été relue sur arXiv:2403.08446 (§2, (2.4), Prop. 2.2, Lemme 2.4, Conj. 1.2, Ex. 7.8, Thm 3.5).

## 1. Égalités non triviales : comparaison avec eq12000.txt — CONFIRMÉ

- Convention lue dans census.cpp : a est le représentant de sa classe si a ≤ (s − a⁻¹) mod s. Les lignes ne contiennent que des représentants.
- `./poly eq 1500` donne 2074 classes, et `eq12000.txt` restreint à s < 1500 en contient aussi 2074. **Les deux ensembles sont identiques** (même contenu après tri). Seul l'ordre des classes à l'intérieur d'un même s diffère : il suit le hachage d'un côté, l'ordre lexicographique des polynômes de l'autre.
- J'ai poussé jusqu'à s < 4000 (100 s) : 9506 classes de chaque côté, **identiques**. Le hachage à deux points mod 2^61−1 n'a produit ni faux positif ni faux négatif dans cette plage.
- Contrôle supplémentaire, mode `all`, avec toutes les classes complètes pour s < 1500. Chaque classe est stable par a ↦ −a⁻¹ (Thm 3.5 de KMRWY, vérifié numériquement), et chaque paire d'une même classe vérifie s | (a−b)(ab+1). Résultat : 0 échec.

## 2. Chiffres du README publié — TOUS CONFIRMÉS

| Affirmation | Recalcul |
|---|---|
| Lemme 2 exact pour 48 517 fractions, s < 400 | 48 517 fractions (2 ≤ s ≤ 399, 1 ≤ a < s), 0 échec. S(1)=s, coefficients ≥ 0, 2S'(1) ≡ a⁻¹−a |
| 10 655 paires a<b<s<260 de même S | 10 655 |
| 464 paires avec s ∤ ab+1 | 464 ; 0 violation de s \| (a−b)(ab+1) |
| Contre-exemple s=8 | S_{1/8} = [8]_q = 1+q+…+q^7 ≠ S_{3/8} = 1+2q+2q²+2q³+q⁴, et 8 \| (1−3)(3+1) = −8 |
| S_{5/24} = S_{11/24} | les deux valent 1+2q+3q²+4q³+4q⁴+4q⁵+3q⁶+2q⁷+q⁸, la valeur imprimée dans KMRWY §2.2 |
| S_{7/5} = q³+2q²+q+1 | confirmé : coefficients (1,1,2,1), conforme à l'Ex. 7.8 de l'article |
| Figure 2/7 | S = 1+q+2q²+2q³+q⁴, S'(1) = 15, 2·15 = 30 ≡ 2 (mod 7) et 4−2 = 2. Confirmé ; S_{3/7} a le même polynôme |
| Comptage : nombre de S_{a/p} distincts = (p+1)/2 si p≡1 [4], (p−1)/2 si p≡3 [4] | confirmé pour les 302 premiers impairs < 2000 (`./poly primes 2000`), 0 écart |

Remarques :
- Le corollaire de comptage **n'apparaît pas** dans le README publié. Il se déduit de la conjecture dans les deux sens : involution a ↦ −a⁻¹, avec 2 points fixes si p ≡ 1 (mod 4). Il utilise donc aussi le sens « si » (Thm 3.5 de KMRWY), qui n'est **pas** formalisé en Lean. Le formule n'a pas de sens pour p = 2.
- Dans check.py, « pairs … with the same denominator » signifie « même polynôme S ». Le mot « denominator » est ambigu, puisque s est déjà commun. C'est une question de rédaction, pas une erreur.

## 3. Statistiques des dérivées, s < 3000 — CONFIRMÉES

« allowed » dans census.cpp désigne deux représentants distincts (convention ci-dessus) qui ont le même a⁻¹ − a mod s, c'est-à-dire la même classe de S'(1) mod s d'après le Lemme 2.

`./jets 3000` (3 s) donne : allowed **932 679** ; même S' **56 307** ; même S',S'' **6 468** ; même S',S'',S''' **6 318** ; même S (polynômes exacts) **6 318**. C'est exactement la valeur attendue. Le Lemme 2 est vérifié sur toutes les fractions (0 échec). Le nombre total de paires de représentants de même S pour s < 3000 vaut aussi 6 318 dans `my_eq4000.txt`. Toutes les égalités sont donc bien « allowed », ce qui est cohérent avec le Théorème 1.

**Résultat négatif nouveau (CALCULÉ)** : l'égalité 6318 = 6318 ne se prolonge pas au-delà de 3000. Pour s < 6000, j'obtiens allowed 4 184 891, S' 224 165, S',S'' 18 386, S',S'',S''' 17 936, mais S égal seulement 17 928. Il y a 8 paires où S'(1), S''(1) et S'''(1) sont égaux alors que les polynômes S diffèrent :
s=3196 (1115,1251), (1287,1423) ; s=3960 (701,899), (2141,2339) ; s=4687 (632,741), (1194,1303) ; s=4819 (1632,1937), (2566,2871).
Il ne faut donc pas conjecturer que trois dérivées en q=1 déterminent S.

## 4. Lean : lecture critique de Published.lean

Compilation dans `arbitre/lean/` : copies des fichiers, SHA-256 identiques au log publié (ef37b606… et 11f1c0fa…). `Arithmetic` puis `Published` compilent sans erreur. Axiomes : propext, Classical.choice, Quot.sound uniquement, sans `sorry`. Le fichier `Probe.lean` vérifie que l'élaboration est bien réelle : une valeur fausse de S_{2/7} est **rejetée**, la vraie (figure) est **prouvée** (`fig_2_7`), et S_{−5/7} = S_{2/7} passe par le décalage.

Fidélité des définitions :
- `hj` : `hj [] = 0` et, puisque 1/0 = 0 en Lean, `hj [c] = c`. C'est correct pour le dernier chiffre. Avec des chiffres ≥ 2, toute queue non vide vérifie hj L ≥ 1 > 0, donc la convention 1/0 = 0 n'intervient **jamais** ailleurs. `IsDen` exige c ≠ [], ce qui écarte hj [] = 0. Pas de faille.
- `Mneg c = !![qint c, -X^(c-1); 1, 0]`, avec `qint c = Σ_{i<c} X^i` = [c]_q. La soustraction naturelle c−1 ne pose pas de problème puisque c ≥ 2. C'est bien (2.4).
- `col c = (c.map Mneg).prod *ᵥ ![1,0]` : le produit est pris dans l'ordre c₁…c_l, appliqué à (1,0)ᵗ, et `col c 1` = S. C'est la Prop. 2.2.
- `IsDen x f` : ∃ n ∈ ℤ, ∃ c non vide à chiffres ≥ 2 tels que hj c = x+n et f = S. Comme hj c > 1 dès que les chiffres sont ≥ 2, cela revient à « décaler vers x+n > 1 », c'est-à-dire (2.7)/(2.8)/Lemme 2.4. L'existence et l'unicité sont **prouvées** (`existsUnique_den`), y compris l'unicité des chiffres. `Sq` est défini par `choose`, ce qui est légitime ici.
- `conjecture_1_2` est **plus fort** que le sens « seulement si » de la Conj. 1.2 : l'article demande p premier impair et a, b > 0, alors que Lean accepte tout p premier (p = 2 compris, sans effet) et tous a, b ∈ ℤ premiers à p. La division (a:ℚ)/p réduit la fraction, ce qui ne change rien puisque a et p sont premiers entre eux. La conclusion `a*b ≡ -1 ∨ a ≡ b [ZMOD p]` est exactement celle de la conjecture.
- `prime_power` : e = 0 est permis (trivial), et ℓ ≡ 3 (mod 4) est bien requis. ℓ = 2 est exclu à juste titre, puisque −1 est un carré mod 2.
- `example_7_5` retrouve la valeur imprimée dans l'article. C'est un test utile de l'ordre du produit et de la normalisation.

Limites (déjà signalées dans le README) : Lean ne peut pas certifier que ces définitions sont celles de l'article, mais ma relecture conclut qu'elles le sont. Le sens « si » (Thm 3.5) n'est pas formalisé. Je n'ai trouvé **aucune faiblesse cachée**.

J'ai aussi vérifié à la main la preuve du Lemme 2 du README : 2M(c)' = (c−1)M + MZ − ZM en q=1, la règle du produit, puis l'entrée en bas à gauche 2S'(1) = ks + s + d − (a+ns). Tout est correct.

## Fichiers
`poly.cpp`, `jets.cpp`, `jets2.cpp` (affiche les 8 paires), `my_eq1500.txt`, `my_eq4000.txt`, `all1500.txt`, `lean/Probe.lean`, `lean/arith.log`, `lean/pub.log`.

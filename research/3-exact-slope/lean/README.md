# note44_pente — pente exacte de S_{a/s} en q = 1 (Lean 4)

Fichiers : `Arithmetic.lean`, `Published.lean` (copies inchangées de `./lean`, même sha256),
`Exact.lean` (nouveau), `LOG.txt` (versions, commandes, sortie `#print axioms`, sha256), `build.sh`.
Vérification numérique préalable : `../py/check.py` (invariants à q = 1 sur 5461 listes de chiffres ;
formule sur 5799 cas, s < 80, décalages n = 1, 2, 3, polynômes exacts).

Lean 4.37.0, Mathlib b19a33db. Aucun `sorry`. Axiomes : propext, Classical.choice, Quot.sound uniquement.

## Ce qui est démontré (`Exact.lean`)

`Sq x` est le dénominateur publié S_x(q) (arXiv:2403.08446, §2), défini dans `Published.lean` ;
`dv f` = f'(1), `ev f` = f(1).

* `exact_slope` : si 0 < a < s, pgcd(a, s) = 1, et a' ∈ [1, s−1] vérifie s ∣ a·a' − 1, alors
  S_{a/s} est **unitaire** et, dans ℤ,
  **2·S'_{a/s}(1) = N·s + a' − a**, où N = natDegree S_{a/s}.
* `exact_slope'` : la même chose avec a* = `inv s a`, l'inverse de a modulo s choisi dans [1, s−1]
  (`inverse_existsUnique` : il existe et est unique dès que s ≥ 2).
* `equal_den` / `equal_den'` : si 0 < a, b < s sont premiers à s et S_{a/s} = S_{b/s}, alors
  les degrés sont égaux (trivial), **a* − a = b* − b dans ℤ** (égalité exacte, pas seulement modulo s),
  et s ∣ (a − b)(ab + 1) (déjà le théorème `general`).
* Contrôle : sur l'exemple 7.8 (S_{2/5} = S_{7/5} = q³ + 2q² + q + 1), 2·S'(1) = 16 = 3·5 + 3 − 2.

## Schéma de preuve formalisé

Pour x = a/s + n (développement c₁, …, c_l, c_i ≥ 2, k_i = c_i − 1 ≥ 1), S = R(K) avec K = (k₂, …, k_l) :
1. `goodL_M` : la relation 2M' = lM + MZ − ZM en q = 1 avec l = Σ k_i exactement.
2. `degrees` : R(K) unitaire de degré Σ K, deg S(K) < Σ K ; donc N = Σ K.
3. `inv_ineq` : en q = 1, avec t = −M(K)₀₁ : 0 ≤ t < R(K)(1) = s et 0 ≤ S(K)(1) < s.
4. Donc S(K)(1) = s − a, puis (déterminant 1) t ≡ −a* mod s, d'où t = s − a* ;
   la ligne 0 de la relation 1 donne 2R(K)'(1) = N s − t + S(K)(1) = N s + a* − a.

Le premier chiffre c₁ (et donc le décalage n) n'intervient pas : S ne dépend que de c₂, …, c_l.

/-
La représentation `rep` ne dépend que de la matrice entière : si `m w = m w'`, alors `rep u w = rep u w'`.
Autrement dit `rep` passe au quotient `SL₂(ℤ)`. C'est la présentation classique
`SL₂(ℤ) = ⟨S, T | S⁴ = 1, (ST)³ = S²⟩`, prouvée ici « par la forme normale d'Euclide » :

* `psi s t a b c d` : la forme normale d'Euclide de la matrice `(a b; c d)`, calculée dans un groupe quelconque
  (récurrence sur `|c|`, avec la division `Int.fdiv`, qui est compatible avec les translations et le signe) ;
* `psi_T` : `psi(T x) = t · psi(x)` ; `psi_neg` : `psi(-x) = s² · psi(x)` ;
* `psi_S` : `psi(S x) = s · psi(x)` (c'est là que servent les relations `(st)³ = s²`, `s⁴ = 1`) ;
* `psi_word` : `psi(m w · X) = φ(w) · psi(X)` pour tout morphisme `φ` qui envoie `S, T` sur `s, t` ;
* `factor` : `m w = m w' → φ w = φ w'`, et `rep_congr` pour `φ = rep u` ;
* `exists_word` : toute matrice de `SL₂(ℤ)` est l'image d'un mot.
-/
import Counterexample
import Mathlib.Tactic.Group

namespace Obstruction
namespace Golden
open Matrix

/-! ## 1. La division d'Euclide utilisée -/

theorem rem_bound (a c : ℤ) (hc : c ≠ 0) :
    (0 < c → 0 ≤ a - c * a.fdiv c ∧ a - c * a.fdiv c < c) ∧
    (c < 0 → c < a - c * a.fdiv c ∧ a - c * a.fdiv c ≤ 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Int.fmod_def]; exact ⟨Int.fmod_nonneg_of_pos a h, Int.fmod_lt_of_pos a h⟩
  · have e : a - c * a.fdiv c = -((-a) - (-c) * (-a).fdiv (-c)) := by
      rw [Int.neg_fdiv_neg]; ring
    rw [e, ← Int.fmod_def]
    have h1 := Int.fmod_nonneg_of_pos (-a) (show 0 < -c by omega)
    have h2 := Int.fmod_lt_of_pos (-a) (show 0 < -c by omega)
    constructor <;> omega

theorem dec (a c : ℤ) (hc : c ≠ 0) : (c * a.fdiv c - a).natAbs < c.natAbs := by
  have h := rem_bound a c hc
  rcases lt_or_gt_of_ne hc with h' | h'
  · have := h.2 h'; omega
  · have := h.1 h'; omega

theorem fdiv_zero_of (a c : ℤ) (h : (0 < c ∧ 0 ≤ a ∧ a < c) ∨ (c < 0 ∧ c < a ∧ a ≤ 0)) : a.fdiv c = 0 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Int.fdiv_eq_zero_of_lt h2 h3
  · rw [← Int.neg_fdiv_neg]; exact Int.fdiv_eq_zero_of_lt (by omega) (by omega)

/-! ## 2. La forme normale, dans un groupe quelconque -/

section Psi
variable {G : Type*} [Group G] (s t : G)

/-- Forme normale d'Euclide de `(a b; c d)` : si `c = 0`, la matrice est `± T^(ab)` ; sinon
`(a b; c d) = T^k S (c d; ck-a dk-b)` avec `k = ⌊a/c⌋`. -/
def psi (a b c d : ℤ) : G :=
  if hc : c = 0 then (if a = 1 then t ^ (a * b) else s ^ 2 * t ^ (a * b))
  else t ^ (a.fdiv c) * s * psi c d (c * a.fdiv c - a) (d * a.fdiv c - b)
termination_by c.natAbs
decreasing_by exact dec a c hc

theorem psi_zero (a b d : ℤ) : psi s t a b 0 d = if a = 1 then t ^ (a * b) else s ^ 2 * t ^ (a * b) := by
  rw [psi, dif_pos rfl]

theorem psi_ne (a b c d : ℤ) (hc : c ≠ 0) :
    psi s t a b c d = t ^ (a.fdiv c) * s * psi s t c d (c * a.fdiv c - a) (d * a.fdiv c - b) := by
  rw [psi, dif_neg hc]

theorem psi_one : psi s t 1 0 0 1 = 1 := by rw [psi_zero]; simp

/-- Un morphisme de groupes commute à `psi`. -/
theorem psi_map {H : Type*} [Group H] (f : G →* H) (a b c d : ℤ) :
    f (psi s t a b c d) = psi (f s) (f t) a b c d := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc; rw [psi_zero, psi_zero]; split_ifs <;> simp
  · rw [psi_ne _ _ _ _ _ _ hc, psi_ne _ _ _ _ _ _ hc, map_mul, map_mul, map_zpow,
      psi_map f c d (c * a.fdiv c - a) (d * a.fdiv c - b)]
termination_by c.natAbs
decreasing_by exact dec a c hc

theorem unit_of_c0 {a b d : ℤ} (h : a * d - b * 0 = 1) : (a = 1 ∧ d = 1) ∨ (a = -1 ∧ d = -1) := by
  have h' : a * d = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

variable (h3 : (s * t) ^ 3 = s ^ 2) (h4 : s ^ 4 = 1)
include h3

theorem central : s ^ 2 * t = t * s ^ 2 := by
  have e : s ^ 2 * (s * t) = (s * t) * s ^ 2 := by
    rw [← h3, ← pow_succ, ← pow_succ']
  have e2 : s * (s ^ 2 * t) = s * (t * s ^ 2) := by
    calc s * (s ^ 2 * t) = s ^ 2 * (s * t) := by group
      _ = (s * t) * s ^ 2 := e
      _ = s * (t * s ^ 2) := by group
  exact mul_left_cancel e2

theorem sts : t⁻¹ * s * t⁻¹ * s⁻¹ = s * t := by
  have e : s * (t * s * t * s * t) = s * s := by
    calc s * (t * s * t * s * t) = (s * t) ^ 3 := by rw [pow_three]; group
      _ = s * s := by rw [h3, pow_two]
  have e1 := mul_left_cancel e
  calc t⁻¹ * s * t⁻¹ * s⁻¹ = t⁻¹ * (t * s * t * s * t) * t⁻¹ * s⁻¹ := by rw [e1]
    _ = s * t := by group

theorem central_zpow (n : ℤ) : s ^ 2 * t ^ n = t ^ n * s ^ 2 :=
  (Commute.zpow_right (central s t h3) n).eq

/-- `psi (T x) = t psi x`. -/
theorem psi_T (a b c d : ℤ) (hd : a * d - b * c = 1) :
    psi s t (a + c) (b + d) c d = t * psi s t a b c d := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    rcases unit_of_c0 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [add_zero]
      rw [psi_zero, psi_zero, if_pos rfl, if_pos rfl]; group
    · simp only [add_zero]
      rw [psi_zero, psi_zero, if_neg (by norm_num), if_neg (by norm_num), ← mul_assoc, ← central s t h3]
      group
  · rw [psi_ne _ _ _ _ _ _ hc, psi_ne _ _ _ _ _ _ hc]
    have e : (a + c).fdiv c = a.fdiv c + 1 := by
      have := Int.add_mul_fdiv_right a 1 hc; rwa [one_mul] at this
    have e1 : c * (a.fdiv c + 1) - (a + c) = c * a.fdiv c - a := by ring
    have e2 : d * (a.fdiv c + 1) - (b + d) = d * a.fdiv c - b := by ring
    rw [e, e1, e2]
    group

theorem psi_Tinv (a b c d : ℤ) (hd : a * d - b * c = 1) :
    psi s t (a - c) (b - d) c d = t⁻¹ * psi s t a b c d := by
  have := psi_T s t h3 (a - c) (b - d) c d (by linear_combination hd)
  rw [sub_add_cancel, sub_add_cancel] at this
  rw [this]; group

include h4

/-- `psi (-x) = s² psi x`. -/
theorem psi_neg (a b c d : ℤ) (hd : a * d - b * c = 1) :
    psi s t (-a) (-b) (-c) (-d) = s ^ 2 * psi s t a b c d := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    rcases unit_of_c0 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [neg_zero, psi_zero, psi_zero, if_neg (by norm_num), if_pos rfl]; group
    · rw [neg_zero, psi_zero, psi_zero, neg_neg, if_pos rfl, if_neg (by norm_num), ← mul_assoc, ← pow_add,
        show 2 + 2 = 4 from rfl, h4, one_mul]; group
  · have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
    rw [psi_ne _ _ _ _ _ _ hc', psi_ne _ _ _ _ _ _ hc, Int.neg_fdiv_neg]
    have e1 : -c * a.fdiv c - -a = -(c * a.fdiv c - a) := by ring
    have e2 : -d * a.fdiv c - -b = -(d * a.fdiv c - b) := by ring
    rw [e1, e2, psi_neg c d (c * a.fdiv c - a) (d * a.fdiv c - b) (by linear_combination hd)]
    have hc2 := central_zpow s t h3 (a.fdiv c)
    have hs : s * s ^ 2 = s ^ 2 * s := by group
    set P := psi s t c d (c * a.fdiv c - a) (d * a.fdiv c - b)
    calc t ^ a.fdiv c * s * (s ^ 2 * P) = t ^ a.fdiv c * (s * s ^ 2) * P := by group
      _ = (t ^ a.fdiv c * s ^ 2) * s * P := by rw [hs]; group
      _ = s ^ 2 * (t ^ a.fdiv c * s * P) := by rw [← hc2]; group
termination_by c.natAbs
decreasing_by exact dec a c hc

/-- La propriété `psi (S x) = s psi x`, avec `S (a b; c d) = (-c -d; a b)`. -/
def PS (a b c d : ℤ) : Prop := psi s t (-c) (-d) a b = s * psi s t a b c d

omit h3 h4 in
theorem PS_base (a b c d : ℤ) (ha : a ≠ 0) (h0 : (-c).fdiv a = 0) : PS s t a b c d := by
  unfold PS
  rw [psi_ne _ _ _ _ _ _ ha, h0]
  simp

theorem PS_neg (a b c d : ℤ) (hd : a * d - b * c = 1) (h : PS s t (-a) (-b) (-c) (-d)) : PS s t a b c d := by
  unfold PS at *
  rw [neg_neg, neg_neg, psi_neg s t h3 h4 a b c d hd] at h
  have h2 := psi_neg s t h3 h4 (-c) (-d) a b (by linear_combination hd)
  rw [neg_neg, neg_neg, h] at h2
  have hs : s * s ^ 2 = s ^ 2 * s := by group
  apply mul_left_cancel (a := s ^ 2)
  rw [← h2, ← mul_assoc, ← mul_assoc, hs]

theorem PS_ofS (a b c d : ℤ) (hd : a * d - b * c = 1) (h : PS s t c d (-a) (-b)) : PS s t a b c d := by
  unfold PS at *
  rw [neg_neg, neg_neg] at h
  have h2 := psi_neg s t h3 h4 c d (-a) (-b) (by linear_combination hd)
  rw [neg_neg, neg_neg] at h2
  rw [h2, h, ← mul_assoc, pow_two]

theorem PS_step (a b c d : ℤ) (hd : a * d - b * c = 1) (h1 : PS s t a b c d)
    (h2 : PS s t (a + c) (b + d) (-a) (-b)) : PS s t (a + c) (b + d) c d := by
  unfold PS at *
  rw [neg_neg, neg_neg] at h2
  rw [psi_T s t h3 a b c d hd]
  have L1 := psi_Tinv s t h3 a b (a + c) (b + d) (by linear_combination hd)
  rw [show a - (a + c) = -c by ring, show b - (b + d) = -d by ring] at L1
  have L2 := psi_Tinv s t h3 c d (-a) (-b) (by linear_combination hd)
  rw [sub_neg_eq_add, sub_neg_eq_add, add_comm c a, add_comm d b] at L2
  have L3 := psi_neg s t h3 h4 c d (-a) (-b) (by linear_combination hd)
  rw [neg_neg, neg_neg, h1] at L3
  set X := psi s t a b c d
  set Y := psi s t c d (-a) (-b)
  have hY : s * Y = X := by
    apply mul_left_cancel (a := s)
    rw [← mul_assoc, ← pow_two, ← L3]
  have hY' : Y = s⁻¹ * X := by rw [← hY]; group
  rw [L1, h2, L2, hY']
  calc t⁻¹ * (s * (t⁻¹ * (s⁻¹ * X))) = (t⁻¹ * s * t⁻¹ * s⁻¹) * X := by group
    _ = s * (t * X) := by rw [sts s t h3]; group

theorem PS_pos (a b c d : ℤ) (hd : a * d - b * c = 1) (ha : 0 < a) (hc : 0 < c)
    (IH : ∀ a' b' c' d', a'.natAbs + c'.natAbs < a.natAbs + c.natAbs → a' * d' - b' * c' = 1 → PS s t a' b' c' d') :
    PS s t a b c d := by
  rcases le_or_gt c a with hca | hca
  · have h1 := IH (a - c) (b - d) c d (by omega) (by linear_combination hd)
    have h2 : PS s t (a - c + c) (b - d + d) (-(a - c)) (-(b - d)) := by
      rw [sub_add_cancel, sub_add_cancel]
      apply PS_base s t a b _ _ (by omega)
      apply fdiv_zero_of; left; omega
    have := PS_step s t h3 h4 (a - c) (b - d) c d (by linear_combination hd) h1 h2
    rwa [sub_add_cancel, sub_add_cancel] at this
  · apply PS_ofS s t h3 h4 a b c d hd
    apply PS_base s t c d _ _ (by omega)
    rw [neg_neg]; apply fdiv_zero_of; left; omega

theorem PS_all (a b c d : ℤ) (hd : a * d - b * c = 1)
    (IH : ∀ a' b' c' d', a'.natAbs + c'.natAbs < a.natAbs + c.natAbs → a' * d' - b' * c' = 1 → PS s t a' b' c' d') :
    PS s t a b c d := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · -- a < 0, c < 0
      apply PS_neg s t h3 h4 a b c d hd
      apply PS_pos s t h3 h4 (-a) (-b) (-c) (-d) (by linear_combination hd) (by omega) (by omega)
      intro a' b' c' d' hm hd'; apply IH a' b' c' d' (by omega) hd'
    · subst ha
      apply PS_ofS s t h3 h4 0 b c d hd
      apply PS_base s t c d _ _ (by omega); simp
    · -- a > 0, c < 0
      rcases lt_or_ge (-c) a with h | h
      · apply PS_base s t a b c d (by omega); apply fdiv_zero_of; left; omega
      · apply PS_ofS s t h3 h4 a b c d hd
        apply PS_neg s t h3 h4 c d (-a) (-b) (by linear_combination hd)
        apply PS_pos s t h3 h4 (-c) (-d) (- -a) (- -b) (by linear_combination hd) (by omega) (by omega)
        intro a' b' c' d' hm hd'; apply IH a' b' c' d' (by omega) hd'
  · subst hc
    have ha : a ≠ 0 := by rintro rfl; simp at hd
    apply PS_base s t a b 0 d ha; simp
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · -- a < 0, c > 0
      rcases lt_or_ge c (-a) with h | h
      · apply PS_base s t a b c d (by omega); apply fdiv_zero_of; right; omega
      · apply PS_ofS s t h3 h4 a b c d hd
        apply PS_pos s t h3 h4 c d (-a) (-b) (by linear_combination hd) (by omega) (by omega)
        intro a' b' c' d' hm hd'; apply IH a' b' c' d' (by omega) hd'
    · subst ha
      apply PS_ofS s t h3 h4 0 b c d hd
      apply PS_base s t c d _ _ (by omega); simp
    · exact PS_pos s t h3 h4 a b c d hd ha hc IH

/-- **`psi (S x) = s psi x`.** -/
theorem psi_S (a b c d : ℤ) (hd : a * d - b * c = 1) : PS s t a b c d :=
  PS_all s t h3 h4 a b c d hd (fun a' b' c' d' _ hd' => psi_S a' b' c' d' hd')
termination_by a.natAbs + c.natAbs

end Psi

/-! ## 3. Mots et matrices -/

section Words
variable {G : Type*} [Group G] (s t : G)

/-- `psi` évaluée sur une matrice entière. -/
def psiM (X : SLZ) : G := psi s t (X.1 0 0) (X.1 0 1) (X.1 1 0) (X.1 1 1)

theorem m_of_false : m (FreeGroup.of false) = matS := by simp [m]
theorem m_of_true : m (FreeGroup.of true) = matT := by simp [m]

theorem psiM_one : psiM s t (1 : SLZ) = 1 := by
  unfold psiM; rw [one00, one01, one10, one11]; exact psi_one s t

variable (h3 : (s * t) ^ 3 = s ^ 2) (h4 : s ^ 4 = 1)
variable (φ : Word →* G) (hS : φ wS = s) (hT : φ wT = t)
include h3 h4 hS hT

theorem psiM_gen (b : Bool) (X : SLZ) : psiM s t (m (FreeGroup.of b) * X) = φ (FreeGroup.of b) * psiM s t X := by
  cases b
  · rw [m_of_false, show (FreeGroup.of false : Word) = wS from rfl, hS]
    have := psi_S s t h3 h4 (X.1 0 0) (X.1 0 1) (X.1 1 0) (X.1 1 1) (det_e X)
    unfold PS at this
    unfold psiM
    obtain ⟨s0, s1, s2, s3⟩ := matS_e
    simp only [mul_e, s0, s1, s2, s3]
    convert this using 2 <;> ring
  · rw [m_of_true, show (FreeGroup.of true : Word) = wT from rfl, hT]
    have := psi_T s t h3 (X.1 0 0) (X.1 0 1) (X.1 1 0) (X.1 1 1) (det_e X)
    unfold psiM
    simp only [mul_e, matT00, matT01, matT10, matT11]
    convert this using 2 <;> ring

/-- `psi (m w · X) = φ(w) psi(X)`. -/
theorem psi_word (w : Word) : ∀ X : SLZ, psiM s t (m w * X) = φ w * psiM s t X := by
  induction w using FreeGroup.induction_on with
  | one => intro X; simp
  | of b => exact psiM_gen s t h3 h4 φ hS hT b
  | inv_of b _ =>
    intro X
    have h := psiM_gen s t h3 h4 φ hS hT b (m (FreeGroup.of b)⁻¹ * X)
    rw [map_inv, ← mul_assoc, mul_inv_cancel, one_mul] at h
    rw [map_inv, map_inv, h]; group
  | mul x y hx hy =>
    intro X
    rw [map_mul, map_mul, mul_assoc, hx, hy, mul_assoc]

/-- **Le morphisme `φ` passe au quotient** : il ne dépend que de la matrice entière. -/
theorem factor (w w' : Word) (h : m w = m w') : φ w = φ w' := by
  have e1 := psi_word s t h3 h4 φ hS hT w 1
  have e2 := psi_word s t h3 h4 φ hS hT w' 1
  rw [psiM_one s t, mul_one, mul_one] at e1 e2
  rw [← e1, ← e2, h]

end Words

/-! ## 4. Le cas de `rep` -/

section RepCase
variable {R : Type*} [CommRing R] (u : Rˣ)

theorem rep_rel3 : (repS * repT u) ^ 3 = (repS : Matrix.SpecialLinearGroup (Fin 2) R) ^ 2 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_succ, repS, repT, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp

theorem rep_rel4 : (repS : Matrix.SpecialLinearGroup (Fin 2) R) ^ 4 = 1 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_succ, repS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- **`rep` ne dépend que de la matrice entière.** -/
theorem rep_congr (w w' : Word) (h : m w = m w') : rep u w = rep u w' :=
  factor repS (repT u) (rep_rel3 u) rep_rel4 (rep u) (rep_S u) (rep_T u) w w' h

end RepCase

/-! ## 5. Toute matrice entière est l'image d'un mot -/

theorem psi_self (a b c d : ℤ) (hd : a * d - b * c = 1) :
    (psi matS matT a b c d).1 0 0 = a ∧ (psi matS matT a b c d).1 0 1 = b ∧
    (psi matS matT a b c d).1 1 0 = c ∧ (psi matS matT a b c d).1 1 1 = d := by
  obtain ⟨s0, s1, s2, s3⟩ := matS_e
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    rcases unit_of_c0 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [psi_zero, if_pos rfl, one_mul]
      obtain ⟨t0, t1, t2, t3⟩ := matT_zpow b
      exact ⟨t0, t1, t2, t3⟩
    · rw [psi_zero, if_neg (by norm_num)]
      obtain ⟨t0, t1, t2, t3⟩ := matT_zpow (-1 * b)
      simp only [pow_two, mul_e, s0, s1, s2, s3, t0, t1, t2, t3]
      refine ⟨by ring, by ring, by ring, by ring⟩
  · rw [psi_ne _ _ _ _ _ _ hc]
    obtain ⟨y0, y1, y2, y3⟩ := psi_self c d (c * a.fdiv c - a) (d * a.fdiv c - b) (by linear_combination hd)
    obtain ⟨t0, t1, t2, t3⟩ := matT_zpow (a.fdiv c)
    simp only [mul_e, s0, s1, s2, s3, t0, t1, t2, t3, y0, y1, y2, y3]
    refine ⟨by ring, by ring, by ring, by ring⟩
termination_by c.natAbs
decreasing_by exact dec a c hc

/-- **Toute matrice de `SL₂(ℤ)` est la matrice d'un mot.** -/
theorem exists_word (X : SLZ) : ∃ w : Word, m w = X := by
  refine ⟨psi wS wT (X.1 0 0) (X.1 0 1) (X.1 1 0) (X.1 1 1), ?_⟩
  rw [psi_map wS wT m, m_S, m_T]
  obtain ⟨y0, y1, y2, y3⟩ := psi_self (X.1 0 0) (X.1 0 1) (X.1 1 0) (X.1 1 1) (det_e X)
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j
  · exact y0
  · exact y1
  · exact y2
  · exact y3

end Golden
end Obstruction

#print axioms Obstruction.Golden.psi_S
#print axioms Obstruction.Golden.rep_congr
#print axioms Obstruction.Golden.exists_word

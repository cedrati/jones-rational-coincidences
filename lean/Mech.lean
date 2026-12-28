/-
Note 56 : l'identité universelle « Cayley–Hamilton tordue ».
Pour tout mot `w` (donc tout γ ∈ SL₂(ℤ)), avec X = ρ(γ), Z = !![1, -δ; -δ, -1], N₆ = δ² + 1 :
  tr(X Z) · X w₋ = N₆ · (ρ(γ γ̄) e₁ - e₁)            (`univ_vec_word`, sur un corps)
  τ(γ) · J(γ) = N₆ · Σ(γ γ̄)                         (`univ_laurent`, dans ℤ[u, u⁻¹])
où τ(γ) = tr(ρ(γ) Z) (trace tordue quantique). Le théorème doré est le cas τ = -N₆.
Réutilise `Golden.lean` (note 54) via le dossier de la note 55.
-/
import F3
namespace Obstruction
namespace Mech
open Matrix Golden

/-- Lemme algébrique générique (anneau commutatif, `d` joue δ) : unitarité + det 1 ⇒ identité vectorielle. -/
theorem univ_vec {R : Type*} [CommRing R] (d x y z w x2 y2 z2 w2 : R) (hdet : x * w - y * z = 1)
    (hU : (!![x2, y2; z2, w2])ᵀ * !![d, 1; -1, d] * !![x, y; z, w] = !![d, 1; -1, d]) :
    ((!![x, y; z, w] * !![1, -d; -d, -1]).trace) • (!![x, y; z, w] *ᵥ ![1, -d])
      = (d ^ 2 + 1) • ((!![x, y; z, w] * (!![1, 0; 0, -1] * !![x2, y2; z2, w2] * !![1, 0; 0, -1])) *ᵥ ![1, 0]
          - ![1, 0]) := by
  have h := fun i j => congrFun (congrFun hU i) j
  have h00 := h 0 0; have h01 := h 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  ext i; fin_cases i
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.vecHead, Matrix.vecTail]
    linear_combination (-d*w*x - d*y^2 - w*y + x*y) * h00 + (d*x*y + d*x*z - x^2 + y*z) * h01
      + ((d^2 + 1)*(x*x2 - y*z2 - 1)) * hdet
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.vecHead, Matrix.vecTail]
    linear_combination (-d*w*y - d*w*z - w^2 + y*z) * h00 + (d*w*x + d*z^2 + w*z - x*z) * h01
      + ((d^2 + 1)*(-w*z2 + x2*z)) * hdet

section Field
variable {K : Type*} [Field K] (u : Kˣ)

/-- **Identité universelle, pour tous les mots** (corps). -/
theorem univ_vec_word (w : Word) :
    (((rep u w).1 * !![1, -((u : K) - (u : K)⁻¹); -((u : K) - (u : K)⁻¹), -1]).trace)
        • ((rep u w).1 *ᵥ ![1, -((u : K) - (u : K)⁻¹)])
      = (((u : K) - (u : K)⁻¹) ^ 2 + 1) • ((rep u (w * barW w)).1 *ᵥ ![1, 0] - ![1, 0]) := by
  set G := (rep u w).1 with hG
  set G2 := (rep u⁻¹ w).1 with hG2
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    have := (rep u w).2; rwa [det_fin_two] at this
  have hU := unitary u w
  rw [← hG, ← hG2, eta_fin_two G, eta_fin_two G2] at hU
  have hv := univ_vec ((u : K) - (u : K)⁻¹) (G 0 0) (G 0 1) (G 1 0) (G 1 1) (G2 0 0) (G2 0 1) (G2 1 0) (G2 1 1)
    hdet hU
  rw [← eta_fin_two G, ← eta_fin_two G2] at hv
  have e2 : (rep u (w * barW w)).1 = G * (!![1, 0; 0, -1] * G2 * !![1, 0; 0, -1]) := by
    rw [map_mul, rep_barW, Matrix.SpecialLinearGroup.coe_mul, epsH_val, ← hG, ← hG2]; rfl
  rw [e2]; exact hv

end Field

local notation "LP" => LaurentPolynomial ℤ
local notation "U" => ((uL : LP))
local notation "V" => (((uL⁻¹ : LPˣ) : LP))

/-- La trace tordue quantique `τ(w) = tr(ρ(w) Z)`. -/
noncomputable def tau (w : Word) : LP :=
  (rep uL w).1 0 0 - (rep uL w).1 0 1 * (U - V) - (rep uL w).1 1 0 * (U - V) - (rep uL w).1 1 1

/-- **Ligne du bas, dans ℤ[u,u⁻¹]** : `τ(γ) J(γ) = N₆ Σ(γ γ̄)`, pour tout mot. -/
theorem univ_laurent (w : Word) : tau w * J w = ((U - V) ^ 2 + 1) * Sig (w * barW w) := by
  have e : ((uK⁻¹ : KFˣ) : KF) = (uK : KF)⁻¹ := Units.val_inv_eq_inv_val uK
  have h := univ_vec_word uK w
  generalize w * barW w = W at h ⊢
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail] at h1
  apply alg_inj
  rw [tau, J_eq, Sig]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, rep_K, ← uK_val, ← uK_inv_val, e]
  linear_combination h1

/-- La ligne du haut aussi : `τ(γ) (A - δB) = N₆ (A(γγ̄) - 1)`. -/
theorem univ_laurent_top (w : Word) :
    tau w * ((rep uL w).1 0 0 - (rep uL w).1 0 1 * (U - V)) = ((U - V) ^ 2 + 1) * ((rep uL (w * barW w)).1 0 0 - 1) := by
  have e : ((uK⁻¹ : KFˣ) : KF) = (uK : KF)⁻¹ := Units.val_inv_eq_inv_val uK
  have h := univ_vec_word uK w
  generalize w * barW w = W at h ⊢
  have h0 := congrFun h 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail] at h0
  apply alg_inj
  rw [tau]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, rep_K, ← uK_val, ← uK_inv_val, e]
  linear_combination h0


/-! ## Famille F4 (nouvelle, note 56) : `[n, 1, x, n-1-x, 1, n] ↔ [n+1, n-1-x, 1, x, n+1]` -/
namespace F4v
open F3

/-- F4, côté Jones : `[n, 1, x, n-1-x, 1, n]`. -/
def wJ4 (n x : ℤ) : Word :=
  wS * wT ^ (-n) * wS⁻¹ * wT * wS * wT ^ (-x) * wS⁻¹ * wT ^ (n - 1 - x) * wS * wT ^ (-1 : ℤ) * wS⁻¹ *
    wT ^ n * wS * wT
/-- F4, côté dénominateur : `[n+1, n-1-x, 1, x, n+1]`. -/
def wK4 (n x : ℤ) : Word :=
  wS * wT ^ (-(n + 1)) * wS⁻¹ * wT ^ (n - 1 - x) * wS * wT ^ (-1 : ℤ) * wS⁻¹ * wT ^ x * wS * wT ^ (-(n + 1)) * wS⁻¹

section FieldF4
variable {K : Type*} [Field K] (u : Kˣ)

/-- **F4, identité vectorielle** (tous `n, x ∈ ℤ`) ; défaut identique à F1 (entrelacs torique `T(2,n+1)`). -/
theorem F4_vec (hd : (u : K) - (u : K)⁻¹ ≠ 0) (n x : ℤ) :
    (rep u (wJ4 n x)).1 *ᵥ ![1, -((u : K) - (u : K)⁻¹)] =
      ![((u : K) ^ n * ((u : K) ^ 2 - 1 + (u : K)⁻¹ ^ 2) - ((u : K) ^ n)⁻¹ * (u : K)⁻¹ ^ 2) / ((u : K) - (u : K)⁻¹), 0]
      + (u : K)⁻¹ • ((rep u (wK4 n x)).1 *ᵥ ![1, 0]) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hd2 : (u : K) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  have hd3 : -1 + (u : K) ^ 2 ≠ 0 := by intro h; apply hd2; linear_combination h
  simp only [wJ4, wK4, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, rep_Tz u hd, rep_S, rep_T, repT_val,
    repSinv_val, repS_val, ← Matrix.mulVec_mulVec]
  simp only [zpow_neg, zpow_add₀ hu, zpow_sub₀ hu, zpow_one, inv_inv, neg_sub, neg_add]
  have hX : (u : K) ^ n ≠ 0 := zpow_ne_zero _ hu
  have hY : (u : K) ^ x ≠ 0 := zpow_ne_zero _ hu
  generalize (u : K) ^ n = X at hX ⊢
  generalize (u : K) ^ x = Y at hY ⊢
  ext i; fin_cases i <;>
    simp [rT, rS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;>
    field_simp <;> ring

end FieldF4

/-- **F4 dans ℤ[u,u⁻¹]** : `J(γ_a) = u⁻¹ Σ(γ_b)`, pour tous `n, x ∈ ℤ` (mots explicites). -/
theorem F4_laurent (n x : ℤ) : J (wJ4 n x) = (((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) * Sig (wK4 n x) :=
  (JSig_of_vec _ _ _ (F4_vec uK dK n x)).1

/-! ## Famille F5 (nouvelle, note 56) : `[q, q+1, 1, q, q-1, q+2] ↔ [q, q+3, q-1, q, q+2]` -/
def wJ5 (q : ℤ) : Word :=
  wS * wT ^ (-q) * wS⁻¹ * wT ^ (q + 1) * wS * wT ^ (-1 : ℤ) * wS⁻¹ * wT ^ q * wS * wT ^ (-(q - 1)) * wS⁻¹ *
    wT ^ (q + 2) * wS * wT
def wK5 (q : ℤ) : Word :=
  wS * wT ^ (-q) * wS⁻¹ * wT ^ (q + 3) * wS * wT ^ (-(q - 1)) * wS⁻¹ * wT ^ q * wS * wT ^ (-(q + 2)) * wS⁻¹

section FieldF5
variable {K : Type*} [Field K] (u : Kˣ)
theorem F5_vec (hd : (u : K) - (u : K)⁻¹ ≠ 0) (q : ℤ) :
    (rep u (wJ5 q)).1 *ᵥ ![1, -((u : K) - (u : K)⁻¹)] =
      ![-(((u : K) ^ q * ((u : K) ^ 2 - 1 + (u : K)⁻¹ ^ 2) - ((u : K) ^ q)⁻¹ * (u : K)⁻¹ ^ 2) / ((u : K) - (u : K)⁻¹)), 0]
      + (u : K)⁻¹ • ((rep u (wK5 q)).1 *ᵥ ![1, 0]) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hd2 : (u : K) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  have hd3 : -1 + (u : K) ^ 2 ≠ 0 := by intro h; apply hd2; linear_combination h
  simp only [wJ5, wK5, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, rep_Tz u hd, rep_S, rep_T, repT_val,
    repSinv_val, repS_val, ← Matrix.mulVec_mulVec]
  simp only [zpow_neg, zpow_add₀ hu, zpow_sub₀ hu, zpow_one, inv_inv, neg_sub, neg_add]
  have hX : (u : K) ^ q ≠ 0 := zpow_ne_zero _ hu
  generalize (u : K) ^ q = X at hX ⊢
  ext i; fin_cases i <;>
    simp [rT, rS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;>
    field_simp <;> ring
end FieldF5

theorem F5_laurent (q : ℤ) : J (wJ5 q) = (((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) * Sig (wK5 q) :=
  (JSig_of_vec _ _ _ (F5_vec uK dK q)).1

/-! ## Matrices entières et énoncés pour des mots quelconques (F4, F5) -/

theorem m_wJ4 (n x : ℤ) : (m (wJ4 n x)).1 =
    !![n^2*x + n^2 - n*x^2 + 2*n - x^2 - 2*x, n^2*x + n^2 - n*x^2 - n*x + n - x - 1;
      n^3*x + n^3 - n^2*x^2 + n^2*x + 2*n^2 - 2*n*x^2 - n*x + n - x^2 - x + 1, n^3*x + n^3 - n^2*x^2 + n^2 - n*x^2 - n*x - x] := by
  simp only [wJ4, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wK4 (n x : ℤ) : (m (wK4 n x)).1 =
    !![n^2*x + n^2 - n*x^2 + n - x^2 - 2*x - 1, n*x + n - x^2 - x - 1;
      n^3*x + n^3 - n^2*x^2 + n^2*x + 2*n^2 - 2*n*x^2 - n*x + n - x^2 - x + 1, n^2*x + n^2 - n*x^2 - x^2] := by
  simp only [wK4, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wJ5 (q : ℤ) : (m (wJ5 q)).1 =
    !![q^4 + 4*q^3 + 4*q^2 + 2*q + 3, q^4 + 3*q^3 + 2*q^2 + 3*q + 2;
      q^5 + 4*q^4 + 5*q^3 + 4*q^2 + 4*q + 1, q^5 + 3*q^4 + 3*q^3 + 4*q^2 + 3*q + 1] := by
  simp only [wJ5, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wK5 (q : ℤ) : (m (wK5 q)).1 =
    !![q^4 + 4*q^3 + 4*q^2 + 3*q + 4, q^3 + 2*q^2 - q + 3;
      q^5 + 4*q^4 + 5*q^3 + 4*q^2 + 4*q + 1, q^4 + 2*q^3 + 2*q + 1] := by
  simp only [wK5, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **F4** (`0 ≤ x ≤ n - 1`, `s ≥ 2`), pour tous mots de matrices normalisées. `x = n - 1` redonne F1. -/
theorem F4_main (n x : ℤ) (hx : 0 ≤ x) (hn : x ≤ n - 1) (w w' : Word)
    (hw : (m w).1 0 0 = n^2*x + n^2 - n*x^2 + 2*n - x^2 - 2*x ∧ (m w).1 1 0 = n^3*x + n^3 - n^2*x^2 + n^2*x + 2*n^2 - 2*n*x^2 - n*x + n - x^2 - x + 1 ∧
      0 < (m w).1 1 1 ∧ (m w).1 1 1 < n^3*x + n^3 - n^2*x^2 + n^2*x + 2*n^2 - 2*n*x^2 - n*x + n - x^2 - x + 1)
    (hw' : (m w').1 0 0 = n^2*x + n^2 - n*x^2 + n - x^2 - 2*x - 1 ∧ (m w').1 1 0 = n^3*x + n^3 - n^2*x^2 + n^2*x + 2*n^2 - 2*n*x^2 - n*x + n - x^2 - x + 1 ∧
      0 < (m w').1 1 1 ∧ (m w').1 1 1 < n^3*x + n^3 - n^2*x^2 + n^2*x + 2*n^2 - 2*n*x^2 - n*x + n - x^2 - x + 1) :
    J w = (((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) * Sig w' := by
  have hJ := m_wJ4 n x
  have hK := m_wK4 n x
  obtain ⟨y, hy⟩ : ∃ y, y = n - 1 - x := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by omega
  obtain rfl : n = x + y + 1 := by omega
  have hs : 2 ≤ (x + y + 1)^3*x + (x + y + 1)^3 - (x + y + 1)^2*x^2 + (x + y + 1)^2*x + 2*(x + y + 1)^2 - 2*(x + y + 1)*x^2 - (x + y + 1)*x + (x + y + 1) - x^2 - x + 1 := by
    have h : 0 ≤ x^3*y + x^3 + 2*x^2*y^2 + 7*x^2*y + 5*x^2 + x*y^3 + 7*x*y^2 + 14*x*y + 8*x + y^3 + 5*y^2 + 8*y + 3 := by positivity
    linarith
  have e1 : m w = m (wJ4 (x + y + 1) x) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw.1, hJ]; simp) hw.2.1 (by rw [hJ]; simp) hw.2.2.1 hw.2.2.2
    · have h : 0 < x^3*y + x^3 + 2*x^2*y^2 + 6*x^2*y + 4*x^2 + x*y^3 + 6*x*y^2 + 10*x*y + 4*x + y^3 + 4*y^2 + 5*y + 2 := by positivity
      rw [hJ]; simp; linarith
    · have h : 0 < x^2*y + x^2 + x*y^2 + 4*x*y + 4*x + y^2 + 3*y + 3 := by positivity
      rw [hJ]; simp; linarith
  have e2 : m w' = m (wK4 (x + y + 1) x) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw'.1, hK]; simp) hw'.2.1 (by rw [hK]; simp) hw'.2.2.1 hw'.2.2.2
    · have h : 0 < x^2*y + x^2 + x*y^2 + 4*x*y + 3*x + y^2 + 2*y + 1 := by positivity
      rw [hK]; simp; linarith
    · have h : 0 < x^3*y + x^3 + 2*x^2*y^2 + 6*x^2*y + 4*x^2 + x*y^3 + 6*x*y^2 + 10*x*y + 5*x + y^3 + 4*y^2 + 6*y + 4 := by positivity
      rw [hK]; simp; linarith
  rw [J_congr _ _ e1, Sig_congr _ _ e2]
  exact F4_laurent _ x

/-- **F5** (`q ≥ 2`), pour tous mots de matrices normalisées. -/
theorem F5_main (q : ℤ) (hq : 2 ≤ q) (w w' : Word)
    (hw : (m w).1 0 0 = q^4 + 4*q^3 + 4*q^2 + 2*q + 3 ∧ (m w).1 1 0 = q^5 + 4*q^4 + 5*q^3 + 4*q^2 + 4*q + 1 ∧
      0 < (m w).1 1 1 ∧ (m w).1 1 1 < q^5 + 4*q^4 + 5*q^3 + 4*q^2 + 4*q + 1)
    (hw' : (m w').1 0 0 = q^4 + 4*q^3 + 4*q^2 + 3*q + 4 ∧ (m w').1 1 0 = q^5 + 4*q^4 + 5*q^3 + 4*q^2 + 4*q + 1 ∧
      0 < (m w').1 1 1 ∧ (m w').1 1 1 < q^5 + 4*q^4 + 5*q^3 + 4*q^2 + 4*q + 1) :
    J w = (((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) * Sig w' := by
  have hJ := m_wJ5 q
  have hK := m_wK5 q
  obtain ⟨y, hy⟩ : ∃ y, y = q - 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by omega
  obtain rfl : q = y + 2 := by omega
  have hs : 2 ≤ (y + 2)^5 + 4*(y + 2)^4 + 5*(y + 2)^3 + 4*(y + 2)^2 + 4*(y + 2) + 1 := by
    have h : 0 ≤ y^5 + 14*y^4 + 77*y^3 + 210*y^2 + 288*y + 159 := by positivity
    linarith
  have e1 : m w = m (wJ5 (y + 2)) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw.1, hJ]; simp) hw.2.1 (by rw [hJ]; simp) hw.2.2.1 hw.2.2.2
    · have h : 0 < y^5 + 13*y^4 + 67*y^3 + 174*y^2 + 231*y + 127 := by positivity
      rw [hJ]; simp; linarith
    · have h : 0 < y^4 + 10*y^3 + 36*y^2 + 57*y + 34 := by positivity
      rw [hJ]; simp; linarith
  have e2 : m w' = m (wK5 (y + 2)) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw'.1, hK]; simp) hw'.2.1 (by rw [hK]; simp) hw'.2.2.1 hw'.2.2.2
    · have h : 0 < y^4 + 10*y^3 + 36*y^2 + 58*y + 37 := by positivity
      rw [hK]; simp; linarith
    · have h : 0 < y^5 + 13*y^4 + 67*y^3 + 174*y^2 + 230*y + 124 := by positivity
      rw [hK]; simp; linarith
  rw [J_congr _ _ e1, Sig_congr _ _ e2]
  exact F5_laurent _

end F4v

end Mech
end Obstruction

#print axioms Obstruction.Mech.univ_laurent
#print axioms Obstruction.Mech.univ_laurent_top
#print axioms Obstruction.Mech.univ_vec_word
#print axioms Obstruction.Mech.F4v.F4_laurent
#print axioms Obstruction.Mech.F4v.F5_laurent
#print axioms Obstruction.Mech.F4v.F4_main
#print axioms Obstruction.Mech.F4v.F5_main

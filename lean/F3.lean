/-
Famille F3 (note 55) : le polynôme de Jones du nœud rationnel `s/a`, `s/a = [p, k, 1, k+p-1, 1, p-1]`,
est exactement `u⁻¹ · Σ(γ_b)`, `s/b = [p, k+p+1, k, 1, p-1]`, `b = a + p`, pour tous `p ≥ 2`, `k ≥ 1`.
  s = p²(k+1)(k+p+1) - 1,   a = (k+p+1)(p(k+1) - 1),   b = (k+1)(p(k+p+1) - 1).
Plus fort (identité vectorielle, valable pour tous `p, k ∈ ℤ` et les mots explicites) :
  ρ(γ_a) (1, -δ)ᵀ = λ_p e₁ + u⁻¹ ρ(γ_b) e₁,   λ_p = -(uᵖ + u⁻² [p-1]),
`λ_p` étant (à unité près) le Jones de l'entrelacs torique T(2,p).
Mêmes énoncés pour F1 et F2 (note 50). Réutilise `Golden.lean` (note 54).
-/
import Golden
namespace Obstruction
namespace F3
open Matrix Golden

section Field
variable {K : Type*} [Field K] (u : Kˣ)

/-- `ρ(Tⁿ) = (uⁿ, [n]; 0, u⁻ⁿ)` avec `[n] = (uⁿ - u⁻ⁿ)/(u - u⁻¹)`. -/
theorem rep_Tz (hd : (u : K) - (u : K)⁻¹ ≠ 0) (n : ℤ) :
    (rep u (wT ^ n)).1 = !![(u : K) ^ n, ((u : K) ^ n - (u : K) ^ (-n)) / ((u : K) - (u : K)⁻¹); 0, (u : K) ^ (-n)] := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hd2 : (u : K) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  have hd3 : -1 + (u : K) ^ 2 ≠ 0 := by intro h; apply hd2; linear_combination h
  induction n using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, rep_T, repT_val]
    have e1 : (u : K) ^ ((n : ℤ) + 1) = (u : K) ^ (n : ℤ) * u := zpow_add_one₀ hu _
    have e2 : (u : K) ^ (-((n : ℤ) + 1)) = (u : K) ^ (-(n : ℤ)) * (u : K)⁻¹ := by
      rw [neg_add, zpow_add₀ hu, zpow_neg_one]
    have e3 : (u : K) ^ (-(n : ℤ)) = ((u : K) ^ (n : ℤ))⁻¹ := zpow_neg _ _
    rw [e1, e2, e3]
    have hx : (u : K) ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ hu
    ext i j; fin_cases i <;> fin_cases j <;> simp [rT, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; ring
  | pred n ih =>
    have ew : wT ^ (-(n : ℤ) - 1) = wT ^ (-(n : ℤ)) * wT⁻¹ := by rw [zpow_sub_one]
    rw [ew, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, map_inv, Matrix.SpecialLinearGroup.coe_inv, rep_T, repT_val]
    have e1 : (u : K) ^ (-(n : ℤ) - 1) = (u : K) ^ (-(n : ℤ)) * (u : K)⁻¹ := by
      rw [zpow_sub₀ hu, zpow_one, div_eq_mul_inv]
    have e2 : (u : K) ^ (-(-(n : ℤ) - 1)) = (u : K) ^ (n : ℤ) * u := by
      rw [neg_sub, sub_neg_eq_add, add_comm, zpow_add_one₀ hu]
    have e3 : (u : K) ^ (-(n : ℤ)) = ((u : K) ^ (n : ℤ))⁻¹ := zpow_neg _ _
    have e4 : (u : K) ^ (-(-(n : ℤ))) = (u : K) ^ (n : ℤ) := by rw [neg_neg]
    rw [e1, e2, e4, e3]
    have hx : (u : K) ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ hu
    ext i j; fin_cases i <;> fin_cases j <;> simp [rT, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
    · field_simp; ring

theorem repSinv_val : ((repS : Matrix.SpecialLinearGroup (Fin 2) K)⁻¹).1 = !![0, 1; -1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; simp [repS, adjugate_fin_two]

end Field

/-- Le mot de `γ_a`, fraction continue `[p, k, 1, k+p-1, 1, p-1]` (côté Jones). -/
def wJ (p k : ℤ) : Word :=
  wS * wT ^ (-p) * wS⁻¹ * wT ^ k * wS * wT ^ (-1 : ℤ) * wS⁻¹ * wT ^ (k + p - 1) * wS * wT ^ (-1 : ℤ) * wS⁻¹ *
    wT ^ (p - 1) * wS * wT
/-- Le mot de `γ_b`, fraction continue `[p, k+p+1, k, 1, p-1]` (côté dénominateur). -/
def wK (p k : ℤ) : Word :=
  wS * wT ^ (-p) * wS⁻¹ * wT ^ (k + p + 1) * wS * wT ^ (-k) * wS⁻¹ * wT * wS * wT ^ (-(p - 1)) * wS⁻¹

section Field2
variable {K : Type*} [Field K] (u : Kˣ)

theorem F3_vec (hd : (u : K) - (u : K)⁻¹ ≠ 0) (p k : ℤ) :
    (rep u (wJ p k)).1 *ᵥ ![1, -((u : K) - (u : K)⁻¹)] =
      ![-((u : K) ^ p + (u : K)⁻¹ ^ 2 * (((u : K) ^ (p - 1) - (u : K) ^ (-(p - 1))) / ((u : K) - (u : K)⁻¹))), 0]
      + (u : K)⁻¹ • ((rep u (wK p k)).1 *ᵥ ![1, 0]) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hd2 : (u : K) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  have hd3 : -1 + (u : K) ^ 2 ≠ 0 := by intro h; apply hd2; linear_combination h
  simp only [wJ, wK, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, rep_Tz u hd, rep_S, rep_T, repT_val,
    repSinv_val, repS_val, ← Matrix.mulVec_mulVec]
  simp only [zpow_neg, zpow_add₀ hu, zpow_sub₀ hu, zpow_one, inv_inv, neg_sub]
  have hX : (u : K) ^ p ≠ 0 := zpow_ne_zero _ hu
  have hY : (u : K) ^ k ≠ 0 := zpow_ne_zero _ hu
  generalize (u : K) ^ p = X at hX ⊢
  generalize (u : K) ^ k = Y at hY ⊢
  ext i; fin_cases i <;>
    simp [rT, rS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;>
    field_simp <;> ring


/-! ## F1 et F2 : mêmes énoncés vectoriels -/

/-- F1, côté Jones : `[n, 1, n, n]`. -/
def wJ1 (n : ℤ) : Word := wS * wT ^ (-n) * wS⁻¹ * wT * wS * wT ^ (-n) * wS⁻¹ * wT ^ n * wS * wT
/-- F1, côté dénominateur : `[n+2, n-1, n+1]`. -/
def wK1 (n : ℤ) : Word := wS * wT ^ (-(n + 2)) * wS⁻¹ * wT ^ (n - 1) * wS * wT ^ (-(n + 1)) * wS⁻¹
/-- F2, côté Jones : `[n, n-2, 1, n-2]`. -/
def wJ2 (n : ℤ) : Word := wS * wT ^ (-n) * wS⁻¹ * wT ^ (n - 2) * wS * wT ^ (-1 : ℤ) * wS⁻¹ * wT ^ (n - 2) * wS * wT
/-- F2, côté dénominateur : `[n-1, n+1, n-2]`. -/
def wK2 (n : ℤ) : Word := wS * wT ^ (-(n - 1)) * wS⁻¹ * wT ^ (n + 1) * wS * wT ^ (-(n - 2)) * wS⁻¹

theorem F1_vec (hd : (u : K) - (u : K)⁻¹ ≠ 0) (n : ℤ) :
    (rep u (wJ1 n)).1 *ᵥ ![1, -((u : K) - (u : K)⁻¹)] =
      ![((u : K) ^ n * ((u : K) ^ 2 - 1 + (u : K)⁻¹ ^ 2) - ((u : K) ^ n)⁻¹ * (u : K)⁻¹ ^ 2) / ((u : K) - (u : K)⁻¹), 0]
      + (u : K)⁻¹ • ((rep u (wK1 n)).1 *ᵥ ![1, 0]) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hd2 : (u : K) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  have hd3 : -1 + (u : K) ^ 2 ≠ 0 := by intro h; apply hd2; linear_combination h
  simp only [wJ1, wK1, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, rep_Tz u hd, rep_S, rep_T, repT_val,
    repSinv_val, repS_val, ← Matrix.mulVec_mulVec]
  simp only [zpow_neg, zpow_add₀ hu, zpow_sub₀ hu, inv_inv, neg_sub, neg_add, zpow_ofNat]
  have hX : (u : K) ^ n ≠ 0 := zpow_ne_zero _ hu
  generalize (u : K) ^ n = X at hX ⊢
  ext i; fin_cases i <;>
    simp [rT, rS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;>
    field_simp <;> ring

theorem F2_vec (hd : (u : K) - (u : K)⁻¹ ≠ 0) (n : ℤ) :
    (rep u (wJ2 n)).1 *ᵥ ![1, -((u : K) - (u : K)⁻¹)] =
      ![-((u : K) ^ n * ((u : K) ^ 2 - 1 + (u : K)⁻¹ ^ 2) * (u : K)⁻¹ ^ 2 - ((u : K) ^ n)⁻¹) / ((u : K) - (u : K)⁻¹), 0]
      + (u : K)⁻¹ • ((rep u (wK2 n)).1 *ᵥ ![1, 0]) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hd2 : (u : K) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  have hd3 : -1 + (u : K) ^ 2 ≠ 0 := by intro h; apply hd2; linear_combination h
  simp only [wJ2, wK2, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, rep_Tz u hd, rep_S, rep_T, repT_val,
    repSinv_val, repS_val, ← Matrix.mulVec_mulVec]
  simp only [zpow_neg, zpow_add₀ hu, zpow_sub₀ hu, inv_inv, neg_sub, neg_add, zpow_ofNat]
  have hX : (u : K) ^ n ≠ 0 := zpow_ne_zero _ hu
  generalize (u : K) ^ n = X at hX ⊢
  ext i; fin_cases i <;>
    simp [rT, rS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;>
    field_simp <;> ring

end Field2

/-! ## Passage à `ℤ[u, u⁻¹]` -/

local notation "LP" => LaurentPolynomial ℤ
local notation "U" => ((uL : LP))
local notation "V" => (((uL⁻¹ : LPˣ) : LP))

theorem dK : (uK : KF) - (uK : KF)⁻¹ ≠ 0 := by
  intro h
  apply uL_ne
  apply alg_inj
  rw [map_sub, map_zero, ← uK_val, ← uK_inv_val, Units.val_inv_eq_inv_val]; exact h

theorem algT (n : ℤ) : algebraMap LP KF (LaurentPolynomial.T n) = (uK : KF) ^ n := by
  rw [← uL_zpow, ← Units.val_zpow_eq_zpow_val, uK, ← map_zpow]; rfl

/-- Du vecteur (corps des fractions) à `J` et `Σ` (Laurent). -/
theorem JSig_of_vec (w w' : Word) (l : KF)
    (h : (rep uK w).1 *ᵥ ![1, -((uK : KF) - (uK : KF)⁻¹)] = ![l, 0] + (uK : KF)⁻¹ • ((rep uK w').1 *ᵥ ![1, 0])) :
    J w = V * Sig w' ∧
      algebraMap LP KF ((rep uL w).1 0 0 + (rep uL w).1 0 1 * (V - U) - V * (rep uL w').1 0 0) = l := by
  have e : ((uK⁻¹ : KFˣ) : KF) = (uK : KF)⁻¹ := Units.val_inv_eq_inv_val uK
  have h1 := congrFun h 1
  have h0 := congrFun h 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h0
  constructor
  · apply alg_inj
    rw [J_eq, map_add, map_mul, map_sub, map_mul, rep_K, rep_K, Sig, rep_K, ← uK_val, ← uK_inv_val, e]
    linear_combination h1
  · simp only [map_sub, map_add, map_mul]
    rw [rep_K, rep_K, rep_K, ← uK_val, ← uK_inv_val, e]
    linear_combination h0

/-- **F3, forme Laurent** (tous `p, k ∈ ℤ`, mots explicites) : `J(γ_a) = u⁻¹ Σ(γ_b)`, et la ligne du haut
`(u - u⁻¹)(A - δB - u⁻¹A') = -(u^(p+1) - u^(p-1) + u^(p-3) - u^(-p-1))`. -/
theorem F3_laurent (p k : ℤ) :
    J (wJ p k) = V * Sig (wK p k) ∧
    (U - V) * ((rep uL (wJ p k)).1 0 0 + (rep uL (wJ p k)).1 0 1 * (V - U) - V * (rep uL (wK p k)).1 0 0) =
      -(LaurentPolynomial.T (p + 1) - LaurentPolynomial.T (p - 1) + LaurentPolynomial.T (p - 3)
        - LaurentPolynomial.T (-p - 1)) := by
  obtain ⟨h1, h2⟩ := JSig_of_vec (wJ p k) (wK p k) _ (F3_vec uK dK p k)
  refine ⟨h1, ?_⟩
  apply alg_inj
  have hu : (uK : KF) ≠ 0 := uK.ne_zero
  have hd := dK
  have hd2 : (uK : KF) ^ 2 - 1 ≠ 0 := by
    intro h; apply hd; field_simp; linear_combination h
  have hd3 : -1 + (uK : KF) ^ 2 ≠ 0 := by intro h; apply hd2; linear_combination h
  rw [map_mul, h2]
  simp only [map_neg, map_sub, map_add, algT]
  rw [← uK_val, ← uK_inv_val, Units.val_inv_eq_inv_val]
  simp only [zpow_neg, zpow_add₀ hu, zpow_sub₀ hu, zpow_one, neg_sub]
  have hX : (uK : KF) ^ p ≠ 0 := zpow_ne_zero _ hu
  generalize (uK : KF) ^ p = X at hX ⊢
  field_simp; ring

theorem F1_laurent (n : ℤ) : J (wJ1 n) = V * Sig (wK1 n) := (JSig_of_vec _ _ _ (F1_vec uK dK n)).1
theorem F2_laurent (n : ℤ) : J (wJ2 n) = V * Sig (wK2 n) := (JSig_of_vec _ _ _ (F2_vec uK dK n)).1

/-! ## Les matrices entières -/

theorem mTz_val (n : ℤ) : (m (wT ^ n)).1 = !![1, n; 0, 1] := by
  obtain ⟨a, b, c, d⟩ := matT_zpow n
  rw [m_Tz]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d]

theorem mSinv_val : (m wS⁻¹).1 = !![0, 1; -1, 0] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, m_S]; simp [matS, adjugate_fin_two]

theorem mT_val : (m wT).1 = !![1, 1; 0, 1] := by rw [m_T]; rfl
theorem mS_val : (m wS).1 = !![0, -1; 1, 0] := by rw [m_S]; rfl

theorem m_wJ (p k : ℤ) : (m (wJ p k)).1 =
    !![k^2*p + k*p^2 + 2*k*p - k + p^2 - 1, k^2*p - k^2 + k*p^2 + k*p - 3*k + p^2 - p - 1;
       k^2*p^2 + k*p^3 + 2*k*p^2 + p^3 + p^2 - 1, k^2*p^2 - k^2*p + k*p^3 + k*p^2 - 2*k*p - k + p^3 - p - 2] := by
  simp only [wJ, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wK (p k : ℤ) : (m (wK p k)).1 =
    !![k^2*p + k*p^2 + 2*k*p - k + p^2 + p - 1, k^2 + k*p + 2*k + p + 2;
       k^2*p^2 + k*p^3 + 2*k*p^2 + p^3 + p^2 - 1, k^2*p + k*p^2 + 2*k*p + k + p^2 + 2*p + 1] := by
  simp only [wK, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wJ1 (n : ℤ) : (m (wJ1 n)).1 = !![n^2 + n + 1, n^2; n^3 + 2*n^2 + n + 1, n^3 + n^2 - n + 1] := by
  simp only [wJ1, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wK1 (n : ℤ) : (m (wK1 n)).1 = !![n^2, n - 1; n^3 + 2*n^2 + n + 1, n^2 + n - 1] := by
  simp only [wK1, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wJ2 (n : ℤ) : (m (wJ2 n)).1 = !![n^2 - 2*n, n^2 - 3*n + 1; n^3 - 2*n^2 + n - 1, n^3 - 3*n^2 + 2*n - 2] := by
  simp only [wJ2, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mT_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m_wK2 (n : ℤ) : (m (wK2 n)).1 = !![n^2 - n - 1, n + 1; n^3 - 2*n^2 + n - 1, n^2] := by
  simp only [wK2, map_mul, Matrix.SpecialLinearGroup.coe_mul, mTz_val, mSinv_val, mS_val]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ## Normalisation : n'importe quels mots de matrices `γ_a`, `γ_b` normalisées -/

/-- Deux matrices de `SL₂(ℤ)` de même première colonne `(a, s)`, `s ≥ 2`, et de coins inférieurs droits
dans `]0, s[`, sont égales. -/
theorem SLZ_eq_of_col (X Y : SLZ) (s : ℤ) (hs : 2 ≤ s) (h0 : X.1 0 0 = Y.1 0 0) (h1 : X.1 1 0 = s)
    (h1' : Y.1 1 0 = s) (hx0 : 0 < X.1 1 1) (hx1 : X.1 1 1 < s) (hy0 : 0 < Y.1 1 1) (hy1 : Y.1 1 1 < s) : X = Y := by
  have dX := det_e X
  have dY := det_e Y
  rw [h1] at dX; rw [h1', ← h0] at dY
  have hco : IsCoprime s (X.1 0 0) := ⟨-X.1 0 1, X.1 1 1, by linear_combination dX⟩
  have hdv : s ∣ (X.1 1 1 - Y.1 1 1) * X.1 0 0 := ⟨X.1 0 1 - Y.1 0 1, by linear_combination dX - dY⟩
  have hz := zero_of_dvd_lt s _ (by omega) (hco.dvd_of_dvd_mul_right hdv) (by omega) (by omega)
  have hd : X.1 1 1 = Y.1 1 1 := by omega
  have hb : X.1 0 1 = Y.1 0 1 := by
    have : s * (X.1 0 1 - Y.1 0 1) = 0 := by rw [hd] at dX; linear_combination -dX + dY
    rcases mul_eq_zero.mp this with h | h
    · omega
    · omega
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
  · exact h0
  · exact hb
  · simp [h1, h1']
  · exact hd

/-- **Théorème F3.** Soient `p ≥ 2`, `k ≥ 1`, `s = p²(k+1)(k+p+1) - 1`, `a = (k+p+1)(p(k+1) - 1)` et
`b = a + p = (k+1)(p(k+p+1) - 1)`. Pour tous mots `w`, `w'` de matrices `γ_a = (a, *; s, a*)` et
`γ_b = (b, *; s, b*)` (inverses normalisés dans `]0, s[`), `J(w) = u⁻¹ Σ(w')` exactement. -/
theorem F3_main (p k : ℤ) (hp : 2 ≤ p) (hk : 1 ≤ k) (w w' : Word)
    (hw : (m w).1 0 0 = (k + p + 1) * (p * (k + 1) - 1) ∧ (m w).1 1 0 = p ^ 2 * (k + 1) * (k + p + 1) - 1 ∧
      0 < (m w).1 1 1 ∧ (m w).1 1 1 < p ^ 2 * (k + 1) * (k + p + 1) - 1)
    (hw' : (m w').1 0 0 = (k + 1) * (p * (k + p + 1) - 1) ∧ (m w').1 1 0 = p ^ 2 * (k + 1) * (k + p + 1) - 1 ∧
      0 < (m w').1 1 1 ∧ (m w').1 1 1 < p ^ 2 * (k + 1) * (k + p + 1) - 1) :
    J w = V * Sig w' := by
  have hJ := m_wJ p k
  have hK := m_wK p k
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := by omega
  have hs : 2 ≤ p ^ 2 * (k + 1) * (k + p + 1) - 1 := by nlinarith [mul_pos hp0 hk0, mul_pos (mul_pos hp0 hp0) hk0]
  have e1 : m w = m (wJ p k) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw.1, hJ]; simp; ring) hw.2.1 (by rw [hJ]; simp; ring) hw.2.2.1 hw.2.2.2
    · rw [hJ]; simp; nlinarith [mul_pos hp0 hk0, mul_pos (mul_pos hp0 hp0) hk0, mul_pos (mul_pos hp0 hk0) hk0,
        mul_pos (mul_pos hp0 hp0) hp0, mul_pos (mul_pos (mul_pos hp0 hp0) hk0) hk0,
        mul_pos (mul_pos (mul_pos hp0 hp0) hp0) hk0, mul_nonneg (mul_nonneg hk0.le hk0.le) (by omega : (0:ℤ) ≤ p - 2)]
    · rw [hJ]; simp; nlinarith [mul_pos hp0 hk0, mul_pos (mul_pos hp0 hp0) hk0, mul_pos (mul_pos hp0 hk0) hk0]
  have e2 : m w' = m (wK p k) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw'.1, hK]; simp; ring) hw'.2.1 (by rw [hK]; simp; ring) hw'.2.2.1 hw'.2.2.2
    · rw [hK]; simp; nlinarith [mul_pos hp0 hk0, mul_pos (mul_pos hp0 hp0) hk0, mul_pos (mul_pos hp0 hk0) hk0]
    · rw [hK]; simp; nlinarith [mul_pos hp0 hk0, mul_pos (mul_pos hp0 hp0) hk0, mul_pos (mul_pos hp0 hk0) hk0,
        mul_pos (mul_pos hp0 hp0) hp0, mul_pos (mul_pos (mul_pos hp0 hp0) hk0) hk0,
        mul_pos (mul_pos (mul_pos hp0 hp0) hp0) hk0, mul_pos (mul_pos hp0 hk0) hp0]
  rw [J_congr _ _ e1, Sig_congr _ _ e2]
  exact (F3_laurent p k).1


/-- **F1** (`n ≥ 2`) : `s = n³+2n²+n+1`, `a = n²+n+1`, `b = n²`. -/
theorem F1_main (n : ℤ) (hn : 2 ≤ n) (w w' : Word)
    (hw : (m w).1 0 0 = n ^ 2 + n + 1 ∧ (m w).1 1 0 = n ^ 3 + 2 * n ^ 2 + n + 1 ∧
      0 < (m w).1 1 1 ∧ (m w).1 1 1 < n ^ 3 + 2 * n ^ 2 + n + 1)
    (hw' : (m w').1 0 0 = n ^ 2 ∧ (m w').1 1 0 = n ^ 3 + 2 * n ^ 2 + n + 1 ∧
      0 < (m w').1 1 1 ∧ (m w').1 1 1 < n ^ 3 + 2 * n ^ 2 + n + 1) :
    J w = V * Sig w' := by
  have hJ := m_wJ1 n
  have hK := m_wK1 n
  have h0 : 0 < n := by omega
  have hs : 2 ≤ n ^ 3 + 2 * n ^ 2 + n + 1 := by nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  have e1 : m w = m (wJ1 n) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw.1, hJ]; simp) hw.2.1 (by rw [hJ]; simp) hw.2.2.1 hw.2.2.2
    · rw [hJ]; simp; nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
    · rw [hJ]; simp; nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  have e2 : m w' = m (wK1 n) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw'.1, hK]; simp) hw'.2.1 (by rw [hK]; simp) hw'.2.2.1 hw'.2.2.2
    · rw [hK]; simp; nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
    · rw [hK]; simp; nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  rw [J_congr _ _ e1, Sig_congr _ _ e2]
  exact F1_laurent n

/-- **F2** (`n ≥ 3`) : `s = n³-2n²+n-1`, `a = n²-2n`, `b = n²-n-1`. -/
theorem F2_main (n : ℤ) (hn : 3 ≤ n) (w w' : Word)
    (hw : (m w).1 0 0 = n ^ 2 - 2 * n ∧ (m w).1 1 0 = n ^ 3 - 2 * n ^ 2 + n - 1 ∧
      0 < (m w).1 1 1 ∧ (m w).1 1 1 < n ^ 3 - 2 * n ^ 2 + n - 1)
    (hw' : (m w').1 0 0 = n ^ 2 - n - 1 ∧ (m w').1 1 0 = n ^ 3 - 2 * n ^ 2 + n - 1 ∧
      0 < (m w').1 1 1 ∧ (m w').1 1 1 < n ^ 3 - 2 * n ^ 2 + n - 1) :
    J w = V * Sig w' := by
  have hJ := m_wJ2 n
  have hK := m_wK2 n
  have h0 : 0 ≤ n - 3 := by omega
  have h1 : 0 < n := by omega
  have hs : 2 ≤ n ^ 3 - 2 * n ^ 2 + n - 1 := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_pos h1 h1]
  have e1 : m w = m (wJ2 n) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw.1, hJ]; simp) hw.2.1 (by rw [hJ]; simp) hw.2.2.1 hw.2.2.2
    · rw [hJ]; simp; nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_pos h1 h1]
    · rw [hJ]; simp; nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_pos h1 h1]
  have e2 : m w' = m (wK2 n) := by
    apply SLZ_eq_of_col _ _ _ hs (by rw [hw'.1, hK]; simp) hw'.2.1 (by rw [hK]; simp) hw'.2.2.1 hw'.2.2.2
    · rw [hK]; simp; nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_pos h1 h1]
    · rw [hK]; simp; nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_pos h1 h1]
  rw [J_congr _ _ e1, Sig_congr _ _ e2]
  exact F2_laurent n

/-- Exemple : `p = 3`, `k = 1` : `s = 89`, `a = 25`, `b = 28` (cas non doré). -/
example : J (wJ 3 1) = V * Sig (wK 3 1) := (F3_laurent 3 1).1
example : (m (wJ 3 1)).1 = !![25, 16; 89, 57] := by rw [m_wJ]; norm_num
example : (m (wK 3 1)).1 = !![28, 11; 89, 35] := by rw [m_wK]; norm_num

end F3
end Obstruction

#print axioms Obstruction.F3.rep_Tz
#print axioms Obstruction.F3.F3_vec
#print axioms Obstruction.F3.F1_vec
#print axioms Obstruction.F3.F2_vec
#print axioms Obstruction.F3.F3_laurent
#print axioms Obstruction.F3.F1_laurent
#print axioms Obstruction.F3.F2_laurent
#print axioms Obstruction.F3.m_wJ
#print axioms Obstruction.F3.m_wK
#print axioms Obstruction.F3.m_wJ1
#print axioms Obstruction.F3.m_wK1
#print axioms Obstruction.F3.m_wJ2
#print axioms Obstruction.F3.m_wK2
#print axioms Obstruction.F3.F3_main
#print axioms Obstruction.F3.F1_main
#print axioms Obstruction.F3.F2_main
#print axioms Obstruction.F3.SLZ_eq_of_col

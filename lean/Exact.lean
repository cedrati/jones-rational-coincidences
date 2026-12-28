import Published
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
/-! Exact value of the slope `S'(1)` of the published denominator `S_{a/s}`:
for `0 < a < s` coprime, `N = natDegree S_{a/s}` and `a* ∈ [1, s-1]` the inverse of `a` mod `s`,
`2 S'(1) = N s + a* - a`.  Consequence: equal denominators give `a* - a = b* - b` in `ℤ`. -/
open Polynomial Matrix
namespace QRat

/-- `Good` with the exponent `l` made explicit. -/
def GoodL (l : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ[X]) : Prop :=
    2 * dv (A 0 0) = l * ev (A 0 0) + ev (A 0 1) + ev (A 1 0) ∧
    2 * dv (A 0 1) = l * ev (A 0 1) - ev (A 0 0) - ev (A 0 1) + ev (A 1 1) ∧
    2 * dv (A 1 0) = l * ev (A 1 0) + ev (A 1 0) + ev (A 1 1) - ev (A 0 0) ∧
    2 * dv (A 1 1) = l * ev (A 1 1) - ev (A 1 0) - ev (A 0 1) ∧
    ev (A 0 0) * ev (A 1 1) - ev (A 0 1) * ev (A 1 0) = 1

lemma goodL_one : GoodL 0 1 := by simp [GoodL, ev, dv]

lemma goodL_B (k : ℕ) : GoodL k (B k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := dv_qint k
    have h := ev_qint (k+1)
    simp only [B, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [this, h]; simp [ev]; ring
  · have h := ev_qint (k+1)
    simp only [B, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    have h2 : dv (-X ^ k : ℤ[X]) = -k := by simp [dv, derivative_X_pow]
    rw [h, h2]; simp [ev]; ring
  · have h := ev_qint (k+1)
    simp only [B, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [h]; simp [ev, dv]
  · simp [B, ev, dv]
  · simp [B, ev]

lemma goodL_mul {A C : Matrix (Fin 2) (Fin 2) ℤ[X]} {l m : ℤ} (hA : GoodL l A) (hC : GoodL m C) :
    GoodL (l + m) (A * C) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  have e : ∀ i j, ev ((A * C) i j) = ev (A i 0) * ev (C 0 j) + ev (A i 1) * ev (C 1 j) := by
    intro i j; simp [ev, Matrix.mul_apply, Fin.sum_univ_two]
  have d : ∀ i j, dv ((A * C) i j) = dv (A i 0) * ev (C 0 j) + ev (A i 0) * dv (C 0 j)
      + (dv (A i 1) * ev (C 1 j) + ev (A i 1) * dv (C 1 j)) := by
    intro i j; simp [ev, dv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [e, d]
    linear_combination ev (C 0 0) * a1 + ev (A 0 0) * c1 + ev (C 1 0) * a2 + ev (A 0 1) * c3
  · simp only [e, d]
    linear_combination ev (C 0 1) * a1 + ev (A 0 0) * c2 + ev (C 1 1) * a2 + ev (A 0 1) * c4
  · simp only [e, d]
    linear_combination ev (C 0 0) * a3 + ev (A 1 0) * c1 + ev (C 1 0) * a4 + ev (A 1 1) * c3
  · simp only [e, d]
    linear_combination ev (C 0 1) * a3 + ev (A 1 0) * c2 + ev (C 1 1) * a4 + ev (A 1 1) * c4
  · simp only [e]
    linear_combination (ev (C 0 0) * ev (C 1 1) - ev (C 0 1) * ev (C 1 0)) * a5 + c5

/-- the exponent in `Good (M L)` is the sum of the `k_i = c_i - 1` -/
lemma goodL_M (L : List ℕ) : GoodL (L.sum : ℕ) (M L) := by
  induction L with
  | nil => simpa [M] using goodL_one
  | cons k L ih =>
    have := goodL_mul (goodL_B k) ih
    simpa [M] using this

/-! ### Values at `q = 1` of all four entries -/
lemma ev_cons (k : ℕ) (K : List ℕ) (j : Fin 2) :
    ev (M (k :: K) 0 j) = (k+1) * ev (M K 0 j) - ev (M K 1 j) ∧ ev (M (k :: K) 1 j) = ev (M K 0 j) := by
  have h := ev_qint (k+1)
  simp only [ev] at h
  constructor
  · simp [M, B, ev, Matrix.mul_apply, Fin.sum_univ_two, h]; ring
  · simp [M, B, ev, Matrix.mul_apply, Fin.sum_univ_two]

/-- Inequalities at `q = 1` for digits `k_i ≥ 1`, with `t = -M₀₁(1)`, `b = -M₁₁(1)`. -/
lemma inv_ineq (K : List ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    0 ≤ -ev (M K 0 1) ∧ -ev (M K 1 1) ≤ -ev (M K 0 1) ∧
    1 ≤ ev (M K 1 0) + ev (M K 1 1) ∧
    ev (M K 1 0) + ev (M K 1 1) ≤ ev (M K 0 0) + ev (M K 0 1) ∧
    0 ≤ ev (M K 1 0) ∧ ev (M K 1 0) < ev (M K 0 0) := by
  induction K with
  | nil => simp [M, ev]
  | cons k K ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (fun j hj => hK j (List.mem_cons_of_mem _ hj))
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast hK k (List.mem_cons_self ..)
    rw [(ev_cons k K 0).1, (ev_cons k K 0).2, (ev_cons k K 1).1, (ev_cons k K 1).2]
    set t := -ev (M K 0 1)
    have ht : ev (M K 0 1) = -t := by simp [t]
    rw [ht]
    set r := ev (M K 0 0)
    set sK := ev (M K 1 0)
    set e := ev (M K 1 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · linarith
    · nlinarith
    · linarith
    · nlinarith

/-! ### Degrees -/
lemma qint_natDegree (k : ℕ) : (qint (k+1)).natDegree = k := by
  induction k with
  | zero => simp [qint]
  | succ n ih =>
    have h : qint (n+1+1) = qint (n+1) + X ^ (n+1) := by simp [qint, Finset.sum_range_succ]
    rw [h, natDegree_add_eq_right_of_natDegree_lt (by rw [ih, natDegree_X_pow]; omega),
      natDegree_X_pow]

lemma qint_monic (k : ℕ) : (qint (k+1)).Monic := monic_geom_sum_X (by omega)

lemma R_cons (k : ℕ) (K : List ℕ) : R (k :: K) = qint (k+1) * R K - X ^ k * S K := by
  simp [R, S, M, B, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- For digits `k_i ≥ 1`, `R` is monic of degree `Σ k_i` and `deg S < Σ k_i`. -/
lemma degrees (K : List ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    (R K).Monic ∧ (R K).natDegree = K.sum ∧ (S K).degree < (K.sum : WithBot ℕ) := by
  induction K with
  | nil => simp [R, S, M]
  | cons k K ih =>
    obtain ⟨m, d, dS⟩ := ih (fun j hj => hK j (List.mem_cons_of_mem _ hj))
    have hk : 1 ≤ k := hK k (List.mem_cons_self ..)
    have mP : (qint (k+1) * R K).Monic := Monic.mul (qint_monic k) m
    have dP : (qint (k+1) * R K).natDegree = k + K.sum := by
      rw [Monic.natDegree_mul (qint_monic k) m, qint_natDegree, d]
    have dQ : (X ^ k * S K).degree < (qint (k+1) * R K).degree := by
      rw [degree_eq_natDegree (Monic.ne_zero mP), dP]
      by_cases h0 : S K = 0
      · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_mul, degree_X_pow, degree_eq_natDegree h0] at *
        have : (S K).natDegree < K.sum := by exact_mod_cast dS
        exact_mod_cast (by omega : k + (S K).natDegree < k + K.sum)
    refine ⟨?_, ?_, ?_⟩
    · rw [R_cons]; exact Monic.sub_of_left mP dQ
    · rw [R_cons, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt dQ), dP]; simp
    · rw [S_cons, degree_eq_natDegree (Monic.ne_zero m), d]
      exact_mod_cast (by simp; omega : K.sum < (k :: K).sum)

/-! ### The exact slope -/
/-- **Exact slope.** For `0 < a < s` coprime and `a' ∈ [1, s-1]` with `a a' ≡ 1 mod s`,
`2 S'_{a/s}(1) = N s + a' - a`, where `N` is the degree of `S_{a/s}`, which is monic. -/
theorem exact_slope (s : ℕ) (a a' : ℤ) (ha : 0 < a) (has : a < s) (hco : IsCoprime a (s : ℤ))
    (h1 : 1 ≤ a') (h2 : a' < s) (h3 : (s : ℤ) ∣ a * a' - 1) :
    (Sq ((a : ℚ) / s)).Monic ∧
    2 * dv (Sq ((a : ℚ) / s)) = ((Sq ((a : ℚ) / s)).natDegree : ℤ) * s + a' - a := by
  obtain ⟨n, c, c0, c2, c3, c4⟩ := Sq_spec ((a : ℚ) / s)
  have hs : 0 < s := by omega
  obtain ⟨u1, u2⟩ := values c c0 c2 a n s hs hco c3
  rw [c4, col_eq c c2]
  cases c with
  | nil => exact absurd rfl c0
  | cons i L =>
    have hK : ∀ k ∈ L.map (· - 1), 1 ≤ k := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have := c2 j (List.mem_cons_of_mem _ hj); omega
    simp only [List.map_cons] at u1 u2 ⊢
    rw [S_cons]
    rw [(step _ _).1] at u1
    rw [(step _ _).2] at u2
    set K := L.map (· - 1)
    obtain ⟨mon, deg, -⟩ := degrees K hK
    obtain ⟨g1, -, -, -, g5⟩ := goodL_M K
    obtain ⟨i1, -, i3, i4, i5, i6⟩ := inv_ineq K hK
    refine ⟨mon, ?_⟩
    rw [deg]
    simp only [R, S] at u1 u2 g1 ⊢
    set r := ev (M K 0 0)
    set sK := ev (M K 1 0)
    set t := -ev (M K 0 1) with ht
    set e := ev (M K 1 1)
    have ht' : ev (M K 0 1) = -t := by simp [t]
    rw [ht'] at g1 g5 i4
    rw [u2] at i6 i4 g1 g5 u1
    -- `sK = s - a`
    set m : ℤ := ((i - 1 : ℕ) : ℤ) + 1 - n
    have hm : sK = m * s - a := by simp only [m]; linear_combination -u1
    have hsz : (0 : ℤ) < s := by omega
    have m1 : m = 1 := by
      rcases lt_trichotomy m 1 with h | h | h
      · have : m * s ≤ 0 := by nlinarith
        linarith
      · exact h
      · have : 2 * (s : ℤ) ≤ m * s := by nlinarith
        linarith
    rw [m1, one_mul] at hm
    -- `t = s - a'`
    obtain ⟨w, hw⟩ := h3
    have hdv : (s : ℤ) ∣ a * (t + a') :=
      ⟨t + e + w, by linear_combination (-1 : ℤ) * g5 + t * hm + hw⟩
    have hd2 : (s : ℤ) ∣ t + a' - s := by
      obtain ⟨v, hv⟩ := hco.symm.dvd_of_dvd_mul_left hdv
      exact ⟨v - 1, by linear_combination hv⟩
    have hz := Int.eq_zero_of_abs_lt_dvd hd2 (by rw [abs_lt]; constructor <;> linarith)
    linear_combination g1 - hz + hm

/-! ### The inverse `a* ∈ [1, s-1]` -/
lemma inverse_unique (s : ℕ) (a y z : ℤ) (hco : IsCoprime a (s : ℤ))
    (y1 : 1 ≤ y) (y2 : y < s) (y3 : (s : ℤ) ∣ a * y - 1)
    (z1 : 1 ≤ z) (z2 : z < s) (z3 : (s : ℤ) ∣ a * z - 1) : y = z := by
  obtain ⟨v, hv⟩ := y3
  obtain ⟨w, hw⟩ := z3
  have hd : (s : ℤ) ∣ a * (y - z) := ⟨v - w, by linear_combination hv - hw⟩
  have := Int.eq_zero_of_abs_lt_dvd (hco.symm.dvd_of_dvd_mul_left hd)
    (by rw [abs_lt]; constructor <;> linarith)
  linarith

theorem inverse_existsUnique (s : ℕ) (hs : 2 ≤ s) (a : ℤ) (hco : IsCoprime a (s : ℤ)) :
    ∃! a' : ℤ, 1 ≤ a' ∧ a' < s ∧ (s : ℤ) ∣ a * a' - 1 := by
  have hco' := hco
  obtain ⟨u, v, huv⟩ := hco
  have hsz : (0 : ℤ) < s := by omega
  have e : u % (s : ℤ) = u - s * (u / s) := Int.emod_def u s
  have hdiv : (s : ℤ) ∣ a * (u % s) - 1 := ⟨-v - a * (u / s), by linear_combination a * e + huv⟩
  have h1 : 1 ≤ u % s := by
    rcases (Int.emod_nonneg u hsz.ne').lt_or_eq with h | h
    · omega
    · exfalso
      rw [← h] at hdiv
      obtain ⟨x, hx⟩ := hdiv
      have : (s : ℤ) ∣ 1 := ⟨-x, by linear_combination -hx⟩
      have := Int.le_of_dvd one_pos this
      omega
  refine ⟨u % s, ⟨h1, Int.emod_lt_of_pos _ hsz, hdiv⟩, ?_⟩
  rintro y ⟨y1, y2, y3⟩
  exact inverse_unique s a y _ hco' y1 y2 y3 h1 (Int.emod_lt_of_pos _ hsz) hdiv

/-! ### Consequences for equal denominators -/
/-- **Main corollary.** If `S_{a/s} = S_{b/s}` (`0 < a, b < s`, both coprime to `s`), then the degrees
agree (trivially), `a* - a = b* - b` in `ℤ`, and `s ∣ (a - b)(ab + 1)` (`general`). -/
theorem equal_den (s : ℕ) (a b a' b' : ℤ) (ha : 0 < a) (has : a < s) (hb : 0 < b) (hbs : b < s)
    (hca : IsCoprime a (s : ℤ)) (hcb : IsCoprime b (s : ℤ))
    (ha1 : 1 ≤ a') (ha2 : a' < s) (ha3 : (s : ℤ) ∣ a * a' - 1)
    (hb1 : 1 ≤ b') (hb2 : b' < s) (hb3 : (s : ℤ) ∣ b * b' - 1)
    (h : Sq ((a : ℚ) / s) = Sq ((b : ℚ) / s)) :
    (Sq ((a : ℚ) / s)).natDegree = (Sq ((b : ℚ) / s)).natDegree ∧
    a' - a = b' - b ∧ (s : ℤ) ∣ (a - b) * (a * b + 1) := by
  have A := (exact_slope s a a' ha has hca ha1 ha2 ha3).2
  have B' := (exact_slope s b b' hb hbs hcb hb1 hb2 hb3).2
  refine ⟨by rw [h], ?_, general s (by omega) a b hca hcb h⟩
  rw [h] at A
  linarith

/-- The same, with `a*` written as the unique inverse in `[1, s-1]` (chosen with `Classical.choose`). -/
noncomputable def inv (s : ℕ) (a : ℤ) : ℤ :=
  if h : 2 ≤ s ∧ IsCoprime a (s : ℤ) then (inverse_existsUnique s h.1 a h.2).exists.choose else 0

lemma inv_spec (s : ℕ) (hs : 2 ≤ s) (a : ℤ) (hco : IsCoprime a (s : ℤ)) :
    1 ≤ inv s a ∧ inv s a < s ∧ (s : ℤ) ∣ a * inv s a - 1 := by
  rw [inv, dite_eq_left_of_eq_true (eq_true ⟨hs, hco⟩)]; exact (inverse_existsUnique s hs a hco).exists.choose_spec

theorem exact_slope' (s : ℕ) (a : ℤ) (ha : 0 < a) (has : a < s) (hco : IsCoprime a (s : ℤ)) :
    2 * dv (Sq ((a : ℚ) / s)) = ((Sq ((a : ℚ) / s)).natDegree : ℤ) * s + inv s a - a := by
  obtain ⟨i1, i2, i3⟩ := inv_spec s (by omega) a hco
  exact (exact_slope s a _ ha has hco i1 i2 i3).2

theorem equal_den' (s : ℕ) (a b : ℤ) (ha : 0 < a) (has : a < s) (hb : 0 < b) (hbs : b < s)
    (hca : IsCoprime a (s : ℤ)) (hcb : IsCoprime b (s : ℤ)) (h : Sq ((a : ℚ) / s) = Sq ((b : ℚ) / s)) :
    inv s a - a = inv s b - b ∧ (s : ℤ) ∣ (a - b) * (a * b + 1) := by
  obtain ⟨i1, i2, i3⟩ := inv_spec s (by omega) a hca
  obtain ⟨j1, j2, j3⟩ := inv_spec s (by omega) b hcb
  exact (equal_den s a b _ _ ha has hb hbs hca hcb i1 i2 i3 j1 j2 j3 h).2

/-- Sanity check against Example 7.8: `S_{2/5} = S_{7/5} = q³ + 2q² + q + 1`, `2·S'(1) = 2·8 = 16`,
and `N s + 2* - 2 = 3·5 + 3 - 2 = 16`. -/
example : 2 * dv (Sq ((2 : ℤ) / (5 : ℕ) : ℚ)) = 16 := by
  have h := exact_slope 5 2 3 (by norm_num) (by norm_num) ⟨-2, 1, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num)
  have e : Sq (((2 : ℤ) : ℚ) / ((5 : ℕ) : ℚ)) = X ^ 3 + 2 * X ^ 2 + X + 1 := by
    rw [← example_7_5, show (7 / 5 : ℚ) = ((2 : ℤ) : ℚ) / ((5 : ℕ) : ℚ) + (1 : ℤ) by norm_num,
      Sq_add_int]
  have hd : (X ^ 3 + 2 * X ^ 2 + X + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  rw [e, hd] at h
  have h2 := h.2; push_cast at h2; rw [e]; linarith

end QRat
#print axioms QRat.exact_slope
#print axioms QRat.exact_slope'
#print axioms QRat.equal_den
#print axioms QRat.equal_den'
#print axioms QRat.inverse_existsUnique

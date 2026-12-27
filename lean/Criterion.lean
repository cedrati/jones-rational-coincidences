/-
The criterion used by the program (Theorem 13 of note C): a weight on the classes separates two matrices.
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

`Γ` is a subgroup of `SL₂(ℤ)` that contains `-1`. A *weight* is a function `s` on the classes of `Γ`, with
`s (x S) = - s x`, and with sum `0` along every cycle of `T`. The *sum of a word* is the sum of the weights along its path:
a step `S` or `T` that leaves the class `x` counts `s x`; a step `T⁻¹` that arrives at `x` counts `- s x`.

* `criterion`: the sum of a word gives a homomorphism from `Γ` to `ℚ` that kills the elements of trace `0`, `±1`, `±2`.
* `not_linked`: if a weight gives different sums to `x` and to `y` read backwards, then `x` and `y` are not linked (note C).

The class `Γ x` of the notes is written here as the left coset `x⁻¹ Γ`, so a step `g` sends the class `q` to `g⁻¹ • q`.
-/
import Orientations
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Obstruction
open Matrix

/-- Every integer matrix of determinant 1 is the matrix of a word. -/
theorem m_surj (x : SLZ) : ∃ w : Word, m w = x := by
  have key : ∀ n : ℕ, ∀ x : SLZ, (x.1 1 0).natAbs ≤ n → ∃ w : Word, m w = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain ⟨k, hk⟩ := of_c_zero x (by omega)
      rcases hk with hk | hk
      · exact ⟨wT ^ k, by rw [m_Tz, hk]⟩
      · refine ⟨wS * wS * wT ^ k, ?_⟩
        have hSS : matS * matS = -1 := by
          apply Subtype.ext; ext i j
          rw [mul_e]; fin_cases i <;> fin_cases j <;> simp [matS, neg_e, one00, one01, one10, one11]
        rw [map_mul, map_mul, m_S, m_Tz, hk, hSS, neg_one_mul]
    | succ n ih =>
      intro x hx
      by_cases h0 : x.1 1 0 = 0
      · exact ih x (by omega)
      · -- `x = T^q S y` with a smaller entry
        let q := x.1 0 0 / x.1 1 0
        let y : SLZ := matS⁻¹ * (matT ^ (-q) * x)
        have hy : (y.1 1 0) = -(x.1 0 0 - q * x.1 1 0) := by
          obtain ⟨a, b, c, d⟩ := matT_zpow (-q)
          have s0 : matS.1 0 0 = 0 := rfl
          have s1 : matS.1 1 0 = 1 := rfl
          change (matS⁻¹ * (matT ^ (-q) * x)).1 1 0 = _
          simp only [mul_e, inv10, inv11, a, b, c, d, s0, s1]; ring
        have hmod : x.1 0 0 - q * x.1 1 0 = x.1 0 0 % x.1 1 0 := by
          have := Int.emod_add_mul_ediv (x.1 0 0) (x.1 1 0)
          change x.1 0 0 - x.1 0 0 / x.1 1 0 * x.1 1 0 = _
          linarith [mul_comm (x.1 1 0) (x.1 0 0 / x.1 1 0)]
        have hlt : (y.1 1 0).natAbs ≤ n := by
          rw [hy, hmod, Int.natAbs_neg]
          have h1 := Int.emod_nonneg (x.1 0 0) h0
          have h2 := Int.emod_lt_abs (x.1 0 0) h0
          rw [Int.abs_eq_natAbs] at h2
          omega
        obtain ⟨w, hw⟩ := ih y hlt
        refine ⟨wT ^ q * wS * w, ?_⟩
        rw [map_mul, map_mul, m_Tz, m_S, hw]
        change matT ^ q * matS * (matS⁻¹ * (matT ^ (-q) * x)) = x
        group
  exact key _ x le_rfl

section Weight
variable {Γ : Subgroup SLZ} (s : SLZ ⧸ Γ → ℚ)

/-- One step: from the class `q`, by `g`, counting `s q`. -/
def stp (g : SLZ) : Equiv.Perm ((SLZ ⧸ Γ) × ℚ) where
  toFun p := (g⁻¹ • p.1, p.2 + s p.1)
  invFun p := (g • p.1, p.2 - s (g • p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- All the steps of a word, from left to right. -/
def path : Word →* (Equiv.Perm ((SLZ ⧸ Γ) × ℚ))ᵐᵒᵖ :=
  FreeGroup.lift (fun b => MulOpposite.op (stp s (if b then matT else matS)))

/-- The end of the path. -/
def run (w : Word) (p : (SLZ ⧸ Γ) × ℚ) : (SLZ ⧸ Γ) × ℚ := (path s w).unop p

theorem run_mul (v w : Word) (p) : run s (v * w) p = run s w (run s v p) := by simp [run]
theorem run_one (p) : run s 1 p = p := by simp [run]
theorem run_S (p) : run s wS p = (matS⁻¹ • p.1, p.2 + s p.1) := by simp [run, path, wS, stp]
theorem run_T (p) : run s wT p = (matT⁻¹ • p.1, p.2 + s p.1) := by simp [run, path, wT, stp]

theorem run_inv (w : Word) (p q) (h : run s w p = q) : run s w⁻¹ q = p := by
  rw [← h, ← run_mul, mul_inv_cancel, run_one]

/-- The sum of the weights along the path of `w` from the class `q`. -/
def wsum (w : Word) (q : SLZ ⧸ Γ) : ℚ := (run s w (q, 0)).2

theorem run_eq (w : Word) : ∀ (q : SLZ ⧸ Γ) (a : ℚ), run s w (q, a) = ((m w)⁻¹ • q, a + wsum s w q) := by
  have base : ∀ b, ∀ (q : SLZ ⧸ Γ) (a : ℚ), run s (FreeGroup.of b) (q, a) =
      ((m (FreeGroup.of b))⁻¹ • q, a + wsum s (FreeGroup.of b) q) := by
    intro b q a
    cases b
    · change run s wS _ = _
      have : m (FreeGroup.of false) = matS := m_S
      rw [run_S, this]; simp only [wsum]; change _ = (_, a + (run s wS (q, 0)).2); rw [run_S]; simp
    · change run s wT _ = _
      have : m (FreeGroup.of true) = matT := m_T
      rw [run_T, this]; simp only [wsum]; change _ = (_, a + (run s wT (q, 0)).2); rw [run_T]; simp
  induction w using FreeGroup.induction_on with
  | one => intro q a; simp [run_one, wsum]
  | of b => exact base b
  | inv_of b _ =>
    intro q a
    have h1 : ∀ a : ℚ, run s (FreeGroup.of b)⁻¹ (q, a) =
        (m (FreeGroup.of b) • q, a - wsum s (FreeGroup.of b) (m (FreeGroup.of b) • q)) := by
      intro a; apply run_inv; rw [base]; simp
    have h2 : wsum s (FreeGroup.of b)⁻¹ q = -wsum s (FreeGroup.of b) (m (FreeGroup.of b) • q) := by
      change (run s (FreeGroup.of b)⁻¹ (q, 0)).2 = _; rw [h1]; simp
    rw [h1, h2, map_inv, inv_inv, sub_eq_add_neg]
  | mul v w hv hw =>
    intro q a
    have h1 : ∀ a : ℚ, run s (v * w) (q, a) = ((m w)⁻¹ • (m v)⁻¹ • q, a + wsum s v q + wsum s w ((m v)⁻¹ • q)) := by
      intro a; rw [run_mul, hv, hw]
    have h2 : wsum s (v * w) q = wsum s v q + wsum s w ((m v)⁻¹ • q) := by
      change (run s (v * w) (q, 0)).2 = _; rw [h1]; simp
    rw [h1, h2, map_mul, mul_inv_rev, mul_smul, add_assoc]

theorem wsum_mul (v w : Word) (q : SLZ ⧸ Γ) : wsum s (v * w) q = wsum s v q + wsum s w ((m v)⁻¹ • q) := by
  have : run s (v * w) (q, 0) = run s w (run s v (q, 0)) := run_mul s v w _
  simp only [wsum]; rw [this, run_eq s v, run_eq s w]; simp [wsum]

theorem wsum_inv (w : Word) (q : SLZ ⧸ Γ) : wsum s w⁻¹ ((m w)⁻¹ • q) = -wsum s w q := by
  have h := wsum_mul s w w⁻¹ q
  rw [mul_inv_cancel] at h
  have : wsum s 1 q = 0 := by simp [wsum, run_one]
  linarith

/-- A weight: antisymmetric for `S`, and with sum `0` along the cycles of `T`. -/
structure IsWeight : Prop where
  anti : ∀ q, s (matS⁻¹ • q) = -s q
  face : ∀ (q : SLZ ⧸ Γ) (k : ℕ), (matT⁻¹) ^ k • q = q → wsum s (wT ^ k) q = 0

theorem neg_smul_eq (hn : (-1 : SLZ) ∈ Γ) (g : SLZ) (q : SLZ ⧸ Γ) : (-g) • q = g • q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change ((-g * x : SLZ) : SLZ ⧸ Γ) = ((g * x : SLZ) : SLZ ⧸ Γ)
    rw [QuotientGroup.eq]
    have : (-g * x)⁻¹ * (g * x) = -1 := by
      rw [inv_mul_eq_iff_eq_mul]; simp
    rw [this]; exact hn

theorem matS_e : matS.1 0 0 = 0 ∧ matS.1 0 1 = -1 ∧ matS.1 1 0 = 1 ∧ matS.1 1 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem SL_ext {x y : SLZ} (h0 : x.1 0 0 = y.1 0 0) (h1 : x.1 0 1 = y.1 0 1) (h2 : x.1 1 0 = y.1 1 0)
    (h3 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem S2 : matS * matS = -1 := by
  obtain ⟨s0, s1, s2, s3⟩ := matS_e
  apply SL_ext <;> simp only [mul_e, neg_e, s0, s1, s2, s3, one00, one01, one10, one11] <;> norm_num

theorem R3 : (matS * matT) * ((matS * matT) * (matS * matT)) = -1 := by
  obtain ⟨s0, s1, s2, s3⟩ := matS_e
  apply SL_ext <;> simp only [mul_e, neg_e, s0, s1, s2, s3, matT00, matT01, matT10, matT11, one00, one01, one10, one11] <;>
    norm_num

theorem neg_one_inv : (-1 : SLZ)⁻¹ = -1 := by rw [inv_eq_iff_mul_eq_one, neg_one_mul, neg_neg]

theorem S2_smul (hn : (-1 : SLZ) ∈ Γ) (q : SLZ ⧸ Γ) : matS⁻¹ • matS⁻¹ • q = q := by
  rw [← mul_smul, ← mul_inv_rev, S2, neg_one_inv, neg_smul_eq hn, one_smul]

theorem R3_smul (hn : (-1 : SLZ) ∈ Γ) (q : SLZ ⧸ Γ) :
    matT⁻¹ • matS⁻¹ • matT⁻¹ • matS⁻¹ • matT⁻¹ • matS⁻¹ • q = q := by
  have e : ∀ q : SLZ ⧸ Γ, matT⁻¹ • matS⁻¹ • q = (matS * matT)⁻¹ • q := by
    intro q; rw [mul_inv_rev, mul_smul]
  rw [e, e, e, ← mul_smul, ← mul_smul, ← mul_inv_rev, ← mul_inv_rev, R3, neg_one_inv, neg_smul_eq hn, one_smul]

/-- The sum of a word depends only on its integer matrix, up to the sign. -/
theorem wsum_congr (hs : IsWeight s) (hn : (-1 : SLZ) ∈ Γ) {v w : Word} (h : Pm (m v) (m w)) (q : SLZ ⧸ Γ) :
    wsum s v q = wsum s w q := by
  have hS2 := S2_smul (Γ := Γ) hn
  have hR3 := R3_smul (Γ := Γ) hn
  have run_ST : ∀ p : (SLZ ⧸ Γ) × ℚ, run s (wS * wT) p = (matT⁻¹ • matS⁻¹ • p.1, p.2) := by
    intro p; rw [run_mul, run_S, run_T]; simp [hs.anti]
  have of_run : ∀ v : Word, (∀ p, run s v p = p) → path s v = 1 := by
    intro v h
    apply MulOpposite.unop_injective
    exact Equiv.ext h
  have h1 : path s wS * path s wS = 1 := by
    rw [← map_mul]; apply of_run; intro p
    rw [run_mul, run_S, run_S]
    exact Prod.ext (hS2 p.1) (by simp [hs.anti])
  have h2 : (path s wS * path s wT) * ((path s wS * path s wT) * (path s wS * path s wT)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul]; apply of_run; intro p
    rw [run_mul, run_mul, run_ST, run_ST, run_ST]
    exact Prod.ext (hR3 p.1) rfl
  have := pres (path s) h1 h2 h
  simp only [wsum, run, this]

theorem fix_one {x : SLZ} (hx : x ∈ Γ) : x⁻¹ • ((1 : SLZ) : SLZ ⧸ Γ) = ((1 : SLZ) : SLZ ⧸ Γ) := by
  change ((x⁻¹ * 1 : SLZ) : SLZ ⧸ Γ) = _
  rw [QuotientGroup.eq]; simpa using hx

/-- The homomorphism from `Γ` to `ℚ` given by a weight. -/
noncomputable def chi (hs : IsWeight s) (hn : (-1 : SLZ) ∈ Γ) : Γ →* Multiplicative ℚ where
  toFun x := Multiplicative.ofAdd (wsum s (m_surj x.1).choose ((1 : SLZ) : SLZ ⧸ Γ))
  map_one' := by
    have h : Pm (m (m_surj ((1 : Γ) : SLZ)).choose) (m 1) := by
      left; rw [(m_surj ((1 : Γ) : SLZ)).choose_spec, map_one]; rfl
    rw [wsum_congr s hs hn h]; simp [wsum, run_one]
  map_mul' x y := by
    have hx := (m_surj x.1).choose_spec
    have hy := (m_surj y.1).choose_spec
    have h : Pm (m (m_surj ((x * y : Γ) : SLZ)).choose) (m ((m_surj x.1).choose * (m_surj y.1).choose)) := by
      left; rw [(m_surj ((x * y : Γ) : SLZ)).choose_spec, map_mul, hx, hy]; rfl
    rw [wsum_congr s hs hn h, wsum_mul, hx, fix_one x.2, ofAdd_add]

theorem chi_word (hs : IsWeight s) (hn : (-1 : SLZ) ∈ Γ) (w : Word) (hw : m w ∈ Γ) :
    chi s hs hn ⟨m w, hw⟩ = Multiplicative.ofAdd (wsum s w ((1 : SLZ) : SLZ ⧸ Γ)) := by
  change Multiplicative.ofAdd _ = _
  rw [wsum_congr s hs hn (Or.inl (m_surj (m w)).choose_spec)]

/-- A matrix of trace `±2` is conjugate to a power of `T`, up to the sign. -/
theorem parabolic (x : SLZ) (h : x.1 0 0 + x.1 1 1 = 2 ∨ x.1 0 0 + x.1 1 1 = -2) :
    ∃ (y : SLZ) (k : ℤ), Pm x (y * matT ^ k * y⁻¹) := by
  -- first the trace 2
  have two : ∀ x : SLZ, x.1 0 0 + x.1 1 1 = 2 → ∃ (y : SLZ) (k : ℤ), Pm x (y * matT ^ k * y⁻¹) := by
    intro x h
    by_cases hc : x.1 1 0 = 0
    · obtain ⟨k, hk⟩ := of_c_zero x hc; exact ⟨1, k, by simpa using hk⟩
    · -- the fixed vector `(a - 1, c)`, divided by its gcd
      have hd := det_e x
      obtain ⟨g, p, q, hg, hpq, h1, h2⟩ : ∃ g p q : ℤ, g ≠ 0 ∧ IsCoprime p q ∧ x.1 0 0 - 1 = g * p ∧ x.1 1 0 = g * q := by
        have hg : (Int.gcd (x.1 0 0 - 1) (x.1 1 0) : ℤ) ≠ 0 := by
          intro h0; apply hc
          have := Int.gcd_eq_zero_iff.mp (by exact_mod_cast h0); exact this.2
        have hpos : 0 < Int.gcd (x.1 0 0 - 1) (x.1 1 0) := by
          rcases Nat.eq_zero_or_pos (Int.gcd (x.1 0 0 - 1) (x.1 1 0)) with h | h
          · exfalso; apply hg; exact_mod_cast h
          · exact h
        obtain ⟨p, q, hco, e1, e2⟩ := Int.exists_gcd_one hpos
        exact ⟨_, p, q, hg, Int.isCoprime_iff_gcd_eq_one.mpr hco, by rw [mul_comm]; exact e1, by rw [mul_comm]; exact e2⟩
      obtain ⟨a, b, hab⟩ := hpq
      let y : SLZ := ⟨!![p, -b; q, a], by rw [Matrix.det_fin_two]; simp; linarith⟩
      have y0 : y.1 0 0 = p := rfl
      have y1 : y.1 0 1 = -b := rfl
      have y2 : y.1 1 0 = q := rfl
      have y3 : y.1 1 1 = a := rfl
      have hz : (y⁻¹ * x * y).1 1 0 = 0 := by
        simp only [mul_e, inv10, inv11, y0, y1, y2, y3]
        have hd1 : x.1 1 1 = 2 - x.1 0 0 := by linarith
        have ha : x.1 0 0 = 1 + g * p := by linarith
        rw [h2, hd1, ha]
        have hb : g * (p * (g * p) + x.1 0 1 * q) = 0 := by
          have : (1 + g * p) * (2 - (1 + g * p)) - x.1 0 1 * (g * q) = 1 := by rw [← h2, ← ha, ← hd1]; exact hd
          linear_combination -this
        have hb' := (mul_eq_zero.mp hb).resolve_left hg
        linear_combination (-q) * hb'
      obtain ⟨k, hk⟩ := of_c_zero _ hz
      refine ⟨y, k, ?_⟩
      have e : x = y * (y⁻¹ * x * y) * y⁻¹ := by group
      rcases hk with hk | hk <;> rw [hk] at e
      · exact Or.inl e
      · right; rw [e]; simp
  rcases h with h | h
  · exact two x h
  · obtain ⟨y, k, hk⟩ := two (-x) (by rw [neg_e, neg_e]; linarith)
    refine ⟨y, k, ?_⟩
    rcases hk with hk | hk
    · right; rw [← hk, neg_neg]
    · left; exact neg_injective hk

/-- The homomorphism of a weight kills the elements of trace `0`, `±1`, `±2`. -/
theorem chi_small (hs : IsWeight s) (hn : (-1 : SLZ) ∈ Γ) (x : Γ) (hx : Small x.1) : chi s hs hn x = 1 := by
  have h1 : ∀ z : Γ, (z.1 = 1 ∨ z.1 = -1) → chi s hs hn z = 1 := by
    intro z hz
    have : m (1 : Word) = 1 := map_one m
    obtain ⟨w, hw⟩ := m_surj z.1
    have hz' : z = ⟨m w, by rw [hw]; exact z.2⟩ := Subtype.ext hw.symm
    rw [hz', chi_word, wsum_congr s hs hn (w := 1) (by rw [hw, this]; exact hz)]
    simp [wsum, run_one]
  -- an element with a power equal to `±1`
  have h2 : ∀ (z : Γ) (n : ℕ), n ≠ 0 → chi s hs hn (z ^ n) = 1 → chi s hs hn z = 1 := by
    intro z n hn0 h
    rw [map_pow] at h
    have h' : (n : ℚ) * Multiplicative.toAdd (chi s hs hn z) = 0 := by
      have := congrArg Multiplicative.toAdd h
      simpa using this
    have := (mul_eq_zero.mp h').resolve_left (by exact_mod_cast hn0)
    exact Multiplicative.toAdd.injective (by simpa using this)
  have hd := det_e x.1
  unfold Small at hx
  have hx' := abs_le.mp hx
  have cases5 : x.1.1 0 0 + x.1.1 1 1 = 0 ∨ x.1.1 0 0 + x.1.1 1 1 = 1 ∨ x.1.1 0 0 + x.1.1 1 1 = -1 ∨
      (x.1.1 0 0 + x.1.1 1 1 = 2 ∨ x.1.1 0 0 + x.1.1 1 1 = -2) := by omega
  rcases cases5 with ht | ht | ht | ht
  · apply h2 x 2 (by norm_num); apply h1; right
    have e : x.1.1 1 1 = -x.1.1 0 0 := by linarith
    rw [e] at hd
    rw [pow_two]; apply Subtype.ext; ext i j
    change (x.1 * x.1).1 i j = _
    rw [mul_e, neg_e]
    fin_cases i <;> fin_cases j <;> simp [e, one00, one01, one10, one11]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  · apply h2 x 3 (by norm_num); apply h1; right
    have e : x.1.1 1 1 = 1 - x.1.1 0 0 := by linarith
    rw [e] at hd
    rw [pow_succ, pow_two]; apply Subtype.ext; ext i j
    change (x.1 * x.1 * x.1).1 i j = _
    simp only [mul_e, neg_e]
    fin_cases i <;> fin_cases j <;> simp [e, one00, one01, one10, one11]
    · linear_combination (-(1 + x.1.1 0 0)) * hd
    · linear_combination (-(x.1.1 0 1)) * hd
    · linear_combination (-(x.1.1 1 0)) * hd
    · linear_combination (-(2 - x.1.1 0 0)) * hd
  · apply h2 x 3 (by norm_num); apply h1; left
    have e : x.1.1 1 1 = -1 - x.1.1 0 0 := by linarith
    rw [e] at hd
    rw [pow_succ, pow_two]; apply Subtype.ext; ext i j
    change (x.1 * x.1 * x.1).1 i j = _
    simp only [mul_e]
    fin_cases i <;> fin_cases j <;> simp [e, one00, one01, one10, one11]
    · linear_combination (-(x.1.1 0 0 - 1)) * hd
    · linear_combination (-(x.1.1 0 1)) * hd
    · linear_combination (-(x.1.1 1 0)) * hd
    · linear_combination (2 + x.1.1 0 0) * hd
  · -- trace `±2`
    obtain ⟨y, k, hk⟩ := parabolic x.1 ht
    obtain ⟨v, hv⟩ := m_surj y
    -- the class of `y` is fixed by `T^k`
    have hmem : y * matT ^ k * y⁻¹ ∈ Γ := by
      rcases hk with hk | hk
      · rw [← hk]; exact x.2
      · have : y * matT ^ k * y⁻¹ = -1 * x.1 := by rw [hk]; simp
        rw [this]; exact Γ.mul_mem hn x.2
    have hword : m (v * wT ^ k * v⁻¹) = y * matT ^ k * y⁻¹ := by rw [map_mul, map_mul, map_inv, m_Tz, hv]
    obtain ⟨w, hw⟩ := m_surj x.1
    have hxw : x = ⟨m w, by rw [hw]; exact x.2⟩ := Subtype.ext hw.symm
    rw [hxw, chi_word, wsum_congr s hs hn (w := v * wT ^ k * v⁻¹) (by rw [hw, hword]; exact hk)]
    set o : SLZ ⧸ Γ := ((1 : SLZ) : SLZ ⧸ Γ) with ho
    set q : SLZ ⧸ Γ := (m v)⁻¹ • o with hq
    have hfix : (matT ^ k)⁻¹ • q = q := by
      have h3 := fix_one hmem
      have h4 : (matT ^ k)⁻¹ • q = (m v)⁻¹ • ((y * matT ^ k * y⁻¹)⁻¹ • o) := by
        rw [hq, hv, ← mul_smul, ← mul_smul]; congr 1; group
      rw [h4, h3]
    have hT0 : wsum s (wT ^ k) q = 0 := by
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast] at hfix ⊢
        exact hs.face q n (by rwa [inv_pow])
      | negSucc n =>
        rw [zpow_negSucc] at hfix ⊢
        rw [inv_inv] at hfix
        have hfix' : (matT⁻¹) ^ (n + 1) • q = q := by
          rw [inv_pow, inv_smul_eq_iff]; exact hfix.symm
        have h5 := hs.face q (n + 1) hfix'
        have h6 := wsum_inv s (wT ^ (n + 1)) q
        have h7 : (m (wT ^ (n + 1)))⁻¹ • q = q := by rw [map_pow, m_T, ← inv_pow]; exact hfix'
        rw [h7, h5] at h6; simpa using h6
    rw [wsum_mul, wsum_mul, ← hq, hT0, map_mul, m_Tz, mul_inv_rev, mul_smul, ← hq, hfix]
    have h8 := wsum_inv s v o
    rw [← hq] at h8
    rw [h8]; simp

/-- **The criterion.** A weight gives a homomorphism from `Γ` to `ℚ` that kills the elements of trace `0`, `±1`, `±2`, and
whose value at the matrix of a word is the sum of the weights along the path of the word. -/
theorem criterion (hs : IsWeight s) (hn : (-1 : SLZ) ∈ Γ) :
    ∃ χ : Γ →* Multiplicative ℚ, (∀ x : Γ, Small x.1 → χ x = 1) ∧
      ∀ (w : Word) (hw : m w ∈ Γ), χ ⟨m w, hw⟩ = Multiplicative.ofAdd (wsum s w ((1 : SLZ) : SLZ ⧸ Γ)) :=
  ⟨chi s hs hn, chi_small s hs hn, chi_word s hs hn⟩
end Weight

/-! ## Moves and chains of moves -/

open LaurentPolynomial in
/-- One move of Lawrence and Rosenstein between two sequences of integers. -/
inductive Move : List ℤ → List ℤ → Prop
  /-- Theorem 7.10: the pieces form pivoting pairs, two by two; they are put in the opposite order. -/
  | one (x : List ℤ) (L : List (ℤ × List ℤ))
      (hp : ∀ y ∈ x :: L.map Prod.snd, ∀ z ∈ x :: L.map Prod.snd, Pivot uL (W y) (W z)) : Move (join id x L) (rjoin x L)
  /-- Theorem 6.8: `n` is replaced by `n*` in every block. -/
  | two (n : List ℤ) (B : Bool × Bool × ℤ) (L : List (ℤ × (Bool × Bool × ℤ))) :
      Move (join (block n) B L) (join (block (star n)) B L)

/-- Linked in one of the two orientations, up to a power of `T`. -/
def Joined (g h : Word) : Prop := ∃ n : ℤ, Linked uL g (h * wT ^ n) ∨ Linked uL g (bw h * wT ^ n)

theorem Pres.c_ne {g w : Word} (h : Pres g w) (hc : (m g).1 1 0 ≠ 0) : (m w).1 1 0 ≠ 0 := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨a, b, c, d⟩ := matT_zpow i
  obtain ⟨a', b', c', d'⟩ := matT_zpow j
  rcases h with (h | h) | (h | h) <;> rw [h] <;>
    simp only [map_mul, m_Tz, m_bw, neg_e, mul_e, a, b, c, d, a', b', c', d', tau10] <;> intro h0 <;> apply hc <;> linarith

theorem Pres.bw {g w : Word} (h : Pres g w) : Pres g (bw w) := by
  obtain ⟨i, j, h⟩ := h
  have key : ∀ a : Word, Pm (m w) (m (wT ^ i * a * wT ^ j)) → Pm (m (Obstruction.bw w)) (m (wT ^ j * Obstruction.bw a * wT ^ i)) := by
    intro a h
    have e : m (wT ^ j * Obstruction.bw a * wT ^ i) = tau (m (wT ^ i * a * wT ^ j)) := by
      rw [← m_bw, bw_mul, bw_mul, bw_zpow, bw_zpow, mul_assoc]
    rw [e, m_bw]
    rcases h with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (tau_neg _)
  refine ⟨j, i, ?_⟩
  rcases h with h | h
  · exact Or.inr (key _ h)
  · left; have := key _ h; rwa [bw_bw] at this

/-- **One move.** If a move joins two sequences, in one direction or in the other, and `g`, `h` are fixed words for the two
knots, then either the two knots are the same, or `g` and `h` are linked in one of the two orientations. -/
theorem Move.joined {a b : List ℤ} (H : Move a b ∨ Move b a) {g h : Word} (hg : Pres g (W a)) (hh : Pres h (W b))
    (cg : (m g).1 1 0 ≠ 0) (ch : (m h).1 1 0 ≠ 0) : (∃ w, Pres g w ∧ Pres h w) ∨ Joined g h := by
  -- one direction
  have dir : ∀ {a b : List ℤ} {g h : Word}, Move a b → Pres g (W a) → Pres h (W b) → (m g).1 1 0 ≠ 0 →
      (∃ w, Pres g w ∧ Pres h w) ∨ ∃ w w' : Word, Pres g w ∧ Pres h w' ∧ Linked uL w w' := by
    intro a b g h H hg hh cg
    cases H with
    | one x L hp =>
      right
      exact ⟨_, _, hg, hh.bw, move1_linked uL evL evL_u uL_ne x L hp (hg.c_ne cg)⟩
    | two n B L =>
      by_cases hq : (m (W n)).1 1 0 = 0
      · left
        have h1 := move2_degenerate uL evL evL_u n B L hq
        refine ⟨_, hg, ?_⟩
        obtain ⟨i, j, h2⟩ := hh
        exact ⟨i, j, h2.imp (fun h3 => h1.trans h3) (fun h3 => h1.trans h3)⟩
      · right
        exact ⟨_, _, hg, hh, move2_linked uL evL evL_u n B L hq⟩
  rcases H with H | H
  · rcases dir H hg hh cg with h1 | ⟨w, w', h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (orientations uL evL evL_u h1 h2 h3)
  · rcases dir H hh hg ch with ⟨w, h1, h2⟩ | ⟨w, w', h1, h2, h3⟩
    · exact Or.inl ⟨w, h2, h1⟩
    · exact Or.inr (orientations uL evL evL_u h2 h1 (h3.swap uL evL evL_u))

/-- **Chains of moves.** `G` and `H` are two families of words (the knots of a group of twins, cut in two parts). Suppose that
no knot of `G` is a knot of `H`, that no word of `G` is joined to a word of `H`, and that every sequence of the chain is a
knot of `G` or of `H`. Then no chain of moves, in both directions, leads from `G` to `H`. -/
theorem no_chain (G H : Set Word) (hG : ∀ g ∈ G, (m g).1 1 0 ≠ 0) (hH : ∀ h ∈ H, (m h).1 1 0 ≠ 0)
    (hdiff : ∀ g ∈ G, ∀ h ∈ H, ¬ ∃ w, Pres g w ∧ Pres h w) (hblock : ∀ g ∈ G, ∀ h ∈ H, ¬ Joined g h)
    {a b : List ℤ} (hc : Relation.ReflTransGen (fun a b => (Move a b ∨ Move b a) ∧
      ((∃ g ∈ G, Pres g (W b)) ∨ ∃ h ∈ H, Pres h (W b))) a b)
    (ha : ∃ g ∈ G, Pres g (W a)) : ¬ ∃ h ∈ H, Pres h (W b) := by
  have stay : ∃ g ∈ G, Pres g (W b) := by
    induction hc with
    | refl => exact ha
    | tail _ h ih =>
      obtain ⟨g, hg, h1⟩ := ih
      obtain ⟨hm, h2 | ⟨h', hh', h2⟩⟩ := h
      · exact h2
      · exfalso
        rcases Move.joined hm h1 h2 (hG g hg) (hH h' hh') with h3 | h3
        · exact hdiff g hg h' hh' h3
        · exact hblock g hg h' hh' h3
  rintro ⟨h, hh, h1⟩
  obtain ⟨g, hg, h2⟩ := stay
  exact hdiff g hg h hh ⟨_, h2, h1⟩

/-- **How the program blocks a pair (note C).** If `x` and `y` are linked, then for the rational `t` with `y = ± T^t x T^(-t)`,
every weight on the classes of `Γ_t` gives the same sum to `x` and to `y` read backwards. -/
theorem weight_eq {x y : Word} (h : Linked uL x y) (hc : (m x).1 1 0 ≠ 0) :
    ∃ (t : ℚ) (e : ℤ), (e = 1 ∨ e = -1) ∧ Rel t e (m x) (m y) ∧ ∀ s : SLZ ⧸ Gam t → ℚ, IsWeight s →
      wsum s x ((1 : SLZ) : SLZ ⧸ Gam t) = wsum s (bw y) ((1 : SLZ) : SLZ ⧸ Gam t) := by
  obtain ⟨t, e, he, hr, hx, hy, H⟩ := h.sameClass uL evL evL_u hc
  refine ⟨t, e, he, hr, fun s hs => ?_⟩
  obtain ⟨χ, h1, h2⟩ := criterion s hs (neg_one_mem t)
  have h3 := H _ χ h1
  have hy' : m (bw y) ∈ Gam t := by rw [m_bw]; exact hy
  have h4 : (⟨tau (m y), hy⟩ : Gam t) = ⟨m (bw y), hy'⟩ := Subtype.ext (m_bw y).symm
  rw [h4, h2, h2] at h3
  exact Multiplicative.ofAdd.injective h3

/-- The rational `t` is determined by the two matrices, so the program has only one group to look at. -/
theorem t_unique {x y : SLZ} (hc : x.1 1 0 ≠ 0) {t t' : ℚ} {e e' : ℤ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1)
    (h : Rel t e x y) (h' : Rel t' e' x y) : t = t' := by
  have hq : (x.1 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
  have h1 : (e : ℚ) = e' := by
    have := h.c.symm.trans h'.c; exact mul_right_cancel₀ hq this
  have h2 := h.a.symm.trans h'.a
  rw [h1] at h2
  have he0 : (e' : ℚ) ≠ 0 := by rcases he' with rfl | rfl <;> simp
  have h3 := mul_left_cancel₀ he0 h2
  have h4 : t * (x.1 1 0 : ℚ) = t' * x.1 1 0 := by linarith
  exact mul_right_cancel₀ hq h4

/-- The same for the smaller groups `Γ'` of note E. -/
theorem weight_eq_small {x y : Word} (h : Linked uL x y) (hc : (m x).1 1 0 ≠ 0) :
    ∃ (t : ℚ) (e : ℤ), (e = 1 ∨ e = -1) ∧ Rel t e (m x) (m y) ∧
      ∀ (F : Type) [CommRing F] (sp : LaurentPolynomial ℤ →+* F),
        ∀ s : SLZ ⧸ GamS uL sp t ((DD uL (al uL x) (e * al uL y)).map sp) → ℚ, IsWeight s →
          (-1 : SLZ) ∈ GamS uL sp t ((DD uL (al uL x) (e * al uL y)).map sp) →
          wsum s x ((1 : SLZ) : SLZ ⧸ _) = wsum s (bw y) ((1 : SLZ) : SLZ ⧸ _) := by
  obtain ⟨t, e, he, hr, H⟩ := h.sameSmall uL evL evL_u uL_ne hc
  refine ⟨t, e, he, hr, fun F _ sp s hs hn => ?_⟩
  obtain ⟨hx, hy, H⟩ := H F sp
  obtain ⟨χ, h1, h2⟩ := criterion s hs hn
  have h3 := H _ χ h1
  have hy' : m (bw y) ∈ GamS uL sp t ((DD uL (al uL x) (e * al uL y)).map sp) := by rw [m_bw]; exact hy
  have h4 : (⟨tau (m y), hy⟩ : GamS uL sp t ((DD uL (al uL x) (e * al uL y)).map sp)) = ⟨m (bw y), hy'⟩ :=
    Subtype.ext (m_bw y).symm
  rw [h4, h2, h2] at h3
  exact Multiplicative.ofAdd.injective h3
end Obstruction

#print axioms Obstruction.criterion
#print axioms Obstruction.Move.joined
#print axioms Obstruction.no_chain
#print axioms Obstruction.weight_eq
#print axioms Obstruction.weight_eq_small

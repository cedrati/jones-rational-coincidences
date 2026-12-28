import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Int.Order.Basic

/-! Lemme A : toute matrice dorée γ = !![a,b;c,a+1] ∈ SL₂(ℤ) est une conjuguée tordue
γ = g U ḡ⁻¹ de U = ST = !![0,-1;1,1], où ḡ = εgε.  Pour g = !![p,q;r,t] (pt−qr=1),
g U ḡ⁻¹ = !![qt+qr−pr, q²+qp−p²; t²+tr−r², tq+tp−rp]. -/

def Tw (a b c : ℤ) : Prop :=
  ∃ p q r t : ℤ, p * t - q * r = 1 ∧ a = q * t + q * r - p * r ∧
    b = q ^ 2 + q * p - p ^ 2 ∧ c = t ^ 2 + t * r - r ^ 2

/-- coin inférieur droit : c'est automatiquement a+1 -/
theorem tw_d (p q r t : ℤ) (h : p * t - q * r = 1) :
    t * q + t * p - r * p = (q * t + q * r - p * r) + 1 := by linear_combination h

/-- mouvement T^k (conjugaison tordue par T^k) -/
theorem tw_T (a b c k : ℤ) (h : Tw a b c) :
    Tw (a + k * c) (b + k * (2 * a + 1) + k ^ 2 * c) c := by
  obtain ⟨p, q, r, t, h1, ha, hb, hc⟩ := h
  refine ⟨p + k * r, q + k * t, r, t, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · subst ha hc; ring
  · subst ha hb hc; linear_combination (-k) * h1
  · exact hc

/-- mouvement S -/
theorem tw_S (a b c : ℤ) (h : Tw (-(a + 1)) c b) : Tw a b c := by
  obtain ⟨p, q, r, t, h1, ha, hb, hc⟩ := h
  refine ⟨r, t, -p, -q, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination -ha + h1
  · linear_combination hc
  · linear_combination hb

theorem tw_base_pos (a b : ℤ) (h : a * (a + 1) - b * 1 = 1) : Tw a b 1 :=
  ⟨1, a, 0, 1, by ring, by ring, by linear_combination -h, by ring⟩

theorem tw_base_neg (a b : ℤ) (h : a * (a + 1) - b * (-1) = 1) : Tw a b (-1) :=
  ⟨-1 - a, -1, 1, 0, by ring, by ring, by linear_combination h, by ring⟩

theorem no_c_zero (a : ℤ) (h : a * (a + 1) = 1) : False := by
  rcases le_or_gt 1 a with ha | ha
  · nlinarith
  rcases le_or_gt a (-2) with hb | hb
  · nlinarith
  have : a = 0 ∨ a = -1 := by omega
  rcases this with rfl | rfl <;> norm_num at h

theorem golden_twisted : ∀ (n : ℕ) (a b c : ℤ), c.natAbs = n →
    a * (a + 1) - b * c = 1 → Tw a b c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn h
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact no_c_zero a (by linarith)
  have hcn : c = (n : ℤ) ∨ c = -(n : ℤ) := by omega
  have hn1 : 1 ≤ n := by omega
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have : n = 1 := by omega
    subst this
    rcases hcn with rfl | rfl
    · exact tw_base_pos a b (by simpa using h)
    · exact tw_base_neg a b (by simpa using h)
  -- descente
  set m : ℤ := (n : ℤ) with hm
  have hm2 : (2 : ℤ) ≤ m := by omega
  set j := (2 * a + 1 + m) / (2 * m) with hj
  have hdiv := Int.mul_ediv_add_emod (2 * a + 1 + m) (2 * m)
  have hr0 : 0 ≤ (2 * a + 1 + m) % (2 * m) := Int.emod_nonneg _ (by omega)
  have hr1 : (2 * a + 1 + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
  -- k choisi pour que a1 = a - j m
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k * c = -(j * m) := by
    rcases hcn with h' | h'
    · exact ⟨-j, by rw [h']; ring⟩
    · exact ⟨j, by rw [h']; ring⟩
  set a1 := a + k * c with ha1
  set b1 := b + k * (2 * a + 1) + k ^ 2 * c with hb1
  have hX1 : -m ≤ 2 * a1 + 1 := by
    rw [ha1, hk]; nlinarith
  have hX2 : 2 * a1 + 1 ≤ m := by
    rw [ha1, hk]; nlinarith
  have hinv : a1 * (a1 + 1) - b1 * c = 1 := by
    rw [ha1, hb1]; linear_combination h
  have hsq : (2 * a1 + 1) ^ 2 ≤ m ^ 2 := by nlinarith
  have hb1lt : -m < b1 ∧ b1 < m := by
    rcases hcn with h' | h'
    · rw [h'] at hinv
      constructor
      · by_contra hh; rw [not_lt] at hh; nlinarith
      · by_contra hh; rw [not_lt] at hh; nlinarith
    · rw [h'] at hinv
      constructor
      · by_contra hh; rw [not_lt] at hh; nlinarith
      · by_contra hh; rw [not_lt] at hh; nlinarith
  have hlt : b1.natAbs < n := by omega
  have hIH : Tw (-(a1 + 1)) c b1 :=
    ih _ hlt (-(a1 + 1)) c b1 rfl (by linear_combination hinv)
  have h2 := tw_T a1 b1 c (-k) (tw_S a1 b1 c hIH)
  have e1 : a1 + -k * c = a := by rw [ha1]; ring
  have e2 : b1 + -k * (2 * a1 + 1) + (-k) ^ 2 * c = b := by rw [hb1, ha1]; ring
  rw [e1, e2] at h2
  exact h2

/-- Énoncé final : γ = !![a,b;c,a+1] de déterminant 1 ⇒ conjuguée tordue de U. -/
theorem golden_is_twisted (a b c : ℤ) (h : a * (a + 1) - b * c = 1) : Tw a b c :=
  golden_twisted c.natAbs a b c rfl h

#print axioms golden_is_twisted
#print axioms tw_d

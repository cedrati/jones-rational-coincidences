/-
Note A, Theorem 1: a divisibility rule for twin rational knots.
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

Statement (`twins/THEOREM.md`): if `p/q` and `p/q'` have the same Jones polynomial, up to a unit `± u^k`, then `p` divides
`(q' - q)(q q' - 1)`.

Here the polynomial is the polynomial `J` of `Counterexample.lean`, `J w = tr ρ(w T) - u tr ρ(w)`, with the representation `rep`
of `Obstruction.lean` (`S ↦ (0, -1; 1, 0)`, `T ↦ (u, 1; 0, 1/u)`), over the Laurent polynomials `ℤ[u, 1/u]`. `Paper.lean`
proves that `J (W l)` is exactly the expression `(1 d) C (1 0)ᵀ` of Theorem 4.2 of Lawrence–Rosenstein; that this expression is
the Jones polynomial up to a unit is their theorem, not proved in Lean.

The route (it is the proof of the note, written without the "shape" of the matrices):
* `trace_inv_u`: `tr ρ_u(w) = tr ρ_{1/u}(w)` (an explicit matrix `Mx` conjugates the two representations);
* `J_bar`: `J(w)(1/u) - J(w)(u) = (u - 1/u) tr ρ(w)`, so `J` determines the trace;
* `J_shift`: `u^n J(w Tⁿ) = J(w)`;
* `evL_J`: `J(w)(1) = c`, the lower left entry of the integer matrix; this fixes the sign;
* `divisibility` (words) and `theorem_1` (sequences, with `cf`): the divisibility;
* `corollary_1`, `corollary_4`: the arithmetic part of corollaries 1 and 4 (Schubert's theorem is not in Lean).
-/
import Counterexample

namespace Obstruction
namespace NoteA
open Matrix LaurentPolynomial

/-! ## 1. Two representations with the same traces: `u` and `1/u` -/

section General
variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The matrix `(1, 1/u - u; u - 1/u, 1)`: it conjugates `ρ_u` to `ρ_{1/u}`. -/
def Mx : Matrix (Fin 2) (Fin 2) R := !![1, ((u⁻¹ : Rˣ) : R) - u; (u : R) - ((u⁻¹ : Rˣ) : R), 1]

theorem rep_of_false : rep u (FreeGroup.of false) = repS := by simp [rep]
theorem rep_of_true : rep u (FreeGroup.of true) = repT u := by simp [rep]

/-- `Mx ρ_u(w) = ρ_{1/u}(w) Mx` for every word. -/
theorem inter (w : Word) : Mx u * (rep u w).1 = (rep u⁻¹ w).1 * Mx u := by
  have gen : ∀ b : Bool, Mx u * (rep u (FreeGroup.of b)).1 = (rep u⁻¹ (FreeGroup.of b)).1 * Mx u := by
    intro b
    cases b
    · rw [rep_of_false, rep_of_false]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Mx, repS, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [rep_of_true, rep_of_true]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Mx, repT, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  induction w using FreeGroup.induction_on with
  | one => simp
  | of b => exact gen b
  | inv_of b _ =>
    have h := gen b
    set X := rep u (FreeGroup.of b)
    set Y := rep u⁻¹ (FreeGroup.of b)
    have hY : (Y⁻¹ : SpecialLinearGroup (Fin 2) R).1 * Y.1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    have hX : X.1 * (X⁻¹ : SpecialLinearGroup (Fin 2) R).1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    show Mx u * (rep u (FreeGroup.of b)⁻¹).1 = (rep u⁻¹ (FreeGroup.of b)⁻¹).1 * Mx u
    rw [map_inv, map_inv]
    calc Mx u * (X⁻¹ : SpecialLinearGroup (Fin 2) R).1
        = (Y⁻¹ : SpecialLinearGroup (Fin 2) R).1 * Y.1 * Mx u * (X⁻¹ : SpecialLinearGroup (Fin 2) R).1 := by
          rw [hY, Matrix.one_mul]
      _ = (Y⁻¹ : SpecialLinearGroup (Fin 2) R).1 * (Mx u * X.1) * (X⁻¹ : SpecialLinearGroup (Fin 2) R).1 := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = (Y⁻¹ : SpecialLinearGroup (Fin 2) R).1 * Mx u := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hX, Matrix.mul_one]
  | mul x y hx hy =>
    rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, hx,
      Matrix.mul_assoc, hy, Matrix.mul_assoc]

/-- If `Mx` is invertible (its determinant is not zero), `ρ_u` and `ρ_{1/u}` have the same traces. -/
theorem trace_inv_u [IsDomain R] (hM : (Mx u).det ≠ 0) (w : Word) :
    (rep u⁻¹ w).1.trace = (rep u w).1.trace := by
  have h := inter u w
  have e1 : (adjugate (Mx u) * (Mx u * (rep u w).1)).trace = (Mx u).det * (rep u w).1.trace := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have e2 : (adjugate (Mx u) * ((rep u⁻¹ w).1 * Mx u)).trace = (Mx u).det * (rep u⁻¹ w).1.trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul]
  rw [h, e2] at e1
  exact mul_left_cancel₀ hM e1

/-- A ring morphism that sends `u` to `v` sends `ρ_u` to `ρ_v`. -/
theorem map_rep {S : Type*} [CommRing S] (f : R →+* S) (v : Sˣ) (hf : f u = v) (w : Word) (i j : Fin 2) :
    f ((rep u w).1 i j) = (rep v w).1 i j := by
  have hf' : f ((u⁻¹ : Rˣ) : R) = ((v⁻¹ : Sˣ) : S) := by
    have h1 : f (((u⁻¹ : Rˣ) : R) * (u : R)) = 1 := by simp
    rw [map_mul, hf] at h1
    calc f ((u⁻¹ : Rˣ) : R) = f ((u⁻¹ : Rˣ) : R) * ((v : S) * ((v⁻¹ : Sˣ) : S)) := by simp
      _ = ((v⁻¹ : Sˣ) : S) := by rw [← mul_assoc, h1, one_mul]
  have h : (SpecialLinearGroup.map f).comp (rep u) = rep v := by
    apply FreeGroup.ext_hom; intro b
    cases b
    · rw [MonoidHom.comp_apply, rep_of_false, rep_of_false]
      apply Subtype.ext; ext i j
      change f ((repS : SpecialLinearGroup (Fin 2) R).1 i j) = (repS : SpecialLinearGroup (Fin 2) S).1 i j
      fin_cases i <;> fin_cases j <;> simp [repS]
    · rw [MonoidHom.comp_apply, rep_of_true, rep_of_true]
      apply Subtype.ext; ext i j
      change f ((repT u).1 i j) = (repT v).1 i j
      fin_cases i <;> fin_cases j <;> simp [repT, hf, hf']
  have := DFunLike.congr_fun h w
  rw [← this]; simp
end General

/-! ## 2. The Laurent polynomials: the exchange `u ↔ 1/u` and the value at `1` -/

local notation "LP" => LaurentPolynomial ℤ
local notation "U" => ((uL : LP))
local notation "V" => (((uL⁻¹ : LPˣ) : LP))

theorem U_eq : U = T 1 := rfl
theorem V_eq : V = T (-1) := rfl

/-- The automorphism `u ↔ 1/u` of `ℤ[u, 1/u]` (as a ring morphism). -/
noncomputable def bar : LP →+* LP := LaurentPolynomial.eval₂ (Int.castRingHom LP) uL⁻¹

theorem bar_U : bar U = V := by
  rw [U_eq, bar, eval₂_T]; simp

theorem evL_V : evL V = 1 := ev_inv uL evL evL_u

theorem evL_T (k : ℤ) : evL (T k) = 1 := by
  rw [evL, eval₂_T]; simp

theorem Mx_det_ne : (Mx uL).det ≠ 0 := by
  intro h
  have := congrArg evL h
  rw [det_fin_two] at this
  simp only [Mx, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, map_sub, map_mul, map_one, map_zero, evL_u, evL_V] at this
  norm_num at this

/-- The traces of `ρ` do not change under `u ↔ 1/u`. -/
theorem bar_trace (w : Word) : bar (rep uL w).1.trace = (rep uL w).1.trace := by
  have h := trace_inv_u uL Mx_det_ne w
  simp only [trace_fin_two] at h ⊢
  rw [map_add, map_rep uL bar uL⁻¹ bar_U, map_rep uL bar uL⁻¹ bar_U]
  exact h

/-- **`J` determines the trace.** `J(w)(1/u) - J(w)(u) = (u - 1/u) tr ρ(w)`. -/
theorem J_bar (w : Word) : bar (J w) - J w = (U - V) * (rep uL w).1.trace := by
  unfold J
  rw [map_sub, map_mul bar, bar_trace, bar_trace, bar_U]; ring

/-- `J(w)(1) = c`, the lower left entry of the integer matrix of `w`. -/
theorem evL_J (w : Word) : evL (J w) = (m w).1 1 0 := by
  rw [J_eq, map_add, map_mul, map_sub, evL_u, evL_V, ev_rep uL evL evL_u]; ring

/-- The trace at `u = 1` is the trace of the integer matrix. -/
theorem evL_trace (w : Word) : evL (rep uL w).1.trace = (m w).1.trace := by
  rw [trace_fin_two, trace_fin_two, map_add, ev_rep uL evL evL_u, ev_rep uL evL evL_u]

/-- `J(w T) = (1/u) J(w)`. -/
theorem J_T (w : Word) : J (w * wT) = V * J w := by
  have t0 : (repT uL).1 0 0 = U := rfl
  have t1 : (repT uL).1 0 1 = 1 := rfl
  have t2 : (repT uL).1 1 0 = 0 := rfl
  have t3 : (repT uL).1 1 1 = V := rfl
  rw [J_eq, J_eq, map_mul, rep_T, SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, t0, t1, t2, t3]
  ring

/-- **The adjustment.** `u^n J(w Tⁿ) = J(w)`. -/
theorem J_shift (w : Word) (n : ℤ) : T n * J (w * wT ^ n) = J w := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, ← mul_assoc, J_T, V_eq, ← mul_assoc, ← T_add]
    convert ih using 3; ring
  | pred n ih =>
    have e : w * wT ^ (-(n : ℤ)) = (w * wT ^ (-(n : ℤ) - 1)) * wT := by
      rw [mul_assoc, ← zpow_add_one, sub_add_cancel]
    rw [e, J_T, V_eq, ← mul_assoc, ← T_add] at ih
    convert ih using 3; ring

/-! ## 3. Theorem 1 -/

/-- The trace of `x Tᵏ`. -/
theorem trace_shift (x : Word) (k : ℤ) :
    (m (x * wT ^ k)).1.trace = (m x).1.trace + k * (m x).1 1 0 := by
  obtain ⟨a, b, c, d⟩ := matT_zpow k
  rw [map_mul, m_Tz, trace_fin_two, trace_fin_two, SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d]; ring

/-- **Theorem 1, for words.** Let `g` and `h` be two words whose integer matrices are `(-q, *; p, *)` and `(-q', *; p, *)`, with
`p ≠ 0`. If `J h = ± uᵏ J g` as Laurent polynomials, then `p` divides `(q' - q)(q q' - 1)`. -/
theorem divisibility (g h : Word) (p q q' : ℤ) (hp : p ≠ 0)
    (hg : (m g).1 1 0 = p ∧ (m g).1 0 0 = -q) (hh : (m h).1 1 0 = p ∧ (m h).1 0 0 = -q')
    (ε k : ℤ) (hε : ε = 1 ∨ ε = -1) (hJ : J h = (ε : LP) * T k * J g) :
    p ∣ (q' - q) * (q * q' - 1) := by
  -- 1. the sign, at `u = 1`
  have h1 := congrArg evL hJ
  rw [evL_J, map_mul, map_mul, evL_J, evL_T, map_intCast, hh.1, hg.1] at h1
  push_cast at h1
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso; rw [h] at h1; apply hp; linarith
  subst hε1
  -- 2. the adjustment: `h₁ = h Tᵏ` has the same `J` as `g`
  have h2 : J (h * wT ^ k) = J g := by
    have e := J_shift h k
    rw [hJ, Int.cast_one, one_mul] at e
    have hT : (T k : LP) ≠ 0 := fun h0 => by
      have := congrArg evL h0
      rw [evL_T, map_zero] at this
      exact one_ne_zero this
    exact mul_left_cancel₀ hT e
  -- 3–4. the same trace for `ρ`, then for the integer matrices
  have h3 : (rep uL (h * wT ^ k)).1.trace = (rep uL g).1.trace := by
    have e1 := J_bar (h * wT ^ k)
    rw [h2, J_bar g] at e1
    exact (mul_left_cancel₀ uL_ne e1).symm
  have h4 := congrArg evL h3
  rw [evL_trace, evL_trace, trace_shift, trace_fin_two, trace_fin_two, hh.1, hh.2, hg.2] at h4
  -- 5–6. modulo `p`
  have dg := det_e (m g)
  have dh := det_e (m h)
  rw [hg.1, hg.2] at dg
  rw [hh.1, hh.2] at dh
  refine ⟨q' * (m g).1 0 1 - q * (m h).1 0 1 + k * q * q', ?_⟩
  linear_combination (-(q * q')) * h4 - q * dh + q' * dg

/-- **Theorem 1 of note A, for sequences.** A sequence `l` presents the fraction `cf l = (p, q)`, and the knot `p/q`
(`Pair943.lean`, `cf_eq`: the integer matrix of `W l` is `(-q, *; p, *)`). If two sequences give `p/q` and `p/q'`, with `p ≠ 0`, and
their polynomials `J` are equal up to a unit `± uᵏ` of `ℤ[u, 1/u]`, then `p` divides `(q' - q)(q q' - 1)`. -/
theorem theorem_1 (l l' : List ℤ) (p q q' : ℤ) (hp : p ≠ 0) (hl : cf l = (p, q)) (hl' : cf l' = (p, q'))
    (ε k : ℤ) (hε : ε = 1 ∨ ε = -1) (hJ : J (W l') = (ε : LP) * T k * J (W l)) :
    p ∣ (q' - q) * (q * q' - 1) := by
  obtain ⟨a, b⟩ := cf_eq l
  obtain ⟨a', b'⟩ := cf_eq l'
  rw [hl] at a b
  rw [hl'] at a' b'
  exact divisibility (W l) (W l') p q q' hp ⟨b, a⟩ ⟨b', a'⟩ ε k hε hJ


/-- **Corollary 1 (arithmetic part).** If `p` is prime, then `q' ≡ q` or `q q' ≡ 1` modulo `p`. (That this means "the same
knot" is Schubert's theorem, not proved here.) -/
theorem corollary_1 (l l' : List ℤ) (p q q' : ℤ) (hp : Prime p) (hl : cf l = (p, q)) (hl' : cf l' = (p, q'))
    (ε k : ℤ) (hε : ε = 1 ∨ ε = -1) (hJ : J (W l') = (ε : LP) * T k * J (W l)) :
    p ∣ q' - q ∨ p ∣ q * q' - 1 :=
  hp.dvd_or_dvd (theorem_1 l l' p q q' hp.ne_zero hl hl' ε k hε hJ)

/-- **Corollary 4 (arithmetic part).** If `p` is odd and prime to `q`, and the sequences of `p/q` and of its mirror image
`p/(-q)` have the same `J` up to a unit, then `p` divides `q² + 1`. -/
theorem corollary_4 (l l' : List ℤ) (p q : ℤ) (hp : p ≠ 0) (hodd : Odd p) (hpq : IsCoprime p q)
    (hl : cf l = (p, q)) (hl' : cf l' = (p, -q))
    (ε k : ℤ) (hε : ε = 1 ∨ ε = -1) (hJ : J (W l') = (ε : LP) * T k * J (W l)) :
    p ∣ q ^ 2 + 1 := by
  have h := theorem_1 l l' p q (-q) hp hl hl' ε k hε hJ
  obtain ⟨r, hr⟩ := hodd
  have h2 : IsCoprime p 2 := ⟨1, -r, by rw [hr]; ring⟩
  have h3 : IsCoprime p (2 * q) := h2.mul_right hpq
  apply h3.dvd_of_dvd_mul_left
  have e : 2 * q * (q ^ 2 + 1) = (-q - q) * (q * -q - 1) := by ring
  rw [e]; exact h

/-- Example: the pair of `counterexample`, 943/173 and 943/196, satisfies the rule (here `k = 0`, `ε = 1`). -/
example : (943 : ℤ) ∣ (196 - 173) * (173 * 196 - 1) :=
  theorem_1 [6, 2, 6, 3, 2, 4] [5, 6, 2, 2, 4, 4] 943 173 196 (by norm_num) (by decide) (by decide) 1 0 (Or.inl rfl)
    (by rw [same_J]; simp)

end NoteA
end Obstruction

#print axioms Obstruction.NoteA.trace_inv_u
#print axioms Obstruction.NoteA.J_bar
#print axioms Obstruction.NoteA.J_shift
#print axioms Obstruction.NoteA.divisibility
#print axioms Obstruction.NoteA.theorem_1
#print axioms Obstruction.NoteA.corollary_1
#print axioms Obstruction.NoteA.corollary_4

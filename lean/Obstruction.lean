/-
The two moves of Lawrence and Rosenstein, and an invariant that they cannot change.
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

`Γ_t` (here `Gam t`) is the group of integer matrices `x` of determinant 1 such that `T^t x T^(-t)` is an integer matrix.

* `common_shear` (Lemma 3 of note B): all the pairs compatible for one `D` are given by one rational shear `T^t`.
* `same_class_general`, `same_class` (Theorem 5 of note B): for a product of bricks and of pairs with a first term of trace
  `0`, `±1`, `±2`, the first matrix and the second one read backwards have the same image by every homomorphism from `Γ_t`
  to a commutative group that kills the elements of trace `0`, `±1`, `±2`.
* `same_class_small` (Theorem E1 of note E): the same for every smaller group that contains `T`, `-1` and the first terms of the
  compatible pairs. The group does not need to be stable by the reversal.
* `move1_jones` (Theorem 7.10 of the paper), `move2_jones` (Theorem 6.8 of the paper): the two moves, written with sequences of
  integers, always lead to this situation.

The orientations are in `Orientations.lean`, the criterion of the program in `Criterion.lean`. Not checked by Lean: the census, and
the computation for each pair other than 943.
The coefficients `al`, `al'` are the coefficients `α`, `α'` of the paper up to the constant factors `-((u-1/u)^2+1)` and `1`:
see `Paper.lean`.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace Obstruction
open Matrix

abbrev SLZ := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Words in two letters: `false` is `S`, `true` is `T`. -/
abbrev Word := FreeGroup Bool
def wS : Word := FreeGroup.of false
def wT : Word := FreeGroup.of true

def matS : SLZ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
def matT : SLZ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The integer matrix of a word. -/
def m : Word →* SLZ := FreeGroup.lift (fun b => if b then matT else matS)

/-- Exchange of the two diagonal entries. -/
def tau (x : SLZ) : SLZ := ⟨!![x.1 1 1, x.1 0 1; x.1 1 0, x.1 0 0], by
  have := x.2; rw [Matrix.det_fin_two] at this ⊢; simp; linarith⟩

@[simp] theorem tau00 (x : SLZ) : (tau x).1 0 0 = x.1 1 1 := rfl
@[simp] theorem tau01 (x : SLZ) : (tau x).1 0 1 = x.1 0 1 := rfl
@[simp] theorem tau10 (x : SLZ) : (tau x).1 1 0 = x.1 1 0 := rfl
@[simp] theorem tau11 (x : SLZ) : (tau x).1 1 1 = x.1 0 0 := rfl
@[simp] theorem matT00 : matT.1 0 0 = 1 := rfl
@[simp] theorem matT01 : matT.1 0 1 = 1 := rfl
@[simp] theorem matT10 : matT.1 1 0 = 0 := rfl
@[simp] theorem matT11 : matT.1 1 1 = 1 := rfl

theorem mul_e {A : Type*} [CommRing A] (x y : Matrix.SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem tau_mul (x y : SLZ) : tau (x * y) = tau y * tau x := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_e] <;> ring

theorem tau_tau (x : SLZ) : tau (tau x) = x := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

section Rep
variable {R : Type*} [CommRing R] [IsDomain R] (u : Rˣ) (ev : R →+* ℤ)

def repS : Matrix.SpecialLinearGroup (Fin 2) R := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
def repT : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![(u : R), 1; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩

/-- The representation with a variable `u`: `S` is unchanged and `T` becomes `(u, 1; 0, 1/u)`. -/
def rep : Word →* Matrix.SpecialLinearGroup (Fin 2) R :=
  FreeGroup.lift (fun b => if b then repT u else repS)

omit [IsDomain R] in
/-- At `u = 1` the representation is the integer matrix. -/
theorem ev_rep (hu : ev u = 1) (w : Word) (i j : Fin 2) : ev ((rep u w).1 i j) = (m w).1 i j := by
  have hu' : ev ((u⁻¹ : Rˣ) : R) = 1 := by
    have h : ev (((u⁻¹ : Rˣ) : R) * (u : R)) = 1 := by simp
    rwa [map_mul, hu, mul_one] at h
  have h : (Matrix.SpecialLinearGroup.map ev).comp (rep u) = m := by
    apply FreeGroup.ext_hom; intro b
    cases b
    · have e1 : rep u (FreeGroup.of false) = repS := by simp [rep]
      have e2 : m (FreeGroup.of false) = matS := by simp [m]
      rw [MonoidHom.comp_apply, e1, e2]
      apply Subtype.ext; ext i j
      change ev (repS.1 i j) = matS.1 i j
      fin_cases i <;> fin_cases j <;> simp [repS, matS]
    · have e1 : rep u (FreeGroup.of true) = repT u := by simp [rep]
      have e2 : m (FreeGroup.of true) = matT := by simp [m]
      rw [MonoidHom.comp_apply, e1, e2]
      apply Subtype.ext; ext i j
      change ev ((repT u).1 i j) = matT.1 i j
      fin_cases i <;> fin_cases j <;> simp [repT, matT, hu, hu']
  have := DFunLike.congr_fun h w
  rw [← this]; simp

/-- `(x, y)` is compatible for `D`: `rep y = ± D⁻¹ (rep x) D`, written without inverse. -/
def Compat (D : Matrix (Fin 2) (Fin 2) R) (e : ℤ) (x y : Word) : Prop :=
  D * (rep u y).1 = (e : R) • ((rep u x).1 * D)

omit [IsDomain R] in
theorem Compat.mul {D : Matrix (Fin 2) (Fin 2) R} {e e' : ℤ} {x y x' y' : Word}
    (h : Compat u D e x y) (h' : Compat u D e' x' y') : Compat u D (e * e') (x * x') (y * y') := by
  unfold Compat at *
  rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_assoc, h', Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]
  push_cast; rfl

theorem Compat.trace_rep {D : Matrix (Fin 2) (Fin 2) R} (hD : D.det ≠ 0) {e : ℤ} {x y : Word}
    (h : Compat u D e x y) : (rep u y).1.trace = (e : R) * (rep u x).1.trace := by
  unfold Compat at h
  have h1 : D.det * (rep u y).1.trace = D.det * ((e : R) * (rep u x).1.trace) := by
    calc D.det * (rep u y).1.trace = (D.adjugate * (D * (rep u y).1)).trace := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
            Matrix.trace_smul, smul_eq_mul]
      _ = (e : R) * ((D * D.adjugate) * (rep u x).1).trace := by
          rw [h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
            Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]; ring
  exact mul_left_cancel₀ hD h1

/-- Compatible pairs have the same integer trace, up to the sign. -/
theorem Compat.trace (hu : ev u = 1) {D : Matrix (Fin 2) (Fin 2) R} (hD : D.det ≠ 0) {e : ℤ}
    {x y : Word} (h : Compat u D e x y) :
    (m y).1 0 0 + (m y).1 1 1 = e * ((m x).1 0 0 + (m x).1 1 1) := by
  have h1 := congrArg ev (h.trace_rep u hD)
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_mul, map_add, map_add] at h1
  simpa [ev_rep u ev hu] using h1

/-- `y = e T^t x T^(-t)`, entry by entry. -/
structure Rel (t : ℚ) (e : ℤ) (x y : SLZ) : Prop where
  a : (y.1 0 0 : ℚ) = e * (x.1 0 0 + t * x.1 1 0)
  b : (y.1 0 1 : ℚ) = e * (x.1 0 1 + t * (x.1 1 1 - x.1 0 0) - t ^ 2 * x.1 1 0)
  c : (y.1 1 0 : ℚ) = e * x.1 1 0
  d : (y.1 1 1 : ℚ) = e * (x.1 1 1 - t * x.1 1 0)

/-- **Lemma 3.** All the pairs that are compatible for one `D` are given by one rational shear. -/
theorem common_shear (hu : ev u = 1) {D : Matrix (Fin 2) (Fin 2) R} (hD : D.det ≠ 0)
    (hDT : D * (repT u).1 = (repT u).1 * D) {e₀ : ℤ} (he₀ : e₀ = 1 ∨ e₀ = -1) {x₀ y₀ : Word}
    (h₀ : Compat u D e₀ x₀ y₀) (hc : (m x₀).1 1 0 ≠ 0) :
    ∃ t : ℚ, ∀ (e : ℤ) (x y : Word), (e = 1 ∨ e = -1) → Compat u D e x y → Rel t e (m x) (m y) := by
  have hT : Compat u D 1 wT wT := by
    unfold Compat; simpa [rep, wT] using hDT
  have mT : m wT = matT := by simp [m, wT]
  have key : ∀ (e : ℤ) (x y : Word), Compat u D e x y →
      (m y).1 0 0 + (m y).1 1 1 = e * ((m x).1 0 0 + (m x).1 1 1) ∧ (m y).1 1 0 = e * (m x).1 1 0 := by
    intro e x y h
    have h1 := h.trace u ev hu hD
    have h2 := (h.mul u hT).trace u ev hu hD
    refine ⟨h1, ?_⟩
    simp only [map_mul, mT, mul_e, matT00, matT01, matT10, matT11] at h2
    linarith
  obtain ⟨k1, k2⟩ := key _ _ _ h₀
  have hcq : ((m x₀).1 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
  have e0sq : (e₀ : ℚ) * e₀ = 1 := by rcases he₀ with h | h <;> simp [h]
  refine ⟨(e₀ * (m y₀).1 0 0 - (m x₀).1 0 0) / (m x₀).1 1 0, ?_⟩
  set t : ℚ := (e₀ * (m y₀).1 0 0 - (m x₀).1 0 0) / (m x₀).1 1 0 with ht
  have ha0 : ((m y₀).1 0 0 : ℚ) = e₀ * ((m x₀).1 0 0 + t * (m x₀).1 1 0) := by
    rw [ht]; field_simp; linear_combination (-(m y₀).1 0 0 : ℚ) * e0sq
  have hc0 : ((m y₀).1 1 0 : ℚ) = e₀ * (m x₀).1 1 0 := by exact_mod_cast k2
  have hd0 : ((m y₀).1 1 1 : ℚ) = e₀ * ((m x₀).1 1 1 - t * (m x₀).1 1 0) := by
    have : ((m y₀).1 0 0 + (m y₀).1 1 1 : ℚ) = e₀ * ((m x₀).1 0 0 + (m x₀).1 1 1) := by exact_mod_cast k1
    linear_combination this - ha0
  have hb0 : ((m y₀).1 0 1 : ℚ) =
      e₀ * ((m x₀).1 0 1 + t * ((m x₀).1 1 1 - (m x₀).1 0 0) - t ^ 2 * (m x₀).1 1 0) := by
    have d1 : ((m x₀).1 0 0 * (m x₀).1 1 1 - (m x₀).1 0 1 * (m x₀).1 1 0 : ℚ) = 1 := by
      have := (m x₀).2; rw [Matrix.det_fin_two] at this; exact_mod_cast this
    have d2 : ((m y₀).1 0 0 * (m y₀).1 1 1 - (m y₀).1 0 1 * (m y₀).1 1 0 : ℚ) = 1 := by
      have := (m y₀).2; rw [Matrix.det_fin_two] at this; exact_mod_cast this
    rw [ha0, hc0, hd0] at d2
    have e0ne : (e₀ : ℚ) ≠ 0 := by rcases he₀ with h | h <;> simp [h]
    have : (e₀ * (m x₀).1 1 0 : ℚ) * ((m y₀).1 0 1 -
        e₀ * ((m x₀).1 0 1 + t * ((m x₀).1 1 1 - (m x₀).1 0 0) - t ^ 2 * (m x₀).1 1 0)) = 0 := by
      linear_combination d1 - d2 +
        (((m x₀).1 0 0 + t * (m x₀).1 1 0) * ((m x₀).1 1 1 - t * (m x₀).1 1 0) -
         (m x₀).1 1 0 * ((m x₀).1 0 1 + t * ((m x₀).1 1 1 - (m x₀).1 0 0) - t ^ 2 * (m x₀).1 1 0)) * e0sq
    have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero e0ne hcq)
    linarith
  intro e x y he h
  have esq : (e : ℚ) * e = 1 := by rcases he with h | h <;> simp [h]
  obtain ⟨j1, j2⟩ := key _ _ _ h
  have p1 := (key _ _ _ (h₀.mul u h)).1
  have p2 := (key _ _ _ ((h₀.mul u hT).mul u h)).1
  simp only [map_mul, mT, mul_e, matT00, matT01, matT10, matT11] at p1 p2
  have q1 : ((m y).1 0 0 + (m y).1 1 1 : ℚ) = e * ((m x).1 0 0 + (m x).1 1 1) := by exact_mod_cast j1
  have q2 : ((m y).1 1 0 : ℚ) = e * (m x).1 1 0 := by exact_mod_cast j2
  have r1 := congrArg (Int.cast : ℤ → ℚ) p1
  have r2 := congrArg (Int.cast : ℤ → ℚ) p2
  push_cast at r1 r2
  rw [ha0, hb0, hc0, hd0] at r1
  rw [ha0, hb0, hc0, hd0] at r2
  have hd : ((m y).1 1 1 : ℚ) = e * ((m x).1 1 1 - t * (m x).1 1 0) := by
    have : ((m x₀).1 1 0 : ℚ) * ((m y).1 1 1 - e * ((m x).1 1 1 - t * (m x).1 1 0)) = 0 := by
      have z : (e₀ : ℚ) * (((m x₀).1 1 0 : ℚ) * ((m y).1 1 1 - e * ((m x).1 1 1 - t * (m x).1 1 0))) = 0 := by
        linear_combination r2 - r1 - (e₀ * ((m x₀).1 0 0 + t * (m x₀).1 1 0) : ℚ) * q2
      have e0ne : (e₀ : ℚ) ≠ 0 := by rcases he₀ with h | h <;> simp [h]
      exact (mul_eq_zero.mp z).resolve_left e0ne
    have := (mul_eq_zero.mp this).resolve_left hcq
    linarith
  have ha : ((m y).1 0 0 : ℚ) = e * ((m x).1 0 0 + t * (m x).1 1 0) := by linear_combination q1 - hd
  refine ⟨ha, ?_, q2, hd⟩
  have z : (e₀ * (m x₀).1 1 0 : ℚ) * ((m y).1 0 1 -
      e * ((m x).1 0 1 + t * ((m x).1 1 1 - (m x).1 0 0) - t ^ 2 * (m x).1 1 0)) = 0 := by
    rw [ha, q2, hd] at r1
    linear_combination r1
  have e0ne : (e₀ : ℚ) ≠ 0 := by rcases he₀ with h | h <;> simp [h]
  have := (mul_eq_zero.mp z).resolve_left (mul_ne_zero e0ne hcq)
  linarith

end Rep

/-! ## The group `Γ_t` and the classes -/

theorem inv00 (x : SLZ) : (x⁻¹).1 0 0 = x.1 1 1 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
theorem inv01 (x : SLZ) : (x⁻¹).1 0 1 = -x.1 0 1 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
theorem inv10 (x : SLZ) : (x⁻¹).1 1 0 = -x.1 1 0 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
theorem inv11 (x : SLZ) : (x⁻¹).1 1 1 = x.1 0 0 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
theorem one00 : (1 : SLZ).1 0 0 = 1 := rfl
theorem one01 : (1 : SLZ).1 0 1 = 0 := rfl
theorem one10 : (1 : SLZ).1 1 0 = 0 := rfl
theorem one11 : (1 : SLZ).1 1 1 = 1 := rfl
theorem neg_e (x : SLZ) (i j : Fin 2) : (-x).1 i j = -(x.1 i j) := rfl

theorem det_e (x : SLZ) : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 := by
  have := x.2; rwa [Matrix.det_fin_two] at this

/-- `Γ_t`: the integer matrices `x` such that `T^t x T^(-t)` is an integer matrix. -/
def Gam (t : ℚ) : Subgroup SLZ where
  carrier := {x | ∃ z : SLZ, Rel t 1 x z}
  one_mem' := ⟨1, by constructor <;> simp only [one00, one01, one10, one11] <;> push_cast <;> ring⟩
  mul_mem' := by
    rintro x y ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z * w, ?_⟩
    constructor <;> simp only [mul_e] <;> push_cast <;>
      simp only [hz.a, hz.b, hz.c, hz.d, hw.a, hw.b, hw.c, hw.d] <;> push_cast <;> ring
  inv_mem' := by
    rintro x ⟨z, hz⟩
    refine ⟨z⁻¹, ?_⟩
    constructor <;> simp only [inv00, inv01, inv10, inv11] <;> push_cast
    · rw [hz.d]; push_cast; ring
    · rw [hz.b]; push_cast; ring
    · rw [hz.c]; push_cast; ring
    · rw [hz.a]; push_cast; ring

theorem matT_zpow (i : ℤ) : (matT ^ i).1 0 0 = 1 ∧ (matT ^ i).1 0 1 = i ∧ (matT ^ i).1 1 0 = 0 ∧
    (matT ^ i).1 1 1 = 1 := by
  induction i using Int.induction_on with
  | zero => simp [one00, one01, one10, one11]
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih
    rw [zpow_add_one]; simp only [mul_e, matT00, matT01, matT10, matT11, a, b, c, d]
    refine ⟨by ring, by push_cast; ring, by ring, by ring⟩
  | pred n ih =>
    obtain ⟨a, b, c, d⟩ := ih
    rw [zpow_sub_one]; simp only [mul_e, inv00, inv01, inv10, inv11, matT00, matT01, matT10, matT11, a, b, c, d]
    refine ⟨by ring, by push_cast; ring, by ring, by ring⟩

theorem matT_mem (t : ℚ) : matT ∈ Gam t :=
  ⟨matT, by constructor <;> simp only [matT00, matT01, matT10, matT11] <;> push_cast <;> ring⟩

theorem neg_one_mem (t : ℚ) : (-1 : SLZ) ∈ Gam t :=
  ⟨-1, by constructor <;> simp only [neg_e, one00, one01, one10, one11] <;> push_cast <;> ring⟩

/-- Trace `0`, `±1` or `±2`: the elliptic and parabolic elements, and `±1`. -/
def Small (x : SLZ) : Prop := |x.1 0 0 + x.1 1 1| ≤ 2

/-- A brick: `y` is `x` read backwards, up to powers of `T` on both sides and up to the sign. -/
def Brick (x y : SLZ) : Prop :=
  ∃ i j : ℤ, y = matT ^ i * tau x * matT ^ j ∨ y = -(matT ^ i * tau x * matT ^ j)

theorem Rel.mem {t : ℚ} {e : ℤ} (he : e = 1 ∨ e = -1) {x y : SLZ} (h : Rel t e x y) :
    x ∈ Gam t ∧ tau y ∈ Gam t := by
  have h1 : ∃ z : SLZ, Rel t 1 x z := by
    rcases he with rfl | rfl
    · exact ⟨y, h⟩
    · refine ⟨-y, ?_⟩
      constructor <;> simp only [neg_e] <;> push_cast
      · rw [h.a]; push_cast; ring
      · rw [h.b]; push_cast; ring
      · rw [h.c]; push_cast; ring
      · rw [h.d]; push_cast; ring
  have h2 : Rel t e (tau y) (tau x) := by
    have esq : (e : ℚ) * e = 1 := by rcases he with h | h <;> simp [h]
    constructor <;> simp only [tau00, tau01, tau10, tau11] <;> rw [h.c]
    · rw [h.d]; linear_combination (-(x.1 1 1) : ℚ) * esq
    · rw [h.b, h.a, h.d]; linear_combination (-(x.1 0 1) : ℚ) * esq
    · linear_combination (-(x.1 1 0) : ℚ) * esq
    · rw [h.a]; linear_combination (-(x.1 0 0) : ℚ) * esq
  refine ⟨h1, ?_⟩
  rcases he with rfl | rfl
  · exact ⟨tau x, h2⟩
  · refine ⟨-tau x, ?_⟩
    constructor <;> simp only [neg_e] <;> push_cast
    · rw [h2.a]; push_cast; ring
    · rw [h2.b]; push_cast; ring
    · rw [h2.c]; push_cast; ring
    · rw [h2.d]; push_cast; ring

section Classes
variable {A : Type*} [CommGroup A] {Γ : Subgroup SLZ} (χ : Γ →* A)

/-- One factor: `x` and `tau y` have the same class. -/
theorem factor_class (hT : matT ∈ Γ) (hn : (-1 : SLZ) ∈ Γ) (hχ : ∀ x : Γ, Small x.1 → χ x = 1)
    {t : ℚ} {e : ℤ} (he : e = 1 ∨ e = -1) {x y : SLZ} (h : Rel t e x y) (hb : Brick x y ∨ Small x)
    (hx : x ∈ Γ) (hy : tau y ∈ Γ) : χ ⟨x, hx⟩ = χ ⟨tau y, hy⟩ := by
  have htr : y.1 0 0 + y.1 1 1 = e * (x.1 0 0 + x.1 1 1) := by
    have : ((y.1 0 0 + y.1 1 1 : ℤ) : ℚ) = ((e * (x.1 0 0 + x.1 1 1) : ℤ) : ℚ) := by
      push_cast; rw [h.a, h.d]; ring
    exact_mod_cast this
  have small_case : Small x → χ ⟨x, hx⟩ = χ ⟨tau y, hy⟩ := by
    intro hs
    rw [hχ ⟨x, hx⟩ hs, hχ ⟨tau y, hy⟩]
    unfold Small at *
    simp only [tau00, tau11]
    rw [add_comm, htr, abs_mul]
    rcases he with rfl | rfl <;> simpa using hs
  rcases hb with ⟨i, j, hij⟩ | hs
  swap
  · exact small_case hs
  by_cases hc : x.1 1 0 = 0
  · apply small_case
    have hd := det_e x
    rw [hc, mul_zero, sub_zero] at hd
    unfold Small
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
  · have hcq : y.1 1 0 = e * x.1 1 0 := by exact_mod_cast h.c
    obtain ⟨a1, b1, c1, d1⟩ := matT_zpow i
    obtain ⟨a2, b2, c2, d2⟩ := matT_zpow j
    -- the exponents are opposite
    have hs : i + j = 0 := by
      rcases hij with hy' | hy' <;> rw [hy'] at htr hcq <;>
        simp only [neg_e, mul_e, a1, b1, c1, d1, a2, b2, c2, d2, tau00, tau01, tau10, tau11] at htr hcq <;>
        rcases he with rfl | rfl
      · have : (i + j) * x.1 1 0 = 0 := by linear_combination htr
        exact (mul_eq_zero.mp this).resolve_right hc
      · exfalso; apply hc; linarith
      · exfalso; apply hc; linarith
      · have : (i + j) * x.1 1 0 = 0 := by linear_combination -htr
        exact (mul_eq_zero.mp this).resolve_right hc
    have hj : i = -j := by linarith
    have tT : ∀ k : ℤ, tau (matT ^ k) = matT ^ k := by
      intro k; obtain ⟨a, b, c, d⟩ := matT_zpow k
      apply Subtype.ext; ext r s
      fin_cases r <;> fin_cases s <;> simp [a, b, c, d]
    have tn : ∀ z : SLZ, tau (-z) = -tau z := by
      intro z; apply Subtype.ext; ext r s
      fin_cases r <;> fin_cases s <;> simp [neg_e]
    let τT : Γ := ⟨matT, hT⟩
    let X : Γ := ⟨x, hx⟩
    rcases hij with hy' | hy'
    · have : (⟨tau y, hy⟩ : Γ) = τT ^ j * X * (τT ^ j)⁻¹ := by
        apply Subtype.ext
        change tau y = matT ^ j * x * (matT ^ j)⁻¹
        rw [hy', tau_mul, tau_mul, tau_tau, tT, tT, hj, zpow_neg, mul_assoc]
      rw [this, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
    · have : (⟨tau y, hy⟩ : Γ) = ⟨-1, hn⟩ * (τT ^ j * X * (τT ^ j)⁻¹) := by
        apply Subtype.ext
        change tau y = -1 * (matT ^ j * x * (matT ^ j)⁻¹)
        rw [hy', tn, tau_mul, tau_mul, tau_tau, tT, tT, hj, zpow_neg, neg_one_mul, mul_assoc]
      have h1 : χ ⟨-1, hn⟩ = 1 := hχ _ (by unfold Small; simp only [neg_e, one00, one11]; norm_num)
      rw [this, map_mul, h1, one_mul, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
end Classes

section Main
variable {R : Type*} [CommRing R] [IsDomain R] (u : Rˣ) (ev : R →+* ℤ)

/-- A list of pairs of words, all compatible for the same `D`; each pair is a brick or has a small first term. -/
def Simple (D : Matrix (Fin 2) (Fin 2) R) (L : List (Word × Word)) : Prop :=
  ∀ p ∈ L, (∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Compat u D e p.1 p.2) ∧ (Brick (m p.1) (m p.2) ∨ Small (m p.1))

def left (L : List (Word × Word)) : Word := (L.map Prod.fst).prod
def right (L : List (Word × Word)) : Word := (L.map Prod.snd).prod

omit [IsDomain R] in
theorem Simple.compat {D : Matrix (Fin 2) (Fin 2) R} {L : List (Word × Word)} (h : Simple u D L) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Compat u D e (left L) (right L) := by
  induction L with
  | nil => exact ⟨1, Or.inl rfl, by simp [Compat, left, right]⟩
  | cons p L ih =>
    obtain ⟨e, he, h1⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨⟨e', he', h2⟩, _⟩ := h p List.mem_cons_self
    refine ⟨e' * e, ?_, ?_⟩
    · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp
    · simpa [left, right] using h2.mul u h1

omit [IsDomain R] in
/-- **Theorem 5, general form.** `Γ` is any group that contains `T`, `-1`, and the two terms (the second one reversed)
of every compatible pair. `χ` is any homomorphism to a commutative group that kills the elements of trace `0`, `±1`, `±2`. -/
theorem same_class_general {D : Matrix (Fin 2) (Fin 2) R} {t : ℚ}
    (hrel : ∀ (e : ℤ) (x y : Word), (e = 1 ∨ e = -1) → Compat u D e x y → Rel t e (m x) (m y))
    {A : Type*} [CommGroup A] {Γ : Subgroup SLZ} (χ : Γ →* A) (hT : matT ∈ Γ) (hn : (-1 : SLZ) ∈ Γ)
    (hG : ∀ (e : ℤ) (x y : Word), (e = 1 ∨ e = -1) → Compat u D e x y → m x ∈ Γ ∧ tau (m y) ∈ Γ)
    (hχ : ∀ x : Γ, Small x.1 → χ x = 1) (L : List (Word × Word)) (h : Simple u D L)
    (hx : m (left L) ∈ Γ) (hy : tau (m (right L)) ∈ Γ) :
    χ ⟨m (left L), hx⟩ = χ ⟨tau (m (right L)), hy⟩ := by
  induction L with
  | nil =>
    congr 1; apply Subtype.ext
    simp only [left, right, List.map_nil, List.prod_nil, map_one]
    apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp
  | cons p L ih =>
    have hL : Simple u D L := fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨e, he, h1⟩ := hL.compat u
    obtain ⟨⟨e', he', h2⟩, hb⟩ := h p List.mem_cons_self
    obtain ⟨g1, g2⟩ := hG _ _ _ he h1
    obtain ⟨g3, g4⟩ := hG _ _ _ he' h2
    have k1 := ih hL g1 g2
    have k2 := factor_class χ hT hn hχ he' (hrel _ _ _ he' h2) hb g3 g4
    have e1 : (⟨m (left (p :: L)), hx⟩ : Γ) = ⟨m p.1, g3⟩ * ⟨m (left L), g1⟩ := by
      apply Subtype.ext; simp [left]
    have e2 : (⟨tau (m (right (p :: L))), hy⟩ : Γ) = ⟨tau (m (right L)), g2⟩ * ⟨tau (m p.2), g4⟩ := by
      apply Subtype.ext; simp [right, tau_mul]
    rw [e1, e2, map_mul, map_mul, k1, k2, mul_comm]

/-- **Theorem 5.** Let `(g, h)` be a product of bricks and of pairs with a first term of trace `0`, `±1`, `±2`,
all compatible for the same `D`, with a nonzero lower left entry. Then `h = ± T^t g T^(-t)` for a rational `t`, and every
homomorphism from `Γ_t` to a commutative group that kills the elements of trace `0`, `±1`, `±2`
takes the same value at `g` and at `h` reversed. -/
theorem same_class (hu : ev u = 1) {D : Matrix (Fin 2) (Fin 2) R} (hD : D.det ≠ 0)
    (hDT : D * (repT u).1 = (repT u).1 * D) (L : List (Word × Word)) (h : Simple u D L)
    (hc : (m (left L)).1 1 0 ≠ 0) :
    ∃ (t : ℚ) (e : ℤ), (e = 1 ∨ e = -1) ∧ Rel t e (m (left L)) (m (right L)) ∧
      ∃ (hx : m (left L) ∈ Gam t) (hy : tau (m (right L)) ∈ Gam t),
        ∀ (A : Type) [CommGroup A] (χ : Gam t →* A), (∀ x : Gam t, Small x.1 → χ x = 1) →
          χ ⟨m (left L), hx⟩ = χ ⟨tau (m (right L)), hy⟩ := by
  obtain ⟨e, he, hg⟩ := h.compat u
  obtain ⟨t, ht⟩ := common_shear u ev hu hD hDT he hg hc
  have hr := ht _ _ _ he hg
  refine ⟨t, e, he, hr, (hr.mem he).1, (hr.mem he).2, ?_⟩
  intro A _ χ hχ
  exact same_class_general u ht χ (matT_mem t) (neg_one_mem t)
    (fun e x y he h => (ht e x y he h).mem he) hχ L h _ _
end Main

/-! ## Words read backwards -/

/-- The word read backwards. -/
def bwHom : Word →* Wordᵐᵒᵖ := FreeGroup.lift (fun b => MulOpposite.op (FreeGroup.of b))
def bw (w : Word) : Word := (bwHom w).unop

theorem bw_mul (x y : Word) : bw (x * y) = bw y * bw x := by simp [bw]
theorem bw_one : bw 1 = 1 := by simp [bw]
theorem bw_inv (x : Word) : bw x⁻¹ = (bw x)⁻¹ := by simp [bw]
theorem bw_of (b : Bool) : bw (FreeGroup.of b) = FreeGroup.of b := by simp [bw, bwHom]
theorem bw_S : bw wS = wS := bw_of _
theorem bw_T : bw wT = wT := bw_of _
theorem bw_zpow (n : ℤ) : bw (wT ^ n) = wT ^ n := by
  have : bwHom (wT ^ n) = MulOpposite.op (wT ^ n) := by
    rw [map_zpow]; have h : bwHom wT = MulOpposite.op wT := by simp [bwHom, wT]
    rw [h, ← MulOpposite.op_zpow]
  simp [bw, this]
theorem bw_bw (x : Word) : bw (bw x) = x := by
  induction x using FreeGroup.induction_on with
  | one => simp [bw_one]
  | of b => simp [bw_of]
  | inv_of b _ => simp [bw_inv, bw_of]
  | mul x y hx hy => rw [bw_mul, bw_mul, hx, hy]

theorem m_S : m wS = matS := by simp [m, wS]
theorem m_T : m wT = matT := by simp [m, wT]
theorem m_Tz (n : ℤ) : m (wT ^ n) = matT ^ n := by rw [map_zpow, m_T]

theorem tau_one : tau 1 = 1 := by
  apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp
theorem tau_inv (x : SLZ) : tau x⁻¹ = (tau x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← tau_mul, mul_inv_cancel, tau_one]

theorem m_bw (w : Word) : m (bw w) = tau (m w) := by
  have hof : ∀ b, m (bw (FreeGroup.of b)) = tau (m (FreeGroup.of b)) := by
    intro b; rw [bw_of]
    apply Subtype.ext; ext r s
    cases b <;> fin_cases r <;> fin_cases s <;> simp [m, matS, matT, tau]
  induction w using FreeGroup.induction_on with
  | one => simp [bw_one, tau_one]
  | of b => exact hof b
  | inv_of b h => rw [bw_inv, map_inv, h, map_inv, tau_inv]
  | mul x y hx hy => rw [bw_mul, map_mul, map_mul, tau_mul, hx, hy]

section Moves
variable {R : Type*} [CommRing R] [IsDomain R] (u : Rˣ) (ev : R →+* ℤ)

omit [IsDomain R] in
theorem uv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp

omit [IsDomain R] in
theorem rep_S : rep u wS = repS := by simp [rep, wS]
omit [IsDomain R] in
theorem rep_T : rep u wT = repT u := by simp [rep, wT]

/-- The matrix that turns "read backwards" into the transpose. -/
def Rm : Matrix (Fin 2) (Fin 2) R :=
  !![(u : R) - ((u⁻¹ : Rˣ) : R), 1; 1, -((u : R) - ((u⁻¹ : Rˣ) : R))]

omit [IsDomain R] in
theorem rep_bw (w : Word) : (rep u (bw w)).1 * Rm u = Rm u * (rep u w).1ᵀ := by
  have huv := uv u
  have hof : ∀ b, (rep u (bw (FreeGroup.of b))).1 * Rm u = Rm u * (rep u (FreeGroup.of b)).1ᵀ := by
    intro b; rw [bw_of]
    cases b
    · rw [show FreeGroup.of false = wS from rfl, rep_S]
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [repS, Rm, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [show FreeGroup.of true = wT from rfl, rep_T]
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [repT, Rm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring_nf
  induction w using FreeGroup.induction_on with
  | one => simp [bw_one]
  | of b => exact hof b
  | inv_of b h =>
    rw [bw_inv, map_inv, map_inv]
    have h1 : ((rep u (bw (FreeGroup.of b)))⁻¹).1 * (rep u (bw (FreeGroup.of b))).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : (rep u (FreeGroup.of b)).1ᵀ * ((rep u (FreeGroup.of b))⁻¹).1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
    calc _ = ((rep u (bw (FreeGroup.of b)))⁻¹).1 * (Rm u * (rep u (FreeGroup.of b)).1ᵀ) *
              ((rep u (FreeGroup.of b))⁻¹).1ᵀ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = _ := by rw [← h, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  | mul x y hx hy =>
    rw [bw_mul, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_assoc, hx, ← Matrix.mul_assoc, hy, Matrix.mul_assoc, Matrix.transpose_mul]

omit [IsDomain R] in
theorem ev_inv (hu : ev u = 1) : ev ((u⁻¹ : Rˣ) : R) = 1 := by
  have h : ev (((u⁻¹ : Rˣ) : R) * (u : R)) = 1 := by simp
  rwa [map_mul, hu, mul_one] at h

omit [IsDomain R] in
theorem Rm_det (hu : ev u = 1) : (Rm u).det ≠ 0 := by
  intro h
  have := congrArg ev h
  simp [Rm, Matrix.det_fin_two, hu, ev_inv u ev hu] at this

theorem cancel_right {M N K : Matrix (Fin 2) (Fin 2) R} (hK : K.det ≠ 0) (h : M * K = N * K) : M = N := by
  have h1 : K.det • M = K.det • N := by
    have := congrArg (· * K.adjugate) h
    simpa [Matrix.mul_assoc, Matrix.mul_adjugate] using this
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hK this

theorem trace_bw (hu : ev u = 1) (w : Word) : (rep u (bw w)).1.trace = (rep u w).1.trace := by
  have h := rep_bw u w
  have hR := Rm_det u ev hu
  apply mul_left_cancel₀ hR
  calc (Rm u).det * (rep u (bw w)).1.trace = ((rep u (bw w)).1 * Rm u * (Rm u).adjugate).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (Rm u).det * (rep u w).1.trace := by
        rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]

/-- If `(x, y)` is compatible for `D`, then `(y backwards, x backwards)` is compatible for the same `D`. -/
theorem Compat.bw (hu : ev u = 1) {D : Matrix (Fin 2) (Fin 2) R} (hDT : D * (repT u).1 = (repT u).1 * D)
    {e : ℤ} (he : e = 1 ∨ e = -1) {x y : Word} (h : Compat u D e x y) : Compat u D e (bw y) (bw x) := by
  -- `D` behaves like a symmetric matrix
  have hsym : D * Rm u = Rm u * Dᵀ := by
    have huv := uv u
    have h00 := congrFun (congrFun hDT 0) 0
    have h01 := congrFun (congrFun hDT 0) 1
    simp [repT, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have hr : D 1 0 = 0 := by linear_combination -h00
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · rw [hr]; linear_combination h01
    · rw [hr]; linear_combination -h01
    · linear_combination (0 : R) * hr
  unfold Compat at *
  apply cancel_right (Rm_det u ev hu)
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul] at ht
  calc D * (rep u (Obstruction.bw x)).1 * Rm u = D * Rm u * (rep u x).1ᵀ := by
        rw [Matrix.mul_assoc, rep_bw, ← Matrix.mul_assoc]
    _ = Rm u * (Dᵀ * (rep u x).1ᵀ) := by rw [hsym, Matrix.mul_assoc]
    _ = Rm u * ((e : R) • ((rep u y).1ᵀ * Dᵀ)) := by
        congr 1
        have h1 : (e : R) * e = 1 := by rcases he with rfl | rfl <;> simp
        rw [ht, smul_smul, h1, one_smul]
    _ = _ := by
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← rep_bw, Matrix.mul_assoc, ← hsym, Matrix.smul_mul,
          Matrix.mul_assoc]

/-! ### Move 2 (Theorem 6.8 of Lawrence and Rosenstein) -/

/-- The matrix `D` of move 2, from the word `q`. -/
def D2 (q : Word) : Matrix (Fin 2) (Fin 2) R :=
  (rep u q).1.trace • (repT u).1 - (rep u (q * wT⁻¹)).1.trace • 1
def E2 (q : Word) : Matrix (Fin 2) (Fin 2) R :=
  (rep u q).1.trace • (repT u).1 - (rep u (q * wT)).1.trace • 1

omit [IsDomain R] in
theorem inv_e {x : Matrix.SpecialLinearGroup (Fin 2) R} :
    (x⁻¹).1 0 0 = x.1 1 1 ∧ (x⁻¹).1 0 1 = -x.1 0 1 ∧ (x⁻¹).1 1 0 = -x.1 1 0 ∧ (x⁻¹).1 1 1 = x.1 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; exact ⟨rfl, rfl, rfl, rfl⟩

omit [IsDomain R] in
theorem D2_key (q : Word) : D2 u q = (rep u q).1 * E2 u q * (rep u q).1 := by
  have huv := uv u
  have hd : (rep u q).1 0 0 * (rep u q).1 1 1 - (rep u q).1 0 1 * (rep u q).1 1 0 = 1 := by
    have := (rep u q).2; rwa [Matrix.det_fin_two] at this
  obtain ⟨i1, i2, i3, i4⟩ := inv_e (x := repT u)
  have t0 : (repT u).1 0 0 = u := rfl
  have t1 : (repT u).1 0 1 = 1 := rfl
  have t2 : (repT u).1 1 0 = 0 := rfl
  have t3 : (repT u).1 1 1 = ((u⁻¹ : Rˣ) : R) := rfl
  unfold D2 E2
  rw [map_mul, map_mul, map_inv, rep_T]
  simp only [Matrix.trace_fin_two, mul_e, i1, i2, i3, i4, t0, t1, t2, t3]
  generalize (rep u q).1 = X at *
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, t0, t1, t2, t3]
  · linear_combination (((X 0 0 + X 1 1) * (((u⁻¹ : Rˣ) : R)) - (X 0 0 * u + X 1 0 + X 1 1 * ((u⁻¹ : Rˣ) : R)))) * hd
  · linear_combination (-(X 0 0 + X 1 1)) * hd
  · ring
  · linear_combination (((X 0 0 + X 1 1) * (u : R) - (X 0 0 * u + X 1 0 + X 1 1 * ((u⁻¹ : Rˣ) : R)))) * hd

omit [IsDomain R] in
theorem D2_det (hu : ev u = 1) (q : Word) (hc : (m q).1 1 0 ≠ 0) : (D2 u q).det ≠ 0 := by
  intro h
  have h1 := congrArg ev h
  obtain ⟨i1, i2, i3, i4⟩ := inv_e (x := repT u)
  have t0 : (repT u).1 0 0 = u := rfl
  have t1 : (repT u).1 0 1 = 1 := rfl
  have t2 : (repT u).1 1 0 = 0 := rfl
  have t3 : (repT u).1 1 1 = ((u⁻¹ : Rˣ) : R) := rfl
  unfold D2 at h1
  rw [map_mul, map_inv, rep_T] at h1
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h1
  simp only [mul_e, i1, i2, i3, i4, t0, t1, t2, t3] at h1
  simp [Matrix.det_fin_two, t0, t1, t2, t3, ev_rep u ev hu, hu, ev_inv u ev hu] at h1
  exact hc h1

omit [IsDomain R] in
theorem comm_T (a b : R) (k : ℤ) : (a • (repT u).1 - b • 1) * (rep u (wT ^ k)).1 =
    (rep u (wT ^ k)).1 * (a • (repT u).1 - b • 1) := by
  have h : (repT u).1 * (rep u (wT ^ k)).1 = (rep u (wT ^ k)).1 * (repT u).1 := by
    rw [map_zpow, rep_T, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_self_zpow, mul_zpow_self]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]

/-- `D` and `E` are the same for `q` and for `q` read backwards. -/
theorem D2_bw (hu : ev u = 1) (q : Word) : D2 u (bw q) = D2 u q ∧ E2 u (bw q) = E2 u q := by
  have h1 : ∀ k : Word, bw k = k → (rep u (bw q * k)).1.trace = (rep u (q * k)).1.trace := by
    intro k hk
    have : bw q * k = bw (k * q) := by rw [bw_mul, hk]
    rw [this, trace_bw u ev hu, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]
  unfold D2 E2
  rw [h1 _ bw_T, h1 wT⁻¹ (by rw [bw_inv, bw_T]), trace_bw u ev hu]
  exact ⟨rfl, rfl⟩

/-- The two readings of a word. -/
def rd (b : Bool) (q : Word) : Word := if b then bw q else q

/-- **Lemma 6.** For `A`, `B` equal to `q` or to `q` read backwards, `A T^k B⁻¹` and `A⁻¹ T^k B` are compatible. -/
theorem block_compat (hu : ev u = 1) (q : Word) (a b : Bool) (k : ℤ) :
    Compat u (D2 u q) 1 (rd a q * wT ^ k * (rd b q)⁻¹) ((rd a q)⁻¹ * wT ^ k * rd b q) := by
  have key : ∀ c, D2 u q = (rep u (rd c q)).1 * E2 u q * (rep u (rd c q)).1 := by
    intro c; cases c
    · exact D2_key u q
    · have := D2_key u (bw q); rwa [(D2_bw u ev hu q).1, (D2_bw u ev hu q).2] at this
  have c1 : ∀ x : Word, (rep u x).1 * (rep u x⁻¹).1 = 1 := by
    intro x; rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]; rfl
  have c2 : ∀ x : Word, (rep u x⁻¹).1 * (rep u x).1 = 1 := by
    intro x; rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hE : E2 u q * (rep u (wT ^ k)).1 = (rep u (wT ^ k)).1 * E2 u q := comm_T u _ _ k
  unfold Compat
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Int.cast_one, one_smul]
  have L1 : D2 u q * (rep u (rd a q)⁻¹).1 = (rep u (rd a q)).1 * E2 u q := by
    rw [key a, Matrix.mul_assoc, c1, Matrix.mul_one]
  have L2 : (rep u (rd b q)⁻¹).1 * D2 u q = E2 u q * (rep u (rd b q)).1 := by
    rw [key b, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, Matrix.one_mul]
  calc D2 u q * ((rep u (rd a q)⁻¹).1 * (rep u (wT ^ k)).1 * (rep u (rd b q)).1)
      = D2 u q * (rep u (rd a q)⁻¹).1 * (rep u (wT ^ k)).1 * (rep u (rd b q)).1 := by
        simp only [Matrix.mul_assoc]
    _ = (rep u (rd a q)).1 * (E2 u q * (rep u (wT ^ k)).1) * (rep u (rd b q)).1 := by
        rw [L1]; simp only [Matrix.mul_assoc]
    _ = (rep u (rd a q)).1 * (rep u (wT ^ k)).1 * (E2 u q * (rep u (rd b q)).1) := by
        rw [hE]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← L2]; simp only [Matrix.mul_assoc]

/-- A block of move 2: reading of `n`, reading of `-n`, the number in the middle, and the number after the block. -/
abbrev Blk := Bool × Bool × ℤ × ℤ

/-- The pairs of a block. -/
def blkPairs (q : Word) (B : Blk) : List (Word × Word) :=
  let A := rd B.1 q; let C := rd (!B.2.1) q
  [(A * wT ^ B.2.2.1 * A⁻¹, A⁻¹ * wT ^ B.2.2.1 * A), (A * C⁻¹, A⁻¹ * C), (wT ^ B.2.2.2, wT ^ B.2.2.2)]

theorem small_T (k : ℤ) : Small (matT ^ k) := by
  obtain ⟨a, _, _, d⟩ := matT_zpow k
  unfold Small; rw [a, d]; norm_num

theorem small_conj (x y : SLZ) (h : Small y) : Small (x * y * x⁻¹) := by
  unfold Small at *
  have : (x * y * x⁻¹).1 0 0 + (x * y * x⁻¹).1 1 1 = y.1 0 0 + y.1 1 1 := by
    simp only [mul_e, inv00, inv01, inv10, inv11]
    linear_combination (y.1 0 0 + y.1 1 1) * det_e x
  rwa [this]

omit [IsDomain R] in
theorem compat_T (a b : R) (k : ℤ) : Compat u (a • (repT u).1 - b • 1) 1 (wT ^ k) (wT ^ k) := by
  unfold Compat; rw [comm_T, Int.cast_one, one_smul]

/-- **Proposition 7.** The pairs of all the blocks of a move 2 form a simple list. -/
theorem blk_simple (hu : ev u = 1) (q : Word) (Bs : List Blk) :
    Simple u (D2 u q) (Bs.flatMap (blkPairs q)) := by
  intro p hp
  obtain ⟨B, _, hB⟩ := List.mem_flatMap.mp hp
  simp only [blkPairs, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · refine ⟨⟨1, Or.inl rfl, block_compat u ev hu q B.1 B.1 _⟩, Or.inr ?_⟩
    rw [map_mul, map_mul, map_inv, m_Tz]; exact small_conj _ _ (small_T _)
  · refine ⟨⟨1, Or.inl rfl, ?_⟩, ?_⟩
    · have := block_compat u ev hu q B.1 (!B.2.1) 0
      simpa using this
    · by_cases h : B.1 = !B.2.1
      · right; simp only [h, mul_inv_cancel, map_one]
        unfold Small; rw [one00, one11]; norm_num
      · left; refine ⟨0, 0, Or.inl ?_⟩
        have e1 : bw (rd B.1 q) = rd (!B.2.1) q := by
          rcases h1 : B.1 <;> rcases h2 : B.2.1 <;> simp_all [rd, bw_bw]
        have e2 : bw (rd (!B.2.1) q) = rd B.1 q := by rw [← e1, bw_bw]
        rw [zpow_zero, one_mul, mul_one, ← m_bw, bw_mul, bw_inv, e1, e2]
  · exact ⟨⟨1, Or.inl rfl, compat_T u _ _ _⟩, Or.inr (by rw [m_Tz]; exact small_T _)⟩

/-! ### From sequences of integers to words -/

/-- The word `S T^(n₁) S ⋯ S T^(n_r) S` of a sequence. -/
def W : List ℤ → Word
  | [] => wS
  | n :: l => wS * wT ^ n * W l

theorem W_append (l : List ℤ) (n : ℤ) (l' : List ℤ) : W (l ++ n :: l') = W l * wT ^ n * W l' := by
  induction l with
  | nil => simp [W]
  | cons a l ih => simp only [List.cons_append, W, ih, mul_assoc]

theorem W_reverse (l : List ℤ) : W l.reverse = bw (W l) := by
  induction l with
  | nil => simp [W, bw_S]
  | cons a l ih => rw [List.reverse_cons, W_append, ih, W, W, bw_mul, bw_mul, bw_S, bw_zpow, mul_assoc]

/-- Two words with the same matrix up to the sign. -/
def PM (x y : Word) : Prop := ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (rep u x).1 = (e : R) • (rep u y).1

omit [IsDomain R] in
theorem PM.refl (x : Word) : PM u x x := ⟨1, Or.inl rfl, by simp⟩
omit [IsDomain R] in
theorem PM.mul {x y x' y' : Word} (h : PM u x y) (h' : PM u x' y') : PM u (x * x') (y * y') := by
  obtain ⟨e, he, h⟩ := h; obtain ⟨e', he', h'⟩ := h'
  refine ⟨e * e', ?_, ?_⟩
  · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp
  · rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, h, h',
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rfl

omit [IsDomain R] in
theorem PM.m (hu : ev u = 1) {x y : Word} (h : PM u x y) : m x = m y ∨ m x = -m y := by
  obtain ⟨e, he, h⟩ := h
  have h1 : ∀ i j, (Obstruction.m x).1 i j = e * (Obstruction.m y).1 i j := by
    intro i j
    have := congrArg ev (congrFun (congrFun h i) j)
    simpa [ev_rep u ev hu] using this
  rcases he with rfl | rfl
  · left; apply Subtype.ext; ext i j; simpa using h1 i j
  · right; apply Subtype.ext; ext i j; rw [neg_e]; simpa using h1 i j

omit [IsDomain R] in
/-- The sequence `n*` (reversed, signs changed) gives the inverse matrix, up to the sign. -/
theorem W_star (l : List ℤ) : PM u (W (l.map (-·)).reverse) (W l)⁻¹ := by
  have hS : PM u wS wS⁻¹ := by
    refine ⟨-1, Or.inr rfl, ?_⟩
    obtain ⟨i1, i2, i3, i4⟩ := inv_e (x := (repS : Matrix.SpecialLinearGroup (Fin 2) R))
    rw [map_inv, rep_S]; ext i j
    have s0 : (repS : Matrix.SpecialLinearGroup (Fin 2) R).1 0 0 = 0 := rfl
    have s1 : (repS : Matrix.SpecialLinearGroup (Fin 2) R).1 0 1 = -1 := rfl
    have s2 : (repS : Matrix.SpecialLinearGroup (Fin 2) R).1 1 0 = 1 := rfl
    have s3 : (repS : Matrix.SpecialLinearGroup (Fin 2) R).1 1 1 = 0 := rfl
    rw [Matrix.smul_apply]
    fin_cases i <;> fin_cases j
    · change repS.1 0 0 = _ • (repS⁻¹).1 0 0; rw [i1, s0, s3]; simp
    · change repS.1 0 1 = _ • (repS⁻¹).1 0 1; rw [i2, s1]; simp
    · change repS.1 1 0 = _ • (repS⁻¹).1 1 0; rw [i3, s2]; simp
    · change repS.1 1 1 = _ • (repS⁻¹).1 1 1; rw [i4, s0, s3]; simp
  induction l with
  | nil => simpa [W] using hS
  | cons a l ih =>
    rw [List.map_cons, List.reverse_cons, W_append, W, W, mul_inv_rev, mul_inv_rev, ← mul_assoc]
    refine PM.mul u (PM.mul u ih ?_) hS
    rw [← zpow_neg]; exact PM.refl u _

/-- A sequence, or the same sequence reversed. -/
def arrow (b : Bool) (l : List ℤ) : List ℤ := if b then l.reverse else l
/-- `n*`. -/
def star (l : List ℤ) : List ℤ := (l.map (-·)).reverse
/-- The block `(n, k, -n)` of Theorem 6.8, where `n` and `-n` can be reversed (independently). -/
def block (n : List ℤ) (B : Bool × Bool × ℤ) : List ℤ := arrow B.1 n ++ B.2.2 :: arrow B.2.1 (n.map (-·))
/-- Blocks joined by integers `d`. -/
def join {β : Type} (f : β → List ℤ) : β → List (ℤ × β) → List ℤ
  | b, [] => f b
  | b, (d, b') :: L => f b ++ d :: join f b' L
def joinW {β : Type} (F : β → Word) : β → List (ℤ × β) → Word
  | b, [] => F b
  | b, (d, b') :: L => F b * wT ^ d * joinW F b' L

omit [IsDomain R] in
theorem join_PM {β : Type} {f : β → List ℤ} {F : β → Word} (h : ∀ b, PM u (W (f b)) (F b)) (b : β)
    (L : List (ℤ × β)) : PM u (W (join f b L)) (joinW F b L) := by
  induction L generalizing b with
  | nil => exact h b
  | cons p L ih =>
    obtain ⟨d, b'⟩ := p
    rw [join, W_append, joinW]
    exact PM.mul u (PM.mul u (h b) (PM.refl u _)) (ih b')

omit [IsDomain R] in
theorem block_PM (n : List ℤ) (B : Bool × Bool × ℤ) :
    PM u (W (block n B)) (rd B.1 (W n) * wT ^ B.2.2 * (rd (!B.2.1) (W n))⁻¹) := by
  obtain ⟨a, b, k⟩ := B
  rw [block, W_append]
  refine PM.mul u (PM.mul u ?_ (PM.refl u _)) ?_
  · cases a
    · exact PM.refl u _
    · change PM u (W n.reverse) (bw (W n)); rw [W_reverse]; exact PM.refl u _
  · cases b
    · have := W_star u n.reverse
      rw [List.map_reverse, List.reverse_reverse, W_reverse] at this
      simpa [arrow, rd] using this
    · simpa [arrow, rd] using W_star u n

omit [IsDomain R] in
theorem block_star_PM (n : List ℤ) (B : Bool × Bool × ℤ) :
    PM u (W (block (star n) B)) ((rd B.1 (W n))⁻¹ * wT ^ B.2.2 * rd (!B.2.1) (W n)) := by
  obtain ⟨a, b, k⟩ := B
  rw [block, W_append]
  have hn : (star n).map (-·) = n.reverse := by simp [star]
  refine PM.mul u (PM.mul u ?_ (PM.refl u _)) ?_
  · cases a
    · simpa [arrow, rd, star] using W_star u n
    · have := W_star u n.reverse
      rw [List.map_reverse, List.reverse_reverse, W_reverse] at this
      simpa [arrow, rd, star] using this
  · rw [hn]; cases b
    · change PM u (W n.reverse) (bw (W n)); rw [W_reverse]; exact PM.refl u _
    · change PM u (W n.reverse.reverse) (W n); rw [List.reverse_reverse]; exact PM.refl u _

/-- **The conclusion of the test.** `h = ± T^t g T^(-t)` for a rational `t`, and `g` and `h` reversed cannot be separated by
a homomorphism from `Γ_t` to a commutative group that kills the elements of trace `0`, `±1`, `±2`. -/
def SameClass (g h : SLZ) : Prop :=
  ∃ (t : ℚ) (e : ℤ), (e = 1 ∨ e = -1) ∧ Rel t e g h ∧ ∃ (hx : g ∈ Gam t) (hy : tau h ∈ Gam t),
    ∀ (A : Type) [CommGroup A] (χ : Gam t →* A), (∀ x : Gam t, Small x.1 → χ x = 1) →
      χ ⟨g, hx⟩ = χ ⟨tau h, hy⟩

theorem tau_neg (z : SLZ) : tau (-z) = -tau z := by
  apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [neg_e]

theorem chi_neg {t : ℚ} {A : Type} [CommGroup A] (χ : Gam t →* A) (hχ : ∀ x : Gam t, Small x.1 → χ x = 1)
    (x : SLZ) (hx : x ∈ Gam t) (hx' : -x ∈ Gam t) : χ ⟨-x, hx'⟩ = χ ⟨x, hx⟩ := by
  have : (⟨-x, hx'⟩ : Gam t) = ⟨-1, neg_one_mem t⟩ * ⟨x, hx⟩ := by
    apply Subtype.ext; change -x = -1 * x; rw [neg_one_mul]
  rw [this, map_mul, hχ ⟨-1, neg_one_mem t⟩ (by unfold Small; simp only [neg_e, one00, one11]; norm_num), one_mul]

theorem neg_mem' {t : ℚ} {x : SLZ} (hx : x ∈ Gam t) : -x ∈ Gam t := by
  have := (Gam t).mul_mem (neg_one_mem t) hx; rwa [neg_one_mul] at this

theorem SameClass.neg_left {g h : SLZ} (H : SameClass g h) : SameClass (-g) h := by
  obtain ⟨t, e, he, hr, hx, hy, H⟩ := H
  refine ⟨t, -e, by rcases he with rfl | rfl <;> simp, ?_, neg_mem' hx, hy, ?_⟩
  · constructor <;> simp only [neg_e] <;> push_cast
    · rw [hr.a]; ring
    · rw [hr.b]; ring
    · rw [hr.c]; ring
    · rw [hr.d]; ring
  · intro A _ χ hχ; rw [chi_neg χ hχ g hx]; exact H A χ hχ

theorem SameClass.neg_right {g h : SLZ} (H : SameClass g h) : SameClass g (-h) := by
  obtain ⟨t, e, he, hr, hx, hy, H⟩ := H
  refine ⟨t, -e, by rcases he with rfl | rfl <;> simp, ?_, hx, by rw [tau_neg]; exact neg_mem' hy, ?_⟩
  · constructor <;> simp only [neg_e] <;> push_cast
    · rw [hr.a]; ring
    · rw [hr.b]; ring
    · rw [hr.c]; ring
    · rw [hr.d]; ring
  · intro A _ χ hχ
    have : (⟨tau (-h), by rw [tau_neg]; exact neg_mem' hy⟩ : Gam t) = ⟨-tau h, neg_mem' hy⟩ :=
      Subtype.ext (tau_neg h)
    rw [this, chi_neg χ hχ _ hy]; exact H A χ hχ

theorem SameClass.of_pm {g h g' h' : SLZ} (H : SameClass g' h') (h1 : g = g' ∨ g = -g') (h2 : h = h' ∨ h = -h') :
    SameClass g h := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact H
  · exact H.neg_right
  · exact H.neg_left
  · exact H.neg_left.neg_right

/-- The blocks, each with the integer that follows it (`0` for the last one). -/
def toBlk : (Bool × Bool × ℤ) → List (ℤ × (Bool × Bool × ℤ)) → List Blk
  | b, [] => [(b.1, b.2.1, b.2.2, 0)]
  | b, (d, b') :: L => (b.1, b.2.1, b.2.2, d) :: toBlk b' L

theorem left_append (L L' : List (Word × Word)) : left (L ++ L') = left L * left L' := by simp [left]
theorem right_append (L L' : List (Word × Word)) : right (L ++ L') = right L * right L' := by simp [right]

theorem left_blk (q : Word) (b : Bool × Bool × ℤ) (L : List (ℤ × (Bool × Bool × ℤ))) :
    left ((toBlk b L).flatMap (blkPairs q)) =
      joinW (fun B => rd B.1 q * wT ^ B.2.2 * (rd (!B.2.1) q)⁻¹) b L := by
  induction L generalizing b with
  | nil => simp [toBlk, blkPairs, left, joinW, mul_assoc]
  | cons p L ih =>
    obtain ⟨d, b'⟩ := p
    rw [toBlk, List.flatMap_cons, left_append, ih, joinW]
    simp [blkPairs, left, mul_assoc]

theorem right_blk (q : Word) (b : Bool × Bool × ℤ) (L : List (ℤ × (Bool × Bool × ℤ))) :
    right ((toBlk b L).flatMap (blkPairs q)) =
      joinW (fun B => (rd B.1 q)⁻¹ * wT ^ B.2.2 * rd (!B.2.1) q) b L := by
  induction L generalizing b with
  | nil => simp [toBlk, blkPairs, right, joinW, mul_assoc]
  | cons p L ih =>
    obtain ⟨d, b'⟩ := p
    rw [toBlk, List.flatMap_cons, right_append, ih, joinW]
    simp [blkPairs, right, mul_assoc]

/-- Equal up to the sign. -/
def Pm (x y : SLZ) : Prop := x = y ∨ x = -y
theorem Pm.mul {x y x' y' : SLZ} (h : Pm x y) (h' : Pm x' y') : Pm (x * x') (y * y') := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Pm]
theorem Pm.symm {x y : SLZ} (h : Pm x y) : Pm y x := by rcases h with rfl | rfl <;> simp [Pm]
theorem Pm.trans {x y z : SLZ} (h : Pm x y) (h' : Pm y z) : Pm x z := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Pm]
theorem Pm.inv {x y : SLZ} (h : Pm x y) : Pm x⁻¹ y⁻¹ := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; rw [inv_eq_iff_mul_eq_one]; simp

/-- A matrix with lower left entry `0` is a power of `T`, up to the sign. -/
theorem of_c_zero (x : SLZ) (h : x.1 1 0 = 0) : ∃ k : ℤ, Pm x (matT ^ k) := by
  have hd := det_e x
  rw [h, mul_zero, sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨a, d⟩ | ⟨a, d⟩
  · refine ⟨x.1 0 1, Or.inl ?_⟩
    obtain ⟨p, q, r, s⟩ := matT_zpow (x.1 0 1)
    generalize matT ^ (x.1 0 1) = y at *
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [a, d, h, p, q, r, s]
  · refine ⟨-x.1 0 1, Or.inr ?_⟩
    obtain ⟨p, q, r, s⟩ := matT_zpow (-x.1 0 1)
    generalize matT ^ (-x.1 0 1) = y at *
    apply Subtype.ext; ext i j; rw [neg_e]; fin_cases i <;> fin_cases j <;> simp [a, d, h, p, q, r, s]

/-- If the sequence `n` gives a power of `T`, move 2 does not change the matrix, up to the sign. -/
theorem move2_degenerate (hu : ev u = 1) (n : List ℤ) (B : Bool × Bool × ℤ) (L : List (ℤ × (Bool × Bool × ℤ)))
    (hq : (m (W n)).1 1 0 = 0) :
    Pm (m (W (join (block n) B L))) (m (W (join (block (star n)) B L))) := by
  have p1 := (join_PM u (block_PM u n) B L).m u ev hu
  have p2 := (join_PM u (block_star_PM u n) B L).m u ev hu
  refine Pm.trans p1 (Pm.trans ?_ (Pm.symm p2))
  obtain ⟨k, hk⟩ := of_c_zero _ hq
  have hr : ∀ b, Pm (m (rd b (W n))) (matT ^ k) := by
    intro b; cases b
    · exact hk
    · have tT : tau (matT ^ k) = matT ^ k := by rw [← m_Tz, ← m_bw, bw_zpow]
      change Pm (m (bw (W n))) _
      rw [m_bw]
      rcases hk with h | h <;> rw [h]
      · rw [tT]; exact Or.inl rfl
      · rw [tau_neg, tT]; exact Or.inr rfl
  have hb : ∀ C : Bool × Bool × ℤ, Pm (m (rd C.1 (W n) * wT ^ C.2.2 * (rd (!C.2.1) (W n))⁻¹))
      (m ((rd C.1 (W n))⁻¹ * wT ^ C.2.2 * rd (!C.2.1) (W n))) := by
    intro C
    have e1 : Pm (m (rd C.1 (W n) * wT ^ C.2.2 * (rd (!C.2.1) (W n))⁻¹)) (matT ^ C.2.2) := by
      rw [map_mul, map_mul, map_inv, m_Tz]
      have := Pm.mul (Pm.mul (hr C.1) (Or.inl rfl : Pm (matT ^ C.2.2) (matT ^ C.2.2))) (hr (!C.2.1)).inv
      rwa [← zpow_neg, ← zpow_add, ← zpow_add, add_right_comm, add_neg_cancel, zero_add] at this
    have e2 : Pm (m ((rd C.1 (W n))⁻¹ * wT ^ C.2.2 * rd (!C.2.1) (W n))) (matT ^ C.2.2) := by
      rw [map_mul, map_mul, map_inv, m_Tz]
      have := Pm.mul (Pm.mul (hr C.1).inv (Or.inl rfl : Pm (matT ^ C.2.2) (matT ^ C.2.2))) (hr (!C.2.1))
      rwa [← zpow_neg, ← zpow_add, ← zpow_add, add_right_comm, neg_add_cancel, zero_add] at this
    exact e1.trans e2.symm
  clear p1 p2
  induction L generalizing B with
  | nil => exact hb B
  | cons p L ih =>
    obtain ⟨d, b'⟩ := p
    have h3 := Pm.mul (Pm.mul (hb B) (Or.inl rfl : Pm (m (wT ^ d)) (m (wT ^ d)))) (ih b')
    rwa [← map_mul, ← map_mul, ← map_mul, ← map_mul] at h3

/-- **Move 2 is seen by the test.** `n` is any sequence; `B`, `L` give the directions, the integers `m_j` and the integers `d_j`
of Theorem 6.8 of Lawrence and Rosenstein. The move replaces `n` by `n*` in every block.
If the first sequence gives a knot or a link (numerator not `0`), then the two matrices are equal up to the sign,
or they satisfy the conclusion of the test. -/
theorem move2 (hu : ev u = 1) (n : List ℤ) (B : Bool × Bool × ℤ) (L : List (ℤ × (Bool × Bool × ℤ)))
    (hc : (m (W (join (block n) B L))).1 1 0 ≠ 0) :
    Pm (m (W (join (block n) B L))) (m (W (join (block (star n)) B L))) ∨
      SameClass (m (W (join (block n) B L))) (m (W (join (block (star n)) B L))) := by
  have p1 := (join_PM u (block_PM u n) B L).m u ev hu
  have p2 := (join_PM u (block_star_PM u n) B L).m u ev hu
  by_cases hq : (m (W n)).1 1 0 = 0
  · exact Or.inl (move2_degenerate u ev hu n B L hq)
  · right
    rw [← left_blk] at p1
    rw [← right_blk] at p2
    refine SameClass.of_pm ?_ p1 p2
    refine same_class u ev hu (D2_det u ev hu _ hq) ?_ _ (blk_simple u ev hu (W n) (toBlk B L)) ?_
    · have := comm_T u (rep u (W n)).1.trace (rep u (W n * wT⁻¹)).1.trace 1
      rwa [zpow_one, rep_T] at this
    · intro h0; apply hc
      rcases p1 with h | h <;> rw [h]
      · exact h0
      · rw [neg_e, h0, neg_zero]

/-! ### Move 1 (Theorem 7.10 of Lawrence and Rosenstein) -/

/-- The coefficient `α` of the paper for the word `x`, up to a nonzero factor that is the same for all words:
`(u - 1/u)²` times the upper right entry of `rep x` in a basis where `rep T` is diagonal. -/
def al (x : Word) : R :=
  ((u : R) - ((u⁻¹ : Rˣ) : R)) ^ 2 * (rep u x).1 0 1 +
    ((u : R) - ((u⁻¹ : Rˣ) : R)) * ((rep u x).1 1 1 - (rep u x).1 0 0) - (rep u x).1 1 0

/-- The coefficient `α'` of the paper (`α` with `u` and `1/u` exchanged), up to a nonzero factor that is the same for all words:
the lower left entry of `rep x`. -/
def al' (x : Word) : R := (rep u x).1 1 0

/-- Pivoting pair (Definition 7.7): `α₁' α₂ = α₁ α₂'`. -/
def Pivot (x y : Word) : Prop := al' u x * al u y = al u x * al' u y

/-- The matrix `D` of move 1, from one piece `x`. -/
def D1 (x : Word) : Matrix (Fin 2) (Fin 2) R :=
  let δ := (u : R) - ((u⁻¹ : Rˣ) : R)
  let p := al u x
  let q := -((δ ^ 2 + 1) * al' u x)
  !![δ * p, p - q; 0, δ * q]

omit [IsDomain R] in
theorem D1_T (x : Word) : D1 u x * (repT u).1 = (repT u).1 * D1 u x := by
  have huv := uv u
  unfold D1 repT
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem D1_det (hu : ev u = 1) (hδ : (u : R) - ((u⁻¹ : Rˣ) : R) ≠ 0) (x : Word) (hc : (m x).1 1 0 ≠ 0) :
    (D1 u x).det ≠ 0 := by
  have h1 : al u x ≠ 0 := by
    intro h; apply hc
    have := congrArg ev h
    simp [al, ev_rep u ev hu, hu, ev_inv u ev hu] at this
    exact this
  have h2 : al' u x ≠ 0 := by
    intro h; apply hc
    have := congrArg ev h
    simpa [al', ev_rep u ev hu] using this
  have h3 : ((u : R) - ((u⁻¹ : Rˣ) : R)) ^ 2 + 1 ≠ 0 := by
    intro h
    have := congrArg ev h
    simp [hu, ev_inv u ev hu] at this
  unfold D1
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_zero, sub_zero]
  exact mul_ne_zero (mul_ne_zero hδ h1) (mul_ne_zero hδ (neg_ne_zero.mpr (mul_ne_zero h3 h2)))

/-- **Proposition 8, one piece.** If `(x, y)` is a pivoting pair, `y` and `y` read backwards are compatible for the `D` of `x`. -/
theorem piece_compat (hu : ev u = 1) (x y : Word) (h : Pivot u x y) : Compat u (D1 u x) 1 y (bw y) := by
  unfold Compat
  rw [Int.cast_one, one_smul]
  apply cancel_right (Rm_det u ev hu)
  rw [Matrix.mul_assoc, rep_bw]
  unfold Pivot al al' at h
  unfold D1 Rm al al'
  generalize (rep u x).1 = X at *
  generalize (rep u y).1 = Y at *
  generalize (u : R) - ((u⁻¹ : Rˣ) : R) = δ at *
  have hY : Yᵀ = !![Y 0 0, Y 1 0; Y 0 1, Y 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hY]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination (-(δ ^ 2 + 1)) * h
  · linear_combination (δ ^ 2 + 1) * h
  · ring

/-- The sequence with the pieces in the opposite order. -/
def rjoin : List ℤ → List (ℤ × List ℤ) → List ℤ
  | x, [] => x
  | x, (d, y) :: L => rjoin y L ++ d :: x

theorem W_join (x : List ℤ) (L : List (ℤ × List ℤ)) : W (join id x L) = joinW W x L := by
  induction L generalizing x with
  | nil => rfl
  | cons p L ih => obtain ⟨d, y⟩ := p; rw [join, W_append, joinW, ih]; rfl

theorem bw_rjoin (x : List ℤ) (L : List (ℤ × List ℤ)) :
    bw (W (rjoin x L)) = joinW (fun l => bw (W l)) x L := by
  induction L generalizing x with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨d, y⟩ := p
    rw [rjoin, W_append, bw_mul, bw_mul, bw_zpow, joinW, ih, mul_assoc]

def pcs : List ℤ → List (ℤ × List ℤ) → List (Word × Word)
  | x, [] => [(W x, bw (W x))]
  | x, (d, y) :: L => (W x, bw (W x)) :: (wT ^ d, wT ^ d) :: pcs y L

theorem left_pcs (x : List ℤ) (L : List (ℤ × List ℤ)) : left (pcs x L) = joinW W x L := by
  induction L generalizing x with
  | nil => simp [pcs, left, joinW]
  | cons p L ih => obtain ⟨d, y⟩ := p; rw [joinW, ← ih]; simp [pcs, left, mul_assoc]

theorem right_pcs (x : List ℤ) (L : List (ℤ × List ℤ)) :
    right (pcs x L) = joinW (fun l => bw (W l)) x L := by
  induction L generalizing x with
  | nil => simp [pcs, right, joinW]
  | cons p L ih => obtain ⟨d, y⟩ := p; rw [joinW, ← ih]; simp [pcs, right, mul_assoc]

omit [IsDomain R] in
theorem pcs_simple {D : Matrix (Fin 2) (Fin 2) R} (hD : ∀ d : ℤ, Compat u D 1 (wT ^ d) (wT ^ d))
    (x : List ℤ) (L : List (ℤ × List ℤ)) (h : ∀ y ∈ x :: L.map Prod.snd, Compat u D 1 (W y) (bw (W y))) :
    Simple u D (pcs x L) := by
  have hx : ∀ y : List ℤ, Compat u D 1 (W y) (bw (W y)) →
      (∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Compat u D e (W y) (bw (W y))) ∧
        (Brick (m (W y)) (m (bw (W y))) ∨ Small (m (W y))) :=
    fun y hy => ⟨⟨1, Or.inl rfl, hy⟩, Or.inl ⟨0, 0, Or.inl (by rw [m_bw]; simp)⟩⟩
  induction L generalizing x with
  | nil =>
    intro p hp
    simp only [pcs, List.mem_singleton] at hp
    subst hp; exact hx x (h x (by simp))
  | cons p L ih =>
    obtain ⟨d, y⟩ := p
    intro q hq
    simp only [pcs, List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact hx x (h x (by simp))
    · exact ⟨⟨1, Or.inl rfl, hD d⟩, Or.inr (by rw [m_Tz]; exact small_T _)⟩
    · exact ih y (fun z hz => h z (by simp only [List.map_cons, List.mem_cons] at hz ⊢; tauto)) q hq

/-- **Move 1 is seen by the test.** The pieces `x, y₁, …, y_k` form pivoting pairs, two by two; the move puts them in the
opposite order. (A piece `n` can be `n*` : it is then another piece, see `pivot_star`.) If the first sequence gives a knot or
a link, the first matrix and the second one *reversed* satisfy the conclusion of the test. -/
theorem move1 (hu : ev u = 1) (hδ : (u : R) - ((u⁻¹ : Rˣ) : R) ≠ 0) (x : List ℤ) (L : List (ℤ × List ℤ))
    (hp : ∀ y ∈ x :: L.map Prod.snd, ∀ z ∈ x :: L.map Prod.snd, Pivot u (W y) (W z))
    (hc : (m (W (join id x L))).1 1 0 ≠ 0) :
    SameClass (m (W (join id x L))) (tau (m (W (rjoin x L)))) := by
  -- one piece has a nonzero numerator
  have hex : ∃ y ∈ x :: L.map Prod.snd, (m (W y)).1 1 0 ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hc
    rw [W_join]
    clear hp hc
    induction L generalizing x with
    | nil => exact hno x (by simp)
    | cons p L ih =>
      obtain ⟨d, y⟩ := p
      have h1 := hno x (by simp)
      have h2 := ih y (fun z hz => hno z (by simp only [List.map_cons, List.mem_cons] at hz ⊢; tauto))
      obtain ⟨_, _, c1, d1⟩ := matT_zpow d
      rw [joinW, map_mul, map_mul, m_Tz]
      simp only [mul_e, h1, h2, c1, d1]; ring
  obtain ⟨y, hy, hcy⟩ := hex
  have hT : ∀ d : ℤ, Compat u (D1 u (W y)) 1 (wT ^ d) (wT ^ d) := by
    intro d
    have hcomm : Commute (D1 u (W y)) (repT u).1 := D1_T u _
    unfold Compat
    rw [Int.cast_one, one_smul, map_zpow, rep_T]
    have hinv : Commute (D1 u (W y)) ((repT u)⁻¹).1 := by
      have a1 : (repT u).1 * ((repT u)⁻¹).1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
      have a2 : ((repT u)⁻¹).1 * (repT u).1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
      calc D1 u (W y) * ((repT u)⁻¹).1 = ((repT u)⁻¹).1 * (repT u).1 * D1 u (W y) * ((repT u)⁻¹).1 := by
            rw [a2, Matrix.one_mul]
        _ = ((repT u)⁻¹).1 * (D1 u (W y) * (repT u).1) * ((repT u)⁻¹).1 := by
            rw [D1_T, Matrix.mul_assoc ((repT u)⁻¹).1]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, a1, Matrix.mul_one]
    cases d with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Matrix.SpecialLinearGroup.coe_pow]; exact hcomm.pow_right n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, Matrix.SpecialLinearGroup.coe_pow]; exact hinv.pow_right (n + 1)
  have hs := pcs_simple u hT x L (fun z hz => piece_compat u ev hu _ _ (hp y hy z hz))
  have := same_class u ev hu (D1_det u ev hu hδ _ hcy) (D1_T u _) _ hs (by rw [left_pcs, ← W_join]; exact hc)
  rw [left_pcs, right_pcs, ← W_join, ← bw_rjoin, m_bw] at this
  exact this

omit [IsDomain R] in
/-- Replacing a piece `n` by `n*` does not change the pivoting pairs. -/
theorem pivot_star (l : List ℤ) (y : Word) (h : Pivot u (W l) y) : Pivot u (W (star l)) y := by
  obtain ⟨e, _, he⟩ := W_star u l
  obtain ⟨i1, i2, i3, i4⟩ := inv_e (x := rep u (W l))
  have k : ∀ i j, (rep u (W (star l))).1 i j = (e : R) * ((rep u (W l))⁻¹).1 i j := by
    intro i j
    have := congrFun (congrFun he i) j
    rwa [map_inv] at this
  unfold Pivot al al' at *
  rw [k, k, k, k, i1, i2, i3, i4]
  linear_combination (-(e : R)) * h

/-- **Theorem 5 for smaller groups** (used in note E). `Γ` is any group that contains `T`, `-1`, and the *first* term of every
pair that is compatible for `D`. Nothing else is asked: `Γ` does not need to be stable by the reversal. -/
theorem same_class_small (hu : ev u = 1) {D : Matrix (Fin 2) (Fin 2) R} (hD : D.det ≠ 0)
    (hDT : D * (repT u).1 = (repT u).1 * D) {A : Type*} [CommGroup A] {Γ : Subgroup SLZ} (χ : Γ →* A)
    (hT : matT ∈ Γ) (hn : (-1 : SLZ) ∈ Γ)
    (hG : ∀ (e : ℤ) (x y : Word), (e = 1 ∨ e = -1) → Compat u D e x y → m x ∈ Γ)
    (hχ : ∀ x : Γ, Small x.1 → χ x = 1) (L : List (Word × Word)) (h : Simple u D L)
    (hc : (m (left L)).1 1 0 ≠ 0) :
    ∃ (hx : m (left L) ∈ Γ) (hy : tau (m (right L)) ∈ Γ),
      χ ⟨m (left L), hx⟩ = χ ⟨tau (m (right L)), hy⟩ := by
  obtain ⟨e, he, hg⟩ := h.compat u
  obtain ⟨t, ht⟩ := common_shear u ev hu hD hDT he hg hc
  have hG' : ∀ (e : ℤ) (x y : Word), (e = 1 ∨ e = -1) → Compat u D e x y → m x ∈ Γ ∧ tau (m y) ∈ Γ := by
    intro e x y he h
    refine ⟨hG e x y he h, ?_⟩
    rw [← m_bw]; exact hG e _ _ he (h.bw u ev hu hDT he)
  exact ⟨(hG' e _ _ he hg).1, (hG' e _ _ he hg).2, same_class_general u ht χ hT hn hG' hχ L h _ _⟩
end Moves

/-! ## The variable is a true variable: Laurent polynomials with integer coefficients -/

section Laurent
open LaurentPolynomial

/-- The unit `T` of the Laurent polynomials. -/
noncomputable def uL : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

/-- The value at `1`. -/
noncomputable def evL : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

theorem evL_u : evL uL = 1 := by simp [evL, uL]

theorem uL_ne : ((uL : LaurentPolynomial ℤ) - ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) ≠ 0 := by
  intro h
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) := sub_eq_zero.mp h
  have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h1
  simp at this
  norm_num at this

/-- Move 1, with Laurent polynomials. -/
theorem move1_jones (x : List ℤ) (L : List (ℤ × List ℤ))
    (hp : ∀ y ∈ x :: L.map Prod.snd, ∀ z ∈ x :: L.map Prod.snd, Pivot uL (W y) (W z))
    (hc : (m (W (join id x L))).1 1 0 ≠ 0) :
    SameClass (m (W (join id x L))) (tau (m (W (rjoin x L)))) :=
  move1 uL evL evL_u uL_ne x L hp hc

/-- Move 2, with Laurent polynomials. -/
theorem move2_jones (n : List ℤ) (B : Bool × Bool × ℤ) (L : List (ℤ × (Bool × Bool × ℤ)))
    (hc : (m (W (join (block n) B L))).1 1 0 ≠ 0) :
    Pm (m (W (join (block n) B L))) (m (W (join (block (star n)) B L))) ∨
      SameClass (m (W (join (block n) B L))) (m (W (join (block (star n)) B L))) :=
  move2 uL evL evL_u n B L hc
end Laurent
end Obstruction

#print axioms Obstruction.same_class_general
#print axioms Obstruction.same_class
#print axioms Obstruction.same_class_small
#print axioms Obstruction.move1_jones
#print axioms Obstruction.move2_jones

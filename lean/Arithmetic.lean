import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
/-! Kogiso, Miyamoto, Ren, Wakui, Yanagawa, "Arithmetic on q-deformed rational numbers",
Conjecture 1.2, necessity: for p prime, S_{a/p} = S_{b/p} implies a = b or ab = -1 mod p.
`B c` is the matrix ([c]_q, -q^(c-1); 1, 0) of Morier-Genoud and Ovsienko (c ≥ 1, written c = k+1);
the first column of the product over a negative continued fraction is (R, S). -/
open Polynomial Matrix
namespace QRat

/-- `[k]_q = 1 + q + ... + q^(k-1)` -/
noncomputable def qint (k : ℕ) : ℤ[X] := ∑ i ∈ Finset.range k, X ^ i

/-- the matrix of the digit `c = k+1` -/
noncomputable def B (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] := !![qint (k+1), -X ^ k; 1, 0]

/-- product over the digits `k+1` -/
noncomputable def M (L : List ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] := (L.map B).prod

/-- numerator and denominator of the q-rational -/
noncomputable def R (L : List ℕ) : ℤ[X] := M L 0 0
noncomputable def S (L : List ℕ) : ℤ[X] := M L 1 0

/-- value at q = 1 -/
noncomputable def ev (f : ℤ[X]) : ℤ := f.eval 1
/-- derivative at q = 1 -/
noncomputable def dv (f : ℤ[X]) : ℤ := (derivative f).eval 1

lemma ev_qint (k : ℕ) : ev (qint k) = k := by
  induction k with
  | zero => simp [ev, qint]
  | succ n ih =>
    have h : qint (n+1) = qint n + X ^ n := by simp [qint, Finset.sum_range_succ]
    have : ev (qint (n+1)) = ev (qint n) + 1 := by rw [h]; simp [ev]
    rw [this, ih]; push_cast; ring

lemma dv_qint (k : ℕ) : 2 * dv (qint (k+1)) = (k+1) * k := by
  induction k with
  | zero => simp [dv, qint]
  | succ n ih =>
    have h : qint (n+1+1) = qint (n+1) + X ^ (n+1) := by
      simp [qint, Finset.sum_range_succ]
    have : dv (qint (n+1+1)) = dv (qint (n+1)) + (n+1) := by
      rw [h]; simp [dv]
    rw [this, mul_add, ih]; push_cast; ring

/-- The key relation: `2 M' = l M + M Z - Z M` at q = 1, with `Z = (1,-1;1,0)`, and det = 1. -/
def Good (A : Matrix (Fin 2) (Fin 2) ℤ[X]) : Prop :=
  ∃ l : ℤ, 
    2 * dv (A 0 0) = l * ev (A 0 0) + ev (A 0 1) + ev (A 1 0) ∧
    2 * dv (A 0 1) = l * ev (A 0 1) - ev (A 0 0) - ev (A 0 1) + ev (A 1 1) ∧
    2 * dv (A 1 0) = l * ev (A 1 0) + ev (A 1 0) + ev (A 1 1) - ev (A 0 0) ∧
    2 * dv (A 1 1) = l * ev (A 1 1) - ev (A 1 0) - ev (A 0 1) ∧
    ev (A 0 0) * ev (A 1 1) - ev (A 0 1) * ev (A 1 0) = 1

lemma good_one : Good 1 := ⟨0, by simp [ev, dv]⟩

lemma good_B (k : ℕ) : Good (B k) := by
  refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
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

lemma good_mul {A C : Matrix (Fin 2) (Fin 2) ℤ[X]} (hA : Good A) (hC : Good C) : Good (A * C) := by
  obtain ⟨l, a1, a2, a3, a4, a5⟩ := hA
  obtain ⟨m, c1, c2, c3, c4, c5⟩ := hC
  have e : ∀ i j, ev ((A * C) i j) = ev (A i 0) * ev (C 0 j) + ev (A i 1) * ev (C 1 j) := by
    intro i j; simp [ev, Matrix.mul_apply, Fin.sum_univ_two]
  have d : ∀ i j, dv ((A * C) i j) = dv (A i 0) * ev (C 0 j) + ev (A i 0) * dv (C 0 j)
      + (dv (A i 1) * ev (C 1 j) + ev (A i 1) * dv (C 1 j)) := by
    intro i j; simp [ev, dv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨l + m, ?_, ?_, ?_, ?_, ?_⟩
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

lemma good_M (L : List ℕ) : Good (M L) := by
  induction L with
  | nil => simpa [M] using good_one
  | cons k L ih => simpa [M] using good_mul (good_B k) ih

/-- `2 S'(1) = d - a mod p` where `a d = 1 mod p` : the residue of the fraction is visible in S. -/
theorem slope (L : List ℕ) : ∃ d : ℤ, ev (S L) ∣ ev (R L) * d - 1 ∧
    ev (S L) ∣ 2 * dv (S L) - (d - ev (R L)) := by
  obtain ⟨l, -, -, h, -, h5⟩ := good_M L
  refine ⟨ev (M L 1 1), ⟨ev (M L 0 1), ?_⟩, ⟨l + 1, ?_⟩⟩
  · simp only [S, R]; linear_combination h5
  · simp only [S, R]; linear_combination h

/-- Any modulus: equal denominators force `(a - b)(ab + 1) = 0 mod s`. -/
theorem congruence (L K : List ℕ) (h : S L = S K) :
    ev (S L) ∣ (ev (R L) - ev (R K)) * (ev (R L) * ev (R K) + 1) := by
  obtain ⟨d, ⟨x, hx⟩, ⟨y, hy⟩⟩ := slope L
  obtain ⟨e, ⟨z, hz⟩, ⟨w, hw⟩⟩ := slope K
  rw [← h] at hz hw
  refine ⟨(y - w) * (ev (R L) * ev (R K)) + x * ev (R K) - z * ev (R L), ?_⟩
  linear_combination (ev (R L) * ev (R K)) * hy - (ev (R L) * ev (R K)) * hw
    + ev (R K) * hx - ev (R L) * hz

/-- **Conjecture 1.2, necessity.** `L`, `K` are digit lists of `a/p`, `b/p`. -/
theorem arithmetic_conjecture (p : ℕ) (hp : p.Prime) (L K : List ℕ) (a b : ℤ)
    (hL : ev (R L) = a ∧ ev (S L) = p) (hK : ev (R K) = b ∧ ev (S K) = p) (h : S L = S K) :
    a ≡ b [ZMOD p] ∨ a * b ≡ -1 [ZMOD p] := by
  have c := congruence L K h
  rw [hL.1, hL.2, hK.1] at c
  have c' : p ∣ (a - b).natAbs * (a * b + 1).natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp c
  rcases hp.dvd_mul.mp c' with c | c
  · left; exact (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr c)).symm
  · right
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    rw [sub_neg_eq_add]; exact Int.natCast_dvd.mpr c

/-- Every fraction `a/p` with `a, p ≥ 1` coprime has a digit list. For `a < p` the first digit is `c = 1`,
which is not allowed in the published expansion; the link with the published definition is in `Published.lean`. -/
theorem exists_digits (p : ℕ) : ∀ a : ℕ, 0 < p → 0 < a → Nat.Coprime a p →
    ∃ L, ev (R L) = a ∧ ev (S L) = p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro a hp ha hc
    have step : ∀ (k : ℕ) (L : List ℕ), ev (R (k :: L)) = (k+1) * ev (R L) - ev (S L) ∧
        ev (S (k :: L)) = ev (R L) := by
      intro k L
      have h := ev_qint (k+1)
      simp only [ev] at h
      constructor
      · simp [R, S, M, B, ev, Matrix.mul_apply, Fin.sum_univ_two, h]; ring
      · simp [R, S, M, B, ev, Matrix.mul_apply, Fin.sum_univ_two]
    rcases Nat.lt_or_ge 1 p with h1 | h1
    · -- c = k+1 is the ceiling of a/p, r = c p - a
      have hr0 : a % p ≠ 0 := by
        intro h0
        have hd : p ∣ a := Nat.dvd_of_mod_eq_zero h0
        have := Nat.dvd_gcd hd (dvd_refl p)
        rw [hc] at this
        have := Nat.le_of_dvd one_pos this
        omega
      have hm := Nat.mod_lt a hp
      have hdm := Nat.div_add_mod a p
      have hcop : Nat.Coprime p (p - a % p) := by
        have h2 : Nat.Coprime p (a % p) := by
          have : Nat.gcd p a = 1 := by rw [Nat.gcd_comm]; exact hc
          unfold Nat.Coprime
          rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact this
        exact (Nat.coprime_self_sub_right hm.le).mpr h2
      obtain ⟨L, h3, h4⟩ := ih (p - a % p) (by omega) p (by omega) hp hcop
      refine ⟨(a / p) :: L, ?_, ?_⟩
      · rw [(step _ L).1, h3, h4]
        have : ((p - a % p : ℕ) : ℤ) = p - (a % p : ℕ) := by
          rw [Nat.cast_sub hm.le]
        rw [this]
        have h5 : (a : ℤ) = p * (a / p : ℕ) + (a % p : ℕ) := by exact_mod_cast hdm.symm
        linear_combination -h5
      · rw [(step _ L).2, h3]
    · have : p = 1 := by omega
      subst this
      obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
      refine ⟨[n], ?_, ?_⟩
      · have h := ev_qint (n+1)
        simp only [ev] at h
        simp [R, M, B, ev, h]
      · simp [S, M, B, ev]

end QRat
#print axioms QRat.arithmetic_conjecture
#print axioms QRat.exists_digits
#print axioms QRat.congruence

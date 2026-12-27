/-
A counterexample to Conjecture 7.13 of Lawrence and Rosenstein, "Jones rational coincidences" (arXiv:2105.13897v1).
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

* `same_J`: the sequences [6, 2, 6, 3, 2, 4] (knot 943/173) and [5, 6, 2, 2, 4, 4] (knot 943/196) have the same polynomial `J`.
* `counterexample`: the two knots are different, their polynomials `J` are equal, and no chain of moves joins them.
* `example_6_6`, `example_49`: the type `Move` contains Example 6.6 of the paper (move 1), and gives the first coincidence of the
  list of the paper (move 2).

`J` is the polynomial `(1 d) C (1 0)ᵀ` of the paper, written with the matrices `rep` (see `Paper.lean`); it is the Jones polynomial of
the knot up to a unit, by Theorem 4.2 of the paper. This link is not proved here.
-/
import Pair943

namespace Obstruction
open Matrix LaurentPolynomial

/-- The polynomial of a word: `tr (x T) - u tr x`. -/
noncomputable def J (w : Word) : LaurentPolynomial ℤ :=
  (rep uL (w * wT)).1.trace - (uL : LaurentPolynomial ℤ) * (rep uL w).1.trace

section Poly
variable {R : Type} [CommRing R]

/-- The value at `u` of a list of coefficients. -/
def pe (u : R) : List ℤ → R
  | [] => 0
  | a :: l => a + u * pe u l
def padd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: l' => (a + b) :: padd l l'
def pneg (l : List ℤ) : List ℤ := l.map (-·)
theorem pe_add (u : R) (l l' : List ℤ) : pe u (padd l l') = pe u l + pe u l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp [padd, pe]
  | cons a l ih =>
    cases l' with
    | nil => simp [padd, pe]
    | cons b l' => simp only [padd, pe, ih]; push_cast; ring
theorem pe_neg (u : R) (l : List ℤ) : pe u (pneg l) = -pe u l := by
  induction l with
  | nil => simp [pneg, pe]
  | cons a l ih => simp only [pneg, List.map_cons, pe] at ih ⊢; rw [ih]; push_cast; ring
end Poly

/-- The lower row of `u^N rep x`, for a word with `N` letters `T` and no inverse, as lists of coefficients; the word is read
from left to right. -/
def low : List ℤ × List ℤ → List Bool → List ℤ × List ℤ
  | p, [] => p
  | p, false :: l => low (p.2, pneg p.1) l
  | p, true :: l => low (0 :: 0 :: p.1, padd (0 :: p.1) p.2) l

theorem low_eq (l : List Bool) : ∀ (p : List ℤ × List ℤ) (x : Word) (N : ℕ),
    pe (uL : LaurentPolynomial ℤ) p.1 = (uL : LaurentPolynomial ℤ) ^ N * (rep uL x).1 1 0 →
    pe (uL : LaurentPolynomial ℤ) p.2 = (uL : LaurentPolynomial ℤ) ^ N * (rep uL x).1 1 1 →
    pe (uL : LaurentPolynomial ℤ) (low p l).1 = (uL : LaurentPolynomial ℤ) ^ (N + l.count true) * (rep uL (x * wl l)).1 1 0 ∧
    pe (uL : LaurentPolynomial ℤ) (low p l).2 = (uL : LaurentPolynomial ℤ) ^ (N + l.count true) * (rep uL (x * wl l)).1 1 1 := by
  have huv := uv uL
  induction l with
  | nil => intro p x N h1 h2; simp only [low, wl, mul_one, List.count_nil, add_zero]; exact ⟨h1, h2⟩
  | cons b l ih =>
    intro p x N h1 h2
    have e : x * wl (b :: l) = (x * FreeGroup.of b) * wl l := by rw [wl, mul_assoc]
    cases b
    · have hS : rep uL (FreeGroup.of false) = repS := rep_S uL
      have s0 : (repS : SLR (LaurentPolynomial ℤ)).1 0 0 = 0 := rfl
      have s1 : (repS : SLR (LaurentPolynomial ℤ)).1 0 1 = -1 := rfl
      have s2 : (repS : SLR (LaurentPolynomial ℤ)).1 1 0 = 1 := rfl
      have s3 : (repS : SLR (LaurentPolynomial ℤ)).1 1 1 = 0 := rfl
      have := ih (p.2, pneg p.1) (x * FreeGroup.of false) N
        (by rw [map_mul, mul_e, hS, s0, s2, h2]; ring) (by rw [map_mul, mul_e, hS, s1, s3, pe_neg, h1]; ring)
      rw [e]; simpa [low] using this
    · have hT : rep uL (FreeGroup.of true) = repT uL := rep_T uL
      have t0 : (repT uL).1 0 0 = (uL : LaurentPolynomial ℤ) := rfl
      have t1 : (repT uL).1 0 1 = 1 := rfl
      have t2 : (repT uL).1 1 0 = 0 := rfl
      have t3 : (repT uL).1 1 1 = ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := rfl
      have := ih (0 :: 0 :: p.1, padd (0 :: p.1) p.2) (x * FreeGroup.of true) (N + 1)
        (by rw [map_mul, mul_e, hT, t0, t2]; simp only [pe, h1]; push_cast; ring)
        (by
          rw [map_mul, mul_e, hT, t1, t3, pe_add]; simp only [pe, h1, h2]; push_cast
          linear_combination (-((uL : LaurentPolynomial ℤ) ^ N * (rep uL x).1 1 1)) * huv)
      rw [e, List.count_cons_self, ← add_assoc, add_right_comm]; exact this

theorem J_eq (w : Word) : J w = (rep uL w).1 1 0 +
    (rep uL w).1 1 1 * (((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) - (uL : LaurentPolynomial ℤ)) := by
  have t0 : (repT uL).1 0 0 = (uL : LaurentPolynomial ℤ) := rfl
  have t1 : (repT uL).1 0 1 = 1 := rfl
  have t2 : (repT uL).1 1 0 = 0 := rfl
  have t3 : (repT uL).1 1 1 = ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := rfl
  unfold J
  rw [map_mul, rep_T, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [mul_e, t0, t1, t2, t3]; ring

/-- `u^(N+1) J`, as a list of coefficients. -/
def Jlist (l : List Bool) : List ℤ :=
  let p := low ([], [1]) l
  padd (0 :: p.1) (padd p.2 (pneg (0 :: 0 :: p.2)))

theorem Jlist_eq (l : List Bool) :
    pe (uL : LaurentPolynomial ℤ) (Jlist l) = (uL : LaurentPolynomial ℤ) ^ (l.count true + 1) * J (wl l) := by
  have huv := uv uL
  obtain ⟨h1, h2⟩ := low_eq l ([], [1]) 1 0 (by simp [pe]) (by simp [pe])
  rw [one_mul, zero_add] at h1 h2
  rw [Jlist, J_eq, pe_add, pe_add, pe_neg]
  simp only [pe, h1, h2]; push_cast
  linear_combination (-((uL : LaurentPolynomial ℤ) ^ (l.count true) * (rep uL (wl l)).1 1 1)) * huv

theorem wl_append (l l' : List Bool) : wl (l ++ l') = wl l * wl l' := by
  induction l with
  | nil => simp [wl]
  | cons a l ih => rw [List.cons_append, wl, wl, ih, mul_assoc]
theorem wl_rep (n : ℕ) : wl (List.replicate n true) = wT ^ (n : ℤ) := by
  induction n with
  | zero => simp [wl]
  | succ n ih =>
    rw [List.replicate_succ, wl, ih]; push_cast; rw [zpow_add_one]
    change wT * wT ^ (n : ℤ) = _; rw [← zpow_one_add, ← zpow_add_one, add_comm]
theorem W_lets (l : List ℕ) : W (l.map (fun n : ℕ => (n : ℤ))) = wl (lets l) := by
  have hf : wl [false] = wS := by simp [wl, wS]
  have h : ∀ l : List ℕ, wS * wl (l.flatMap (fun n => List.replicate n true ++ [false])) = W (l.map (fun n : ℕ => (n : ℤ))) := by
    intro l
    induction l with
    | nil => simp [wl, W]
    | cons n l ih => rw [List.flatMap_cons, wl_append, wl_append, wl_rep, hf, List.map_cons, W, ← ih]; group
  rw [← h]; rfl

/-- **The two knots have the same polynomial.** -/
theorem same_J : J (W [6, 2, 6, 3, 2, 4]) = J (W [5, 6, 2, 2, 4, 4]) := by
  have e1 : W [6, 2, 6, 3, 2, 4] = wl L173 := W_lets [6, 2, 6, 3, 2, 4]
  have e2 : W [5, 6, 2, 2, 4, 4] = wl L196 := W_lets [5, 6, 2, 2, 4, 4]
  rw [e1, e2]
  have h : Jlist L173 = Jlist L196 := by decide +kernel
  have c1 : L173.count true = 23 := by decide +kernel
  have c2 : L196.count true = 23 := by decide +kernel
  have h1 := Jlist_eq L173
  have h2 := Jlist_eq L196
  rw [c1] at h1; rw [c2] at h2
  rw [h, h2] at h1
  have hu : (uL : LaurentPolynomial ℤ) ^ 24 ≠ 0 := pow_ne_zero _ uL.ne_zero
  exact (mul_left_cancel₀ hu h1).symm

/-- **The counterexample.** The sequences [6, 2, 6, 3, 2, 4] and [5, 6, 2, 2, 4, 4] present the knots 943/173 and 943/196. They
have the same polynomial. No sequence presents both knots. No chain of moves leads from one knot to the other. -/
theorem counterexample :
    IsKnot [6, 2, 6, 3, 2, 4] 943 173 ∧ IsKnot [5, 6, 2, 2, 4, 4] 943 196 ∧
    J (W [6, 2, 6, 3, 2, 4]) = J (W [5, 6, 2, 2, 4, 4]) ∧
    (¬ ∃ l, IsKnot l 943 173 ∧ IsKnot l 943 196) ∧
    ∀ a b : List ℤ, Relation.ReflTransGen (fun a b => Move a b ∨ Move b a) a b → IsKnot a 943 173 → ¬ IsKnot b 943 196 :=
  ⟨both_knots.1, both_knots.2, same_J, fun ⟨_, h1, h2⟩ => not_knot_of_pres (pres_of_knot h1) h2,
    fun _ _ h ha => no_chain_943 h ha⟩

/-- Example 6.6 of the paper is a move: from 245/137 to 245/142. -/
theorem example_6_6 : Move [2, 3, 0, 2, 3, -1, 2, 3] [2, 3, -1, 2, 3, 0, 2, 3] ∧
    cf [2, 3, 0, 2, 3, -1, 2, 3] = (245, 137) ∧ cf [2, 3, -1, 2, 3, 0, 2, 3] = (245, 142) := by
  refine ⟨?_, by decide, by decide⟩
  refine Move.one [2, 3] [(0, [2, 3]), (-1, [2, 3])] ?_
  intro y hy z hz
  have : ∀ w ∈ ([2, 3] : List ℤ) :: ([(0, [2, 3]), (-1, [2, 3])] : List (ℤ × List ℤ)).map Prod.snd, w = [2, 3] := by simp
  rw [this y hy, this z hz]; exact mul_comm _ _

/-- The first coincidence of the list of the paper, 49/22 and 49/36, up to the mirror image, is a move of the second type. -/
theorem example_49 : Move [-3, 2, -3, 3, -2, 0, 2, -3, 2, -2, 3] [-2, 3, -3, 2, -3, 0, 3, -2, 2, -3, 2] ∧
    IsKnot [-3, 2, -3, 3, -2, 0, 2, -3, 2, -2, 3] 49 (-36) ∧ IsKnot [-2, 3, -3, 2, -3, 0, 3, -2, 2, -3, 2] 49 (-22) := by
  refine ⟨Move.two [-3, 2] (false, false, -3) [(0, (true, true, 2))], ?_, ?_⟩
  · exact ⟨1, Or.inl rfl, by decide, Or.inr (by unfold Int.ModEq; decide)⟩
  · exact ⟨1, Or.inl rfl, by decide, Or.inl (by unfold Int.ModEq; decide)⟩
end Obstruction

#print axioms Obstruction.same_J
#print axioms Obstruction.counterexample
#print axioms Obstruction.example_6_6
#print axioms Obstruction.example_49

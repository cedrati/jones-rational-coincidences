/-
The link with the formulas of the paper of Lawrence and Rosenstein (arXiv:2105.13897v1).
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

The paper uses the matrices `B_n = ([n], i u⁻ⁿ ; i uⁿ, 0)`, with `[n] = (uⁿ - u⁻ⁿ)/(u - u⁻¹)` and `d = i (u⁻¹ - u)`. For the
product `C` of the matrices of a sequence, `α` is the upper left entry of `C`, and `(1 d) C (1 0)ᵀ = C₀₀ + d C₁₀` is the Jones
polynomial of the knot, up to a unit (Theorem 4.2 of the paper).

* `alpha_eq`: `N α = - al`, with `N = (u - 1/u)² + 1`, for every sequence.
* `jones_eq`: `(1 d) C (1 0)ᵀ = J`, exactly, for every sequence.
* `alpha_conj_eq`: `α' = al'`, where `α'` is `α` with `u` and `1/u` exchanged.
* `pivot_iff`: the condition `Pivot` is the condition `α₁' α₂ = α₁ α₂'` of the paper (Definition 7.7).
-/
import Counterexample

namespace Obstruction
open Matrix

section Paper
variable {K : Type} [CommRing K] [IsDomain K] (u : Kˣ) (I : K)

local notation "δ" => ((u : K) - ((u⁻¹ : Kˣ) : K))

/-- The quantum integer `[n]`, defined without division. -/
noncomputable def qn (n : ℤ) : K := (rep u (wT ^ n)).1 0 1

omit [IsDomain K] in
theorem T_entries (n : ℤ) : (rep u (wT ^ n)).1 0 0 = ((u ^ n : Kˣ) : K) ∧ (rep u (wT ^ n)).1 1 0 = 0 ∧
    (rep u (wT ^ n)).1 1 1 = ((u ^ (-n) : Kˣ) : K) ∧ δ * qn u n = ((u ^ n : Kˣ) : K) - ((u ^ (-n) : Kˣ) : K) := by
  have huv := uv u
  have t0 : (repT u).1 0 0 = (u : K) := rfl
  have t1 : (repT u).1 0 1 = 1 := rfl
  have t2 : (repT u).1 1 0 = 0 := rfl
  have t3 : (repT u).1 1 1 = ((u⁻¹ : Kˣ) : K) := rfl
  obtain ⟨i1, i2, i3, i4⟩ := inv_e (x := repT u)
  unfold qn
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih
    have e : rep u (wT ^ ((n : ℤ) + 1)) = rep u (wT ^ (n : ℤ)) * repT u := by rw [zpow_add_one, map_mul, rep_T]
    have p1 : ((u ^ ((n : ℤ) + 1) : Kˣ) : K) = ((u ^ (n : ℤ) : Kˣ) : K) * u := by rw [zpow_add_one]; simp
    have p2 : ((u ^ (-((n : ℤ) + 1)) : Kˣ) : K) = ((u ^ (-(n : ℤ)) : Kˣ) : K) * ((u⁻¹ : Kˣ) : K) := by
      rw [neg_add, ← sub_eq_add_neg, zpow_sub_one]; simp
    rw [e, p1, p2]; simp only [mul_e, a, b, c, t0, t1, t2, t3]
    refine ⟨by ring, by ring, by ring, ?_⟩
    linear_combination ((u⁻¹ : Kˣ) : K) * d
  | pred n ih =>
    obtain ⟨a, b, c, d⟩ := ih
    have e : rep u (wT ^ (-(n : ℤ) - 1)) = rep u (wT ^ (-(n : ℤ))) * (repT u)⁻¹ := by
      rw [zpow_sub_one, map_mul, map_inv, rep_T]
    have p1 : ((u ^ (-(n : ℤ) - 1) : Kˣ) : K) = ((u ^ (-(n : ℤ)) : Kˣ) : K) * ((u⁻¹ : Kˣ) : K) := by rw [zpow_sub_one]; simp
    have p2 : ((u ^ (-(-(n : ℤ) - 1)) : Kˣ) : K) = ((u ^ (-(-(n : ℤ))) : Kˣ) : K) * u := by
      rw [neg_sub, sub_neg_eq_add, add_comm, zpow_add_one, neg_neg]; simp
    rw [e, p1, p2]; simp only [mul_e, i1, i2, i3, i4, a, b, c, t0, t1, t2, t3]
    refine ⟨by ring, by ring, by ring, ?_⟩
    linear_combination (u : K) * d

/-- The matrix `B_n` of the paper. -/
noncomputable def Bn (n : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  !![qn u n, I * ((u ^ (-n) : Kˣ) : K); I * ((u ^ n : Kˣ) : K), 0]

/-- The product of the matrices of a sequence. -/
noncomputable def Cn : List ℤ → Matrix (Fin 2) (Fin 2) K
  | [] => 1
  | n :: l => Bn u I n * Cn l

/-- The constant matrix that links the two sides. -/
def Em : Matrix (Fin 2) (Fin 2) K := !![1, -δ; I * δ, I]

/-- The word `W l` without its first letter. -/
def Vw : List ℤ → Word
  | [] => 1
  | n :: l => wT ^ n * wS * Vw l
theorem W_Vw (l : List ℤ) : W l = wS * Vw l := by
  induction l with
  | nil => simp [W, Vw]
  | cons n l ih => rw [W, Vw, ih]; simp only [mul_assoc]

omit [IsDomain K] in
theorem link (hI : I * I = -1) (l : List ℤ) : Cn u I l * Em u I = Em u I * (rep u (Vw l)).1 := by
  induction l with
  | nil => simp [Cn, Vw]
  | cons n l ih =>
    obtain ⟨a, b, c, d⟩ := T_entries u n
    have key : Bn u I n * Em u I = Em u I * (rep u (wT ^ n * wS)).1 := by
      have s0 : (repS : SLR K).1 0 0 = 0 := rfl
      have s1 : (repS : SLR K).1 0 1 = -1 := rfl
      have s2 : (repS : SLR K).1 1 0 = 1 := rfl
      have s3 : (repS : SLR K).1 1 1 = 0 := rfl
      have q : (rep u (wT ^ n)).1 0 1 = qn u n := rfl
      have e1 : (rep u (wT ^ n * wS)).1 = !![qn u n, -((u ^ n : Kˣ) : K); ((u ^ (-n) : Kˣ) : K), 0] := by
        ext i j
        rw [map_mul, mul_e, rep_S]
        fin_cases i <;> fin_cases j
        · change (rep u (wT ^ n)).1 0 0 * (repS : SLR K).1 0 0 + (rep u (wT ^ n)).1 0 1 * (repS : SLR K).1 1 0 = qn u n
          rw [s0, s2, q]; ring
        · change (rep u (wT ^ n)).1 0 0 * (repS : SLR K).1 0 1 + _ * (repS : SLR K).1 1 1 = -((u ^ n : Kˣ) : K)
          rw [s1, s3, a]; ring
        · change (rep u (wT ^ n)).1 1 0 * (repS : SLR K).1 0 0 + (rep u (wT ^ n)).1 1 1 * (repS : SLR K).1 1 0 = _
          rw [s0, s2, b, c]; change _ = ((u ^ (-n) : Kˣ) : K); ring
        · change (rep u (wT ^ n)).1 1 0 * (repS : SLR K).1 0 1 + _ * (repS : SLR K).1 1 1 = 0; rw [s1, s3, b]; ring
      rw [e1]
      unfold Bn Em
      generalize qn u n = Q at *
      generalize ((u ^ n : Kˣ) : K) = p at *
      generalize ((u ^ (-n) : Kˣ) : K) = r at *
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (r * δ) * hI
      · linear_combination r * hI - d
      · linear_combination (-I) * d
      · ring
    rw [Cn, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, key, Matrix.mul_assoc, Vw, map_mul _ _ (Vw l),
      Matrix.SpecialLinearGroup.coe_mul]

theorem delta_ne_zero (h : ((u : K)) - ((u⁻¹ : Kˣ) : K) ≠ 0) {a b : K} (hab : δ * a = δ * b) : a = b :=
  mul_left_cancel₀ h hab

/-- The entries of `rep (W l)` from those of `rep (Vw l)`. -/
theorem W_entries (l : List ℤ) : (rep u (W l)).1 0 0 = -(rep u (Vw l)).1 1 0 ∧ (rep u (W l)).1 0 1 = -(rep u (Vw l)).1 1 1 ∧
    (rep u (W l)).1 1 0 = (rep u (Vw l)).1 0 0 ∧ (rep u (W l)).1 1 1 = (rep u (Vw l)).1 0 1 := by
  have s0 : (repS : SLR K).1 0 0 = 0 := rfl
  have s1 : (repS : SLR K).1 0 1 = -1 := rfl
  have s2 : (repS : SLR K).1 1 0 = 1 := rfl
  have s3 : (repS : SLR K).1 1 1 = 0 := rfl
  rw [W_Vw, map_mul, rep_S]; simp only [mul_e, s0, s1, s2, s3]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem link_e (hI : I * I = -1) (l : List ℤ) :
    Cn u I l 0 0 + Cn u I l 0 1 * (I * δ) = (rep u (Vw l)).1 0 0 - δ * (rep u (Vw l)).1 1 0 ∧
    -(Cn u I l 0 0 * δ) + Cn u I l 0 1 * I = (rep u (Vw l)).1 0 1 - δ * (rep u (Vw l)).1 1 1 ∧
    Cn u I l 1 0 + Cn u I l 1 1 * (I * δ) = I * δ * (rep u (Vw l)).1 0 0 + I * (rep u (Vw l)).1 1 0 ∧
    -(Cn u I l 1 0 * δ) + Cn u I l 1 1 * I = I * δ * (rep u (Vw l)).1 0 1 + I * (rep u (Vw l)).1 1 1 := by
  have h := link u I hI l
  have e : ∀ i j, (Cn u I l * Em u I) i j = (Em u I * (rep u (Vw l)).1) i j := fun i j => by rw [h]
  have m0 : (Em u I) 0 0 = 1 := rfl
  have m1 : (Em u I) 0 1 = -δ := rfl
  have m2 : (Em u I) 1 0 = I * δ := rfl
  have m3 : (Em u I) 1 1 = I := rfl
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, m0, m1, m2] at e00
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, m0, m1, m3] at e01
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, m0, m2, m3] at e10
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, m1, m2, m3] at e11
  refine ⟨by linear_combination e00, by linear_combination e01, by linear_combination e10, by linear_combination e11⟩

/-- `N α = - al`. -/
theorem alpha_eq (hI : I * I = -1) (l : List ℤ) : (δ ^ 2 + 1) * Cn u I l 0 0 = -al u (W l) := by
  obtain ⟨e00, e01, _, _⟩ := link_e u I hI l
  obtain ⟨w0, w1, w2, w3⟩ := W_entries u l
  unfold al; rw [w0, w1, w2, w3]
  linear_combination e00 - δ * e01

/-- The polynomial `(1 d) C (1 0)ᵀ` of the paper, with `d = i (u⁻¹ - u)`, is `J`, written with the entries of `rep`. -/
theorem jones_eq (hI : I * I = -1) (hN : (δ ^ 2 + 1 : K) ≠ 0) (l : List ℤ) :
    Cn u I l 0 0 + I * (((u⁻¹ : Kˣ) : K) - (u : K)) * Cn u I l 1 0 =
      (rep u (W l * wT)).1.trace - (u : K) * (rep u (W l)).1.trace := by
  have huv := uv u
  obtain ⟨e00, e01, e10, e11⟩ := link_e u I hI l
  obtain ⟨w0, w1, w2, w3⟩ := W_entries u l
  have t0 : (repT u).1 0 0 = (u : K) := rfl
  have t1 : (repT u).1 0 1 = 1 := rfl
  have t2 : (repT u).1 1 0 = 0 := rfl
  have t3 : (repT u).1 1 1 = ((u⁻¹ : Kˣ) : K) := rfl
  apply mul_left_cancel₀ hN
  rw [map_mul, rep_T, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [mul_e, t0, t1, t2, t3, w0, w1, w2, w3]
  linear_combination e00 - δ * e01 - (I * δ) * e10 + (I * δ ^ 2) * e11 -
    (δ ^ 2 * (rep u (Vw l)).1 0 0 + δ * (rep u (Vw l)).1 1 0 - δ ^ 3 * (rep u (Vw l)).1 0 1 - δ ^ 2 * (rep u (Vw l)).1 1 1) * hI

/-- `al` of a word read backwards. -/
theorem al_bw (hN : (δ ^ 2 + 1 : K) ≠ 0) (w : Word) : al u (bw w) = -((δ ^ 2 + 1) * al' u w) := by
  have h := rep_bw u w
  have e : ∀ i j, ((rep u (bw w)).1 * Rm u) i j = (Rm u * (rep u w).1ᵀ) i j := fun i j => by rw [h]
  have r0 : (Rm u) 0 0 = δ := rfl
  have r1 : (Rm u) 0 1 = 1 := rfl
  have r2 : (Rm u) 1 0 = 1 := rfl
  have r3 : (Rm u) 1 1 = -δ := rfl
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, r0, r1, r2, r3] at e00 e01 e10 e11
  apply mul_left_cancel₀ hN
  unfold al al'
  generalize (rep u (bw w)).1 = Y at *
  generalize (rep u w).1 = X at *
  linear_combination (-(δ ^ 2 + 1)) * (δ * e01 + e11)

theorem Cn_append (l l' : List ℤ) : Cn u I (l ++ l') = Cn u I l * Cn u I l' := by
  induction l with
  | nil => simp [Cn]
  | cons n l ih => rw [List.cons_append, Cn, Cn, ih, Matrix.mul_assoc]

section Conj
variable (φ : K →+* K)

/-- The exchange of `u` and `1/u` (which keeps `i`) transposes the product and reverses the sequence. -/
theorem conj_Cn (hφ : φ u = ((u⁻¹ : Kˣ) : K)) (hφI : φ I = I) (hδ : (δ : K) ≠ 0) (l : List ℤ) :
    (Cn u I l).map φ = (Cn u I l.reverse)ᵀ := by
  have hφ' : φ ((u⁻¹ : Kˣ) : K) = u := by
    have : φ ((u : K) * ((u⁻¹ : Kˣ) : K)) = 1 := by simp
    rw [map_mul, hφ] at this
    calc φ ((u⁻¹ : Kˣ) : K) = (u : K) * (((u⁻¹ : Kˣ) : K) * φ ((u⁻¹ : Kˣ) : K)) := by rw [← mul_assoc]; simp
      _ = u := by rw [this, mul_one]
  have hz : ∀ n : ℤ, φ ((u ^ n : Kˣ) : K) = ((u ^ (-n) : Kˣ) : K) := by
    intro n
    have : Units.map (φ : K →* K) u = u⁻¹ := Units.ext hφ
    have h2 := congrArg (fun x : Kˣ => ((x ^ n : Kˣ) : K)) this
    simp only [← map_zpow, inv_zpow'] at h2
    exact h2
  have hq : ∀ n : ℤ, φ (qn u n) = qn u n := by
    intro n
    apply delta_ne_zero u hδ
    have d := (T_entries u n).2.2.2
    have d' := congrArg φ d
    rw [map_mul, map_sub, map_sub, hφ, hφ', hz, hz, neg_neg] at d'
    linear_combination -d' - d
  have hB : ∀ n : ℤ, (Bn u I n).map φ = (Bn u I n)ᵀ := by
    intro n
    ext i j; fin_cases i <;> fin_cases j
    · exact hq n
    · change φ (I * ((u ^ (-n) : Kˣ) : K)) = I * ((u ^ n : Kˣ) : K); rw [map_mul, hφI, hz, neg_neg]
    · change φ (I * ((u ^ n : Kˣ) : K)) = I * ((u ^ (-n) : Kˣ) : K); rw [map_mul, hφI, hz]
    · exact map_zero φ
  induction l with
  | nil => simp [Cn]
  | cons n l ih =>
    rw [Cn, Matrix.map_mul, hB, ih, List.reverse_cons, Cn_append, Matrix.transpose_mul]
    simp [Cn]

/-- `α' = al'`. -/
theorem alpha_conj_eq (hI : I * I = -1) (hN : (δ ^ 2 + 1 : K) ≠ 0) (hφ : φ u = ((u⁻¹ : Kˣ) : K)) (hφI : φ I = I)
    (hδ : (δ : K) ≠ 0) (l : List ℤ) : φ (Cn u I l 0 0) = al' u (W l) := by
  have h : φ (Cn u I l 0 0) = Cn u I l.reverse 0 0 := by
    have := congrFun (congrFun (conj_Cn u I φ hφ hφI hδ l) 0) 0
    simpa using this
  apply mul_left_cancel₀ hN
  rw [h, alpha_eq u I hI, W_reverse, al_bw u hN, neg_neg]

/-- **The pivoting pairs.** `Pivot` is the condition `α₁' α₂ = α₁ α₂'` of Definition 7.7 of the paper. -/
theorem pivot_iff (hI : I * I = -1) (hN : (δ ^ 2 + 1 : K) ≠ 0) (hφ : φ u = ((u⁻¹ : Kˣ) : K)) (hφI : φ I = I)
    (hδ : (δ : K) ≠ 0) (l l' : List ℤ) :
    Pivot u (W l) (W l') ↔ φ (Cn u I l 0 0) * Cn u I l' 0 0 = Cn u I l 0 0 * φ (Cn u I l' 0 0) := by
  have a1 := alpha_eq u I hI l
  have a2 := alpha_eq u I hI l'
  rw [alpha_conj_eq u I φ hI hN hφ hφI hδ, alpha_conj_eq u I φ hI hN hφ hφI hδ]
  unfold Pivot
  constructor
  · intro h; apply mul_left_cancel₀ hN
    linear_combination -h + al' u (W l) * a2 - al' u (W l') * a1
  · intro h
    linear_combination (-(δ ^ 2 + 1)) * h + al' u (W l) * a2 - al' u (W l') * a1
end Conj
end Paper

/-! ## From Laurent polynomials with integer coefficients to a ring that contains `i` -/

section Transfer
variable {K : Type} [CommRing K] [IsDomain K] (u : Kˣ) (ι : LaurentPolynomial ℤ →+* K)

theorem rep_map (hu : ι uL = u) (w : Word) (i j : Fin 2) : ι ((rep uL w).1 i j) = (rep u w).1 i j := by
  have hu' : ι ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = ((u⁻¹ : Kˣ) : K) := by
    have h : ι ((uL : LaurentPolynomial ℤ) * ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) = 1 := by simp
    rw [map_mul, hu] at h
    calc _ = ((u⁻¹ : Kˣ) : K) * ((u : K) * ι ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) := by
          rw [← mul_assoc]; simp
      _ = _ := by rw [h, mul_one]
  have h : (Matrix.SpecialLinearGroup.map ι).comp (rep uL) = rep u := by
    apply FreeGroup.ext_hom; intro b
    cases b
    · have e1 : rep uL (FreeGroup.of false) = repS := rep_S uL
      have e2 : rep u (FreeGroup.of false) = repS := rep_S u
      rw [MonoidHom.comp_apply, e1, e2]
      apply Subtype.ext; ext i j
      change ι (repS.1 i j) = repS.1 i j
      fin_cases i <;> fin_cases j <;> simp [repS]
    · have e1 : rep uL (FreeGroup.of true) = repT uL := rep_T uL
      have e2 : rep u (FreeGroup.of true) = repT u := rep_T u
      rw [MonoidHom.comp_apply, e1, e2]
      apply Subtype.ext; ext i j
      change ι ((repT uL).1 i j) = (repT u).1 i j
      fin_cases i <;> fin_cases j <;> simp [repT, hu, hu']
  have := DFunLike.congr_fun h w
  rw [← this]; rfl

/-- **The two missing links.** Let `K` be a domain that contains the Laurent polynomials with integer coefficients (by `ι`), with
an element `i` of square `-1` and an exchange `φ` of `u` and `1/u` that keeps `i`; for example `ℤ[i][u, 1/u]`. Then, for all
sequences: (1) the polynomial `J` used in `counterexample` is `(1 d) C (1 0)ᵀ`, the polynomial of Theorem 4.2 of the paper;
(2) the condition of the type `Move` is the condition `α₁' α₂ = α₁ α₂'` of Definition 7.7, with the matrices `B_n`. -/
theorem paper_links (hι : Function.Injective ι) (hu : ι uL = u) (I : K) (hI : I * I = -1) (φ : K →+* K)
    (hφ : φ u = ((u⁻¹ : Kˣ) : K)) (hφI : φ I = I) :
    (∀ l : List ℤ, ι (J (W l)) = Cn u I l 0 0 + I * (((u⁻¹ : Kˣ) : K) - (u : K)) * Cn u I l 1 0) ∧
    (∀ l l' : List ℤ, Pivot uL (W l) (W l') ↔ φ (Cn u I l 0 0) * Cn u I l' 0 0 = Cn u I l 0 0 * φ (Cn u I l' 0 0)) := by
  have hu' : ι ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = ((u⁻¹ : Kˣ) : K) := by
    have h : ι ((uL : LaurentPolynomial ℤ) * ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) = 1 := by simp
    rw [map_mul, hu] at h
    calc _ = ((u⁻¹ : Kˣ) : K) * ((u : K) * ι ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) := by
          rw [← mul_assoc]; simp
      _ = _ := by rw [h, mul_one]
  have hδ : (u : K) - ((u⁻¹ : Kˣ) : K) ≠ 0 := by
    intro h; apply uL_ne; apply hι; rw [map_sub, hu, hu', h, map_zero]
  have hN : ((u : K) - ((u⁻¹ : Kˣ) : K)) ^ 2 + 1 ≠ 0 := by
    intro h
    have h1 : ((uL : LaurentPolynomial ℤ) - ((uL⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) ^ 2 + 1 = 0 := by
      apply hι; rw [map_add, map_pow, map_sub, hu, hu', map_one, map_zero, h]
    have := congrArg evL h1
    simp [evL_u, ev_inv uL evL evL_u] at this
  constructor
  · intro l
    rw [jones_eq u I hI hN, J, map_sub, RingHom.map_mul ι, hu, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add, map_add,
      rep_map u ι hu, rep_map u ι hu, rep_map u ι hu, rep_map u ι hu, Matrix.trace_fin_two, Matrix.trace_fin_two]
  · intro l l'
    rw [← pivot_iff u I φ hI hN hφ hφI hδ]
    have a1 : ∀ w, ι (al uL w) = al u w := by
      intro w; unfold al
      simp only [map_add, map_sub, map_mul, map_pow, rep_map u ι hu, hu, hu']
    have a2 : ∀ w, ι (al' uL w) = al' u w := fun w => rep_map u ι hu w 1 0
    unfold Pivot
    rw [← a1, ← a1, ← a2, ← a2, ← map_mul, ← map_mul]
    exact ⟨fun h => by rw [h], fun h => hι h⟩
end Transfer
end Obstruction

#print axioms Obstruction.paper_links

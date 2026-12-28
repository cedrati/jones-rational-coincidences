/-
Le théorème doré (T), assemblé de bout en bout, avec les définitions du dépôt
(`rep`, `m`, `J` de `Obstruction.lean` / `Counterexample.lean`).

  Si `s ≥ 2`, `0 < a < s` et `s ∣ a² + a - 1`, et si `w`, `w'` sont deux mots quelconques dont les matrices
  entières sont `γ_a = (a, * ; s, a*)` et `γ_{a-1} = (a-1, * ; s, (a-1)*)` avec les inverses normalisés
  `0 < a*, (a-1)* < s`, alors `J(w) = u⁻¹ · Σ(w')` exactement, où `Σ(w')` est le coin inférieur gauche de `ρ(w')`.

Ingrédients :
* `Presentation.lean` : `rep_congr` (ρ ne dépend que de la matrice), `exists_word` ;
* `Doree.lean` (note 50) : `golden_vector`, `classical_gg`, `det_prev` ;
* `Twisted.lean` (note 50) : `golden_is_twisted` (lemme A, la formule `Tw`) ;
* ici : la barre sur les mots, l'unitarité pour tous les mots, le lien `Tw` ↔ produit `g U ḡ⁻¹`,
  le passage au corps des fractions, la normalisation.
-/
import Presentation
import NoteA
import Doree
import Twisted
import Mathlib.RingTheory.Localization.FractionRing


namespace Obstruction
namespace Golden
open Matrix

/-! ## 1. La barre sur les mots : `S ↦ S⁻¹`, `T ↦ T⁻¹` -/

/-- La barre `ḡ = ε g ε`, sur les mots. -/
def barW : Word →* Word := FreeGroup.lift (fun b => (FreeGroup.of b)⁻¹)

theorem barW_of (b : Bool) : barW (FreeGroup.of b) = (FreeGroup.of b)⁻¹ := by simp [barW]

theorem barW_barW (w : Word) : barW (barW w) = w := by
  have h : barW.comp barW = MonoidHom.id Word := by
    apply FreeGroup.ext_hom; intro b
    simp [barW_of]
  exact DFunLike.congr_fun h w

section Eps
variable {R : Type*} [CommRing R]

/-- `ε = diag(1, -1)`. -/
def Ez : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]

theorem Ez_sq : (Ez : Matrix (Fin 2) (Fin 2) R) * Ez = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ez, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem Ez_det : (Ez : Matrix (Fin 2) (Fin 2) R).det = -1 := by simp [Ez, det_fin_two]

/-- La conjugaison par `ε`, comme morphisme de `SL₂(R)`. -/
def epsH : Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun X := ⟨Ez * X.1 * Ez, by rw [det_mul, det_mul, X.2, Ez_det]; ring⟩
  map_one' := by apply Subtype.ext; simp [Ez_sq]
  map_mul' X Y := by
    apply Subtype.ext
    show Ez * (X.1 * Y.1) * Ez = (Ez * X.1 * Ez) * (Ez * Y.1 * Ez)
    calc Ez * (X.1 * Y.1) * Ez = Ez * X.1 * 1 * Y.1 * Ez := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Ez * X.1 * (Ez * Ez) * Y.1 * Ez := by rw [Ez_sq]
      _ = (Ez * X.1 * Ez) * (Ez * Y.1 * Ez) := by simp only [Matrix.mul_assoc]

theorem epsH_val (X : Matrix.SpecialLinearGroup (Fin 2) R) : (epsH X).1 = Ez * X.1 * Ez := rfl

theorem rep_of_false (u : Rˣ) : rep u (FreeGroup.of false) = repS := by simp [rep]
theorem rep_of_true (u : Rˣ) : rep u (FreeGroup.of true) = repT u := by simp [rep]

/-- **Lemme B, pour tous les mots** : `ρ_u(ḡ) = ε ρ_{1/u}(g) ε`. -/
theorem rep_barW (u : Rˣ) (w : Word) : rep u (barW w) = epsH (rep u⁻¹ w) := by
  have h : (rep u).comp barW = epsH.comp (rep u⁻¹) := by
    apply FreeGroup.ext_hom; intro b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, barW_of, map_inv]
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, epsH_val, Matrix.SpecialLinearGroup.coe_one]
    cases b
    · rw [rep_of_false, rep_of_false]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [repS, Ez, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · rw [rep_of_true, rep_of_true]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [repT, Ez, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  exact DFunLike.congr_fun h w

/-- Le même énoncé pour les matrices entières : `m(ḡ) = ε m(g) ε`. -/
theorem m_barW (w : Word) : m (barW w) = epsH (m w) := by
  have h : m.comp barW = epsH.comp m := by
    apply FreeGroup.ext_hom; intro b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, barW_of, map_inv]
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, epsH_val, Matrix.SpecialLinearGroup.coe_one]
    cases b
    · rw [m_of_false]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matS, Ez, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · rw [m_of_true]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matT, Ez, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  exact DFunLike.congr_fun h w

/-- Un morphisme d'anneaux qui envoie `u` sur `v` envoie `ρ_u` sur `ρ_v` (copié de la note A). -/
theorem map_rep {S : Type*} [CommRing S] (u : Rˣ) (f : R →+* S) (v : Sˣ) (hf : f u = v) (w : Word) (i j : Fin 2) :
    f ((rep u w).1 i j) = (rep v w).1 i j := by
  have hf' : f ((u⁻¹ : Rˣ) : R) = ((v⁻¹ : Sˣ) : S) := by
    have h1 : f (((u⁻¹ : Rˣ) : R) * (u : R)) = 1 := by simp
    rw [map_mul, hf] at h1
    calc f ((u⁻¹ : Rˣ) : R) = f ((u⁻¹ : Rˣ) : R) * ((v : S) * ((v⁻¹ : Sˣ) : S)) := by simp
      _ = ((v⁻¹ : Sˣ) : S) := by rw [← mul_assoc, h1, one_mul]
  have h : (Matrix.SpecialLinearGroup.map f).comp (rep u) = rep v := by
    apply FreeGroup.ext_hom; intro b
    cases b
    · rw [MonoidHom.comp_apply, rep_of_false, rep_of_false]
      apply Subtype.ext; ext i j
      change f ((repS : Matrix.SpecialLinearGroup (Fin 2) R).1 i j) = (repS : Matrix.SpecialLinearGroup (Fin 2) S).1 i j
      fin_cases i <;> fin_cases j <;> simp [repS]
    · rw [MonoidHom.comp_apply, rep_of_true, rep_of_true]
      apply Subtype.ext; ext i j
      change f ((repT u).1 i j) = (repT v).1 i j
      fin_cases i <;> fin_cases j <;> simp [repT, hf, hf']
  have := DFunLike.congr_fun h w
  rw [← this]; simp

end Eps

/-! ## 2. Sur un corps : unitarité pour tous les mots, et l'identité vectorielle -/

section Field
variable {K : Type*} [Field K] (u : Kˣ)

theorem repS_val : (repS : Matrix.SpecialLinearGroup (Fin 2) K).1 = rS := rfl
theorem repT_val : (repT u).1 = rT (u : K) := by
  show !![(u : K), 1; 0, ((u⁻¹ : Kˣ) : K)] = !![(u : K), 1; 0, (u : K)⁻¹]
  rw [Units.val_inv_eq_inv_val]
theorem repT_inv_val : (repT u⁻¹).1 = rT (u : K)⁻¹ := by
  show !![((u⁻¹ : Kˣ) : K), 1; 0, (((u⁻¹)⁻¹ : Kˣ) : K)] = !![(u : K)⁻¹, 1; 0, ((u : K)⁻¹)⁻¹]
  rw [inv_inv, inv_inv, Units.val_inv_eq_inv_val]

/-- **Lemme C, pour tous les mots** : `ρ_{1/u}(g)ᵀ H ρ_u(g) = H`. -/
theorem unitary (w : Word) : (rep u⁻¹ w).1ᵀ * Hm (u : K) * (rep u w).1 = Hm (u : K) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have gen : ∀ b : Bool, (rep u⁻¹ (FreeGroup.of b)).1ᵀ * Hm (u : K) * (rep u (FreeGroup.of b)).1 = Hm (u : K) := by
    intro b; cases b
    · rw [rep_of_false, rep_of_false, repS_val]; exact unit_S (u : K)
    · rw [rep_of_true, rep_of_true, repT_inv_val, repT_val]; exact unit_T (u : K) hu
  induction w using FreeGroup.induction_on with
  | one => simp
  | of b => exact gen b
  | inv_of b _ =>
    have h := gen b
    rw [map_inv, map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
    set A := (rep u (FreeGroup.of b)).1
    set A' := (rep u⁻¹ (FreeGroup.of b)).1
    have dA : A.det = 1 := (rep u (FreeGroup.of b)).2
    have dA' : A'.det = 1 := (rep u⁻¹ (FreeGroup.of b)).2
    have e1 : (adjugate A')ᵀ * A'ᵀ = 1 := by
      rw [← Matrix.transpose_mul, mul_adjugate, dA', one_smul, Matrix.transpose_one]
    have e2 : A * adjugate A = 1 := by rw [mul_adjugate, dA, one_smul]
    calc (adjugate A')ᵀ * Hm (u : K) * adjugate A
        = (adjugate A')ᵀ * (A'ᵀ * Hm (u : K) * A) * adjugate A := by rw [h]
      _ = ((adjugate A')ᵀ * A'ᵀ) * Hm (u : K) * (A * adjugate A) := by simp only [Matrix.mul_assoc]
      _ = Hm (u : K) := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    calc (rep u⁻¹ y).1ᵀ * (rep u⁻¹ x).1ᵀ * Hm (u : K) * ((rep u x).1 * (rep u y).1)
        = (rep u⁻¹ y).1ᵀ * ((rep u⁻¹ x).1ᵀ * Hm (u : K) * (rep u x).1) * (rep u y).1 := by
          simp only [Matrix.mul_assoc]
      _ = Hm (u : K) := by rw [hx, hy]

/-- Le mot `U = S T`. -/
def wU : Word := wS * wT

/-- Le mot `γ = g U ḡ⁻¹` (conjuguée tordue de `U`). -/
def twist (g : Word) : Word := g * wU * (barW g)⁻¹

theorem twist_bar (g : Word) : twist g * barW (twist g) = g * wU * barW wU * g⁻¹ := by
  unfold twist
  rw [map_mul, map_mul, map_inv, barW_barW]; group

theorem rep_wU (v : Kˣ) : (rep v wU).1 = rS * rT (v : K) := by
  rw [wU, map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_S, rep_T, repS_val, repT_val]

/-- **L'identité vectorielle, pour les mots** (assemblage de `golden_vector`, lemmes B et C) :
`ρ(γ) w₋ = e₁ - ρ(γ γ̄) e₁` pour `γ = g U ḡ⁻¹`. -/
theorem vector_twist (g : Word) :
    (rep u (twist g)).1 *ᵥ ![1, -((u : K) - (u : K)⁻¹)]
      = ![1, 0] - (rep u (twist g * barW (twist g))).1 *ᵥ ![1, 0] := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  set G := (rep u g).1 with hG
  set G2 := (rep u⁻¹ g).1 with hG2
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    have := (rep u g).2; rwa [det_fin_two] at this
  have hU := unitary u g
  rw [← hG, ← hG2, eta_fin_two G, eta_fin_two G2] at hU
  have hv := golden_vector (u : K) hu (G 0 0) (G 0 1) (G 1 0) (G 1 1) (G2 0 0) (G2 0 1) (G2 1 0) (G2 1 1) hdet hU
  rw [← eta_fin_two G, ← eta_fin_two G2] at hv
  have e1 : (rep u (twist g)).1 = G * (rS * rT (u : K)) * Em * adjugate G2 * Em := by
    rw [twist, map_mul, map_mul, map_inv, rep_barW, ← map_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, epsH_val, Matrix.SpecialLinearGroup.coe_inv, rep_wU, ← hG2]
    simp only [Matrix.mul_assoc]; rfl
  have e2 : (rep u (twist g * barW (twist g))).1
      = G * (rS * rT (u : K) * Em * (rS * rT (u : K)⁻¹) * Em) * adjugate G := by
    rw [twist_bar, map_mul, map_mul, map_mul, map_inv, rep_barW, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, epsH_val,
      Matrix.SpecialLinearGroup.coe_inv, rep_wU, rep_wU, ← hG]
    rw [show ((u⁻¹ : Kˣ) : K) = (u : K)⁻¹ from Units.val_inv_eq_inv_val u]
    simp only [Matrix.mul_assoc]; rfl
  rw [e1, e2]; exact hv

end Field

/-! ## 3. Le côté classique : `Tw` est bien le produit `g U ḡ⁻¹`, et `γ γ̄ = -γ_{a-1} T⁻¹` -/

theorem m_wU : (m wU).1 = !![0, -1; 1, 1] := by
  rw [wU, map_mul, m_S, m_T, Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matT, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Le lien `Tw` ↔ produit matriciel** (le trou signalé par l'audit) : pour `g = (p q; r t)`,
`g U ḡ⁻¹ = (qt+qr-pr, q²+qp-p²; t²+tr-r², tq+tp-rp)`. -/
theorem m_twist (g : Word) :
    (m (twist g)).1 = !![(m g).1 0 1 * (m g).1 1 1 + (m g).1 0 1 * (m g).1 1 0 - (m g).1 0 0 * (m g).1 1 0,
      (m g).1 0 1 ^ 2 + (m g).1 0 1 * (m g).1 0 0 - (m g).1 0 0 ^ 2;
      (m g).1 1 1 ^ 2 + (m g).1 1 1 * (m g).1 1 0 - (m g).1 1 0 ^ 2,
      (m g).1 1 1 * (m g).1 0 1 + (m g).1 1 1 * (m g).1 0 0 - (m g).1 1 0 * (m g).1 0 0] := by
  rw [twist, map_mul, map_mul, map_inv, m_barW, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, epsH_val, m_wU]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ez, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

/-- `γ γ̄ = -γ_{a-1} T⁻¹`, écrit avec des mots : `γ γ̄` a la matrice de `S² w' T⁻¹`. -/
theorem m_twist_bar (g w' : Word) (a b s : ℤ) (h : a * (a + 1) - b * s = 1)
    (hg : (m (twist g)).1 = !![a, b; s, a + 1]) (hw' : (m w').1 = !![a - 1, a - 1 - b; s, s - a - 2]) :
    m (twist g * barW (twist g)) = m (wS ^ 2 * w' * wT⁻¹) := by
  apply Subtype.ext
  rw [map_mul, m_barW, Matrix.SpecialLinearGroup.coe_mul, epsH_val, hg, map_mul, map_mul, map_inv, map_pow,
    m_S, m_T, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.SpecialLinearGroup.coe_pow, hw']
  have hc := classical_gg a b s h
  have e1 : (!![a, b; s, a + 1] : Matrix (Fin 2) (Fin 2) ℤ) * (Ez * !![a, b; s, a + 1] * Ez)
      = !![a, b; s, a + 1] * !![a, -b; -s, a + 1] := by
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Ez, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e1, hc]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matS, matT, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring

/-! ## 4. Sur les polynômes de Laurent -/

local notation "LP" => LaurentPolynomial ℤ
local notation "U" => ((uL : LP))
local notation "V" => (((uL⁻¹ : LPˣ) : LP))

/-- `Σ(w)` : le coin inférieur gauche de `ρ(w)` (le « dénominateur »). -/
noncomputable def Sig (w : Word) : LP := (rep uL w).1 1 0

/-- Le corps des fractions de `ℤ[u, 1/u]`. -/
abbrev KF := FractionRing LP

noncomputable def uK : KFˣ := Units.map (algebraMap LP KF : LP →* KF) uL

theorem uK_val : (uK : KF) = algebraMap LP KF U := rfl
theorem uK_inv_val : ((uK⁻¹ : KFˣ) : KF) = algebraMap LP KF V := by
  rw [uK, ← map_inv]; rfl

theorem alg_inj : Function.Injective (algebraMap LP KF) := IsFractionRing.injective LP KF

theorem rep_K (w : Word) (i j : Fin 2) : algebraMap LP KF ((rep uL w).1 i j) = (rep uK w).1 i j :=
  map_rep uL (algebraMap LP KF) uK rfl w i j

/-- **L'identité vectorielle dans `ℤ[u,1/u]`**, pour `γ = g U ḡ⁻¹` de matrice `γ_a` et un mot `w'` de matrice
`γ_{a-1}` : ligne du bas `J(γ) = u⁻¹ Σ(w')`, ligne du haut `A - δB = 1 + u⁻¹ A(w')`. -/
theorem golden_twist (g w' : Word) (a b s : ℤ) (h : a * (a + 1) - b * s = 1)
    (hg : (m (twist g)).1 = !![a, b; s, a + 1]) (hw' : (m w').1 = !![a - 1, a - 1 - b; s, s - a - 2]) :
    J (twist g) = V * Sig w' ∧
    (rep uL (twist g)).1 0 0 + (rep uL (twist g)).1 0 1 * (V - U) = 1 + V * (rep uL w').1 0 0 := by
  have hv := vector_twist uK g
  have hc := rep_congr uK _ _ (m_twist_bar g w' a b s h hg hw')
  rw [hc] at hv
  have e : ((uK⁻¹ : KFˣ) : KF) = (uK : KF)⁻¹ := Units.val_inv_eq_inv_val uK
  have h1 := congrFun hv 1
  have h0 := congrFun hv 0
  simp only [map_mul, map_pow, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow,
    Matrix.SpecialLinearGroup.coe_inv, rep_S, rep_T] at h1 h0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, repS, repT, adjugate_fin_two, pow_two,
    e, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail] at h1 h0
  have hu : (uK : KF) ≠ 0 := uK.ne_zero
  constructor
  · apply alg_inj
    rw [J_eq, map_add, map_mul, map_sub, map_mul, rep_K, rep_K, Sig, rep_K, ← uK_val, ← uK_inv_val, e]
    linear_combination h1
  · apply alg_inj
    rw [map_add, map_mul, map_sub, map_add, map_one, map_mul, rep_K, rep_K, rep_K, ← uK_val, ← uK_inv_val, e]
    linear_combination h0

/-! ## 5. La normalisation, et le théorème (T) -/

theorem zero_of_dvd_lt (s x : ℤ) (hs : 0 < s) (h : s ∣ x) (h1 : -s < x) (h2 : x < s) : x = 0 := by
  obtain ⟨j, rfl⟩ := h
  rcases lt_trichotomy j 0 with hj | hj | hj
  · nlinarith
  · simp [hj]
  · nlinarith

theorem unit_s (s x : ℤ) (hs : 2 ≤ s) (h : s * x = 1) : False := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h' | h' <;> omega

/-- La matrice de `w` est `γ_a = (a, b; s, a+1)` dès que sa première colonne est `(a, s)` et que son coin
`a*` est normalisé, `0 < a* < s`. -/
theorem norm_a (s a b : ℤ) (hs : 2 ≤ s) (ha0 : 0 < a) (has : a < s) (hb : a ^ 2 + a - 1 = s * b) (X : SLZ)
    (h0 : X.1 0 0 = a) (h1 : X.1 1 0 = s) (hd0 : 0 < X.1 1 1) (hd1 : X.1 1 1 < s) :
    X.1 = !![a, b; s, a + 1] := by
  have hdet := det_e X
  rw [h0, h1] at hdet
  have hco : IsCoprime s a := ⟨-b, a + 1, by linear_combination hb⟩
  have hdv : s ∣ (X.1 1 1 - a - 1) * a := ⟨X.1 0 1 - b, by linear_combination hdet - hb⟩
  have hz := zero_of_dvd_lt s _ (by omega) (hco.dvd_of_dvd_mul_right hdv) (by omega) (by omega)
  have hd : X.1 1 1 = a + 1 := by omega
  have hb' : X.1 0 1 = b := by
    have : s * (X.1 0 1 - b) = 0 := by rw [hd] at hdet; linear_combination -hdet + hb
    rcases mul_eq_zero.mp this with h | h
    · omega
    · omega
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, hd, hb']

/-- La matrice de `w'` est `γ_{a-1} = (a-1, a-1-b; s, s-a-2)` dès que sa première colonne est `(a-1, s)` et
que son coin est normalisé. -/
theorem norm_prev (s a b : ℤ) (hs : 2 ≤ s) (ha0 : 0 < a) (has : a < s) (hb : a ^ 2 + a - 1 = s * b) (X : SLZ)
    (h0 : X.1 0 0 = a - 1) (h1 : X.1 1 0 = s) (hd0 : 0 < X.1 1 1) (hd1 : X.1 1 1 < s) :
    X.1 = !![a - 1, a - 1 - b; s, s - a - 2] := by
  have hn1 : a ≠ s - 1 := by
    rintro rfl; exact unit_s s (s - 1 - b) hs (by linear_combination hb)
  have hn2 : a ≠ s - 2 := by
    rintro rfl; exact unit_s s (b + 3 - s) hs (by linear_combination -hb)
  have hdet := det_e X
  rw [h0, h1] at hdet
  have hco : IsCoprime s (a - 1) := ⟨-(a - 1 - b), s - a - 2, by linear_combination -hb⟩
  have hdv : s ∣ (X.1 1 1 - (s - a - 2)) * (a - 1) := ⟨X.1 0 1 - (a - 1 - b), by linear_combination hdet + hb⟩
  have hz := zero_of_dvd_lt s _ (by omega) (hco.dvd_of_dvd_mul_right hdv) (by omega) (by omega)
  have hd : X.1 1 1 = s - a - 2 := by omega
  have hb' : X.1 0 1 = a - 1 - b := by
    have : s * (X.1 0 1 - (a - 1 - b)) = 0 := by rw [hd] at hdet; linear_combination -hdet - hb
    rcases mul_eq_zero.mp this with h | h
    · omega
    · omega
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, hd, hb']

/-- `J` ne dépend que de la matrice entière. -/
theorem J_congr (w w' : Word) (h : m w = m w') : J w = J w' := by
  have h2 : m (w * wT) = m (w' * wT) := by rw [map_mul, map_mul, h]
  unfold J; rw [rep_congr uL _ _ h, rep_congr uL _ _ h2]

/-- `Σ` ne dépend que de la matrice entière. -/
theorem Sig_congr (w w' : Word) (h : m w = m w') : Sig w = Sig w' := by
  unfold Sig; rw [rep_congr uL _ _ h]

/-- **Théorème (T), la famille dorée.** Soit `s ≥ 2` et `0 < a < s` avec `s ∣ a² + a - 1`. Soient `w`, `w'` deux
mots **quelconques** dont les matrices entières ont pour premières colonnes `(a, s)` et `(a - 1, s)`, et des coins
inférieurs droits normalisés dans `]0, s[` (ce sont les inverses `a*` et `(a-1)*` modulo `s`). Alors
`J(w) = u⁻¹ Σ(w')` exactement, et la ligne du haut donne `A(w) - δ B(w) = 1 + u⁻¹ A(w')`. -/
theorem golden_T (s a : ℤ) (hs : 2 ≤ s) (ha0 : 0 < a) (has : a < s) (hgold : s ∣ a ^ 2 + a - 1) (w w' : Word)
    (hw : (m w).1 0 0 = a ∧ (m w).1 1 0 = s ∧ 0 < (m w).1 1 1 ∧ (m w).1 1 1 < s)
    (hw' : (m w').1 0 0 = a - 1 ∧ (m w').1 1 0 = s ∧ 0 < (m w').1 1 1 ∧ (m w').1 1 1 < s) :
    J w = V * Sig w' ∧
    (rep uL w).1 0 0 + (rep uL w).1 0 1 * (V - U) = 1 + V * (rep uL w').1 0 0 := by
  obtain ⟨b, hb⟩ := hgold
  have hdet : a * (a + 1) - b * s = 1 := by linear_combination hb
  have ew := norm_a s a b hs ha0 has hb (m w) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have ew' := norm_prev s a b hs ha0 has hb (m w') hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2
  obtain ⟨p, q, r, t, h1, ha', hb', hc'⟩ := golden_is_twisted a b s hdet
  obtain ⟨g, hg⟩ := exists_word ⟨!![p, q; r, t], by rw [det_fin_two]; simpa using h1⟩
  have hγ : (m (twist g)).1 = !![a, b; s, a + 1] := by
    rw [m_twist, hg]
    have hd := tw_d p q r t h1
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha', hb', hc', hd]
  have hm : m w = m (twist g) := Subtype.ext (ew.trans hγ.symm)
  obtain ⟨T1, T2⟩ := golden_twist g w' a b s hdet hγ ew'
  refine ⟨by rw [J_congr w _ hm]; exact T1, ?_⟩
  rw [rep_congr uL _ _ hm]; exact T2

/-! ## 6. Dépendance au choix des représentants : n'importe quels mots, avec l'unité exacte -/

section Shift
open LaurentPolynomial

theorem uL_val : (uL : LP) = T 1 := rfl
theorem uLinv_val : (((uL⁻¹ : LPˣ) : LP)) = T (-1) := rfl

theorem Sig_T (w : Word) : Sig (w * wT) = U * Sig w := by
  unfold Sig
  rw [map_mul, rep_T, mul_e]
  have t0 : (repT uL).1 0 0 = U := rfl
  have t2 : (repT uL).1 1 0 = 0 := rfl
  rw [t0, t2]; ring

/-- `Σ(w Tⁿ) = uⁿ Σ(w)`. -/
theorem Sig_shift (w : Word) (n : ℤ) : Sig (w * wT ^ n) = T n * Sig w := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, ← mul_assoc, Sig_T, ih, ← mul_assoc, uL_val, ← T_add, add_comm]
  | pred n ih =>
    have e : w * wT ^ (-(n : ℤ)) = (w * wT ^ (-(n : ℤ) - 1)) * wT := by
      rw [mul_assoc, ← zpow_add_one, sub_add_cancel]
    rw [e, Sig_T, uL_val] at ih
    calc Sig (w * wT ^ (-(n : ℤ) - 1)) = T (-1) * (T 1 * Sig (w * wT ^ (-(n : ℤ) - 1))) := by
          rw [← mul_assoc, ← T_add]; simp
      _ = T (-(n : ℤ) - 1) * Sig w := by rw [ih, ← mul_assoc, ← T_add]; ring_nf

theorem m_shift (w : Word) (n : ℤ) : (m (w * wT ^ n)).1 0 0 = (m w).1 0 0 ∧ (m (w * wT ^ n)).1 1 0 = (m w).1 1 0 ∧
    (m (w * wT ^ n)).1 1 1 = (m w).1 1 1 + n * (m w).1 1 0 := by
  obtain ⟨t0, t1, t2, t3⟩ := matT_zpow n
  rw [map_mul, m_Tz]
  simp only [mul_e, t0, t1, t2, t3]
  refine ⟨by ring, by ring, by ring⟩

/-- Le coin `d` d'une matrice de première colonne `(x, s)` n'est jamais divisible par `s ≥ 2`. -/
theorem emod_pos (X : SLZ) (s : ℤ) (hs : 2 ≤ s) (h1 : X.1 1 0 = s) : 0 < X.1 1 1 % s := by
  have hd := det_e X
  rw [h1] at hd
  have h0 := Int.emod_nonneg (X.1 1 1) (show s ≠ 0 by omega)
  rcases lt_or_eq_of_le h0 with h | h
  · exact h
  · exfalso
    have e := Int.emod_add_mul_ediv (X.1 1 1) s
    rw [← h, zero_add] at e
    exact unit_s s (X.1 0 0 * (X.1 1 1 / s) - X.1 0 1) hs (by rw [← e] at hd; linear_combination hd)

/-- **(T) pour n'importe quels mots.** Si les premières colonnes sont `(a, s)` et `(a-1, s)`, sans condition sur les
autres entrées, alors `J(w) = u^(-1-k-l) Σ(w')` avec `k = ⌊d/s⌋`, `l = ⌊d'/s⌋` (`d`, `d'` les coins inférieurs
droits). C'est (T) exactement quand `0 < d, d' < s` (`k = l = 0`). -/
theorem golden_any (s a : ℤ) (hs : 2 ≤ s) (ha0 : 0 < a) (has : a < s) (hgold : s ∣ a ^ 2 + a - 1) (w w' : Word)
    (hw : (m w).1 0 0 = a ∧ (m w).1 1 0 = s) (hw' : (m w').1 0 0 = a - 1 ∧ (m w').1 1 0 = s) :
    J w = T (-1 - (m w).1 1 1 / s - (m w').1 1 1 / s) * Sig w' := by
  set k := (m w).1 1 1 / s
  set l := (m w').1 1 1 / s
  have hs0 : (0 : ℤ) < s := by omega
  obtain ⟨a0, c0, d0⟩ := m_shift w (-k)
  obtain ⟨a0', c0', d0'⟩ := m_shift w' (-l)
  have ek := Int.emod_add_mul_ediv ((m w).1 1 1) s
  have el := Int.emod_add_mul_ediv ((m w').1 1 1) s
  have p1 := emod_pos (m w) s hs hw.2
  have p2 := emod_pos (m w') s hs hw'.2
  have q1 := Int.emod_lt_of_pos ((m w).1 1 1) hs0
  have q2 := Int.emod_lt_of_pos ((m w').1 1 1) hs0
  have G := (golden_T s a hs ha0 has hgold (w * wT ^ (-k)) (w' * wT ^ (-l))
    ⟨by rw [a0, hw.1], by rw [c0, hw.2], by rw [d0, hw.2]; linarith, by rw [d0, hw.2]; linarith⟩
    ⟨by rw [a0', hw'.1], by rw [c0', hw'.2], by rw [d0', hw'.2]; linarith, by rw [d0', hw'.2]; linarith⟩).1
  have hJ := NoteA.J_shift w (-k)
  have hS := Sig_shift w' (-l)
  rw [← hJ, G, hS, uLinv_val, ← mul_assoc, ← mul_assoc, ← T_add, ← T_add]
  ring_nf

end Shift

/-! ## 7. La réciproque, pour une unité `± u^k` (argument de pente, via la barre `u ↦ 1/u`) -/

section Converse
open LaurentPolynomial

theorem uL_zpow (n : ℤ) : (((uL ^ n : LPˣ)) : LP) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, uL_val, ← T_add]
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, uLinv_val, ← T_add]; ring_nf

theorem bar_T (k : ℤ) : NoteA.bar (T k) = T (-k) := by
  rw [NoteA.bar, eval₂_T, inv_zpow', uL_zpow]

/-- `uᵏ - u⁻ᵏ = (u - 1/u) P` avec `P(1) = k`. -/
theorem Tdiff_nat (n : ℕ) : ∃ P : LP, T (n : ℤ) - T (-(n : ℤ)) = (U - V) * P ∧ evL P = n := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, hP, hPe⟩ := ih
    refine ⟨U * P + T (-(n : ℤ)), ?_, ?_⟩
    · have e1 : T ((n + 1 : ℕ) : ℤ) = U * T (n : ℤ) := by rw [uL_val, ← T_add]; push_cast; ring_nf
      have e2 : T (-((n + 1 : ℕ) : ℤ)) = V * T (-(n : ℤ)) := by rw [uLinv_val, ← T_add]; push_cast; ring_nf
      rw [e1, e2]
      linear_combination U * hP
    · rw [map_add, map_mul, hPe, evL_u, NoteA.evL_T]; push_cast; ring

theorem Tdiff (k : ℤ) : ∃ P : LP, T k - T (-k) = (U - V) * P ∧ evL P = k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact Tdiff_nat n
  · obtain ⟨P, hP, hPe⟩ := Tdiff_nat n
    refine ⟨-P, ?_, by rw [map_neg, hPe]⟩
    rw [neg_neg]; linear_combination -hP

/-- `Σ(w)(1/u) - Σ(w)(u) = (u - 1/u) (A(w) - D(w)(1/u))`. -/
theorem Sig_bar (w : Word) :
    NoteA.bar (Sig w) - Sig w = (U - V) * ((rep uL w).1 0 0 - (rep uL⁻¹ w).1 1 1) := by
  have h := congrFun (congrFun (NoteA.inter uL w) 1) 0
  simp only [NoteA.Mx, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at h
  unfold Sig
  rw [NoteA.map_rep uL NoteA.bar uL⁻¹ NoteA.bar_U]
  simp at h
  linear_combination -h

/-- **Réciproque.** Si `J(w) = ± uᵏ Σ(w')`, où les premières colonnes des matrices de `w` et `w'` sont `(a, s)` et
`(a-1, s)` (`s ≠ 0`), alors `s ∣ a² + a - 1`. Aucune normalisation n'est nécessaire. -/
theorem golden_converse (s a : ℤ) (hs : s ≠ 0) (w w' : Word)
    (hw : (m w).1 0 0 = a ∧ (m w).1 1 0 = s) (hw' : (m w').1 0 0 = a - 1 ∧ (m w').1 1 0 = s)
    (ε k : ℤ) (hε : ε = 1 ∨ ε = -1) (hJ : J w = (ε : LP) * T k * Sig w') : s ∣ a ^ 2 + a - 1 := by
  -- 1. le signe, en `u = 1`
  have h1 := congrArg evL hJ
  rw [NoteA.evL_J, map_mul, map_mul, map_intCast, NoteA.evL_T, Sig, ev_rep uL evL evL_u, hw.2, hw'.2] at h1
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso; rw [h] at h1; apply hs; push_cast at h1; linarith
  subst hε1
  rw [Int.cast_one, one_mul] at hJ
  -- 2. la barre
  obtain ⟨P, hP, hPe⟩ := Tdiff k
  have eJ := NoteA.J_bar w
  have eC := Sig_bar w'
  have key : (U - V) * (rep uL w).1.trace
      = (U - V) * (-P * Sig w' + T (-k) * ((rep uL w').1 0 0 - (rep uL⁻¹ w').1 1 1)) := by
    rw [← eJ, hJ, map_mul, bar_T]
    linear_combination T (-k) * eC - Sig w' * hP
  have tr := mul_left_cancel₀ uL_ne key
  -- 3. en `u = 1` : la pente
  have h2 := congrArg evL tr
  rw [NoteA.evL_trace, map_add, map_mul, map_mul, map_neg, map_sub, hPe, NoteA.evL_T, Sig,
    ev_rep uL evL evL_u, ev_rep uL evL evL_u, ev_rep uL⁻¹ evL NoteA.evL_V, trace_fin_two, hw.1, hw'.1, hw'.2] at h2
  have D1 := det_e (m w)
  have D2 := det_e (m w')
  rw [hw.1, hw.2] at D1
  rw [hw'.1, hw'.2] at D2
  refine ⟨-(a - 1) * (m w).1 0 1 - k * a * (a - 1) - a * (m w').1 0 1, ?_⟩
  linear_combination a * (a - 1) * h2 - (a - 1) * D1 - a * D2

end Converse

/-! ## 8. Exemples : `s = 5, a = 2` (le nœud de huit, `5/2`) et `s = 11, a = 3` -/

theorem mat_W (l : List ℤ) (a b c d : ℤ) (h : tupW l = (a, b, c, d)) :
    (m (W l)).1 0 0 = a ∧ (m (W l)).1 0 1 = b ∧ (m (W l)).1 1 0 = c ∧ (m (W l)).1 1 1 = d := by
  rw [← tupW_eq] at h; exact ent h

/-- `W [-3, -2]` a pour matrice `γ₂ = (2, 1; 5, 3)`, et `W [-6, 0, 1]` a pour matrice `γ₁ = (1, 0; 5, 1)`. -/
theorem example_5 : J (W [-3, -2]) = V * Sig (W [-6, 0, 1]) := by
  obtain ⟨x0, _, x2, x3⟩ := mat_W [-3, -2] 2 1 5 3 (by decide +kernel)
  obtain ⟨y0, _, y2, y3⟩ := mat_W [-6, 0, 1] 1 0 5 1 (by decide +kernel)
  exact (golden_T 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
    ⟨x0, x2, by rw [x3]; norm_num, by rw [x3]; norm_num⟩
    ⟨by rw [y0]; norm_num, y2, by rw [y3]; norm_num, by rw [y3]; norm_num⟩).1

/-- `W [-4, -3]` a pour matrice `γ₃ = (3, 1; 11, 4)`, et `W [-6, -2]` a pour matrice `γ₂ = (2, 1; 11, 6)`. -/
theorem example_11 : J (W [-4, -3]) = V * Sig (W [-6, -2]) := by
  obtain ⟨x0, _, x2, x3⟩ := mat_W [-4, -3] 3 1 11 4 (by decide +kernel)
  obtain ⟨y0, _, y2, y3⟩ := mat_W [-6, -2] 2 1 11 6 (by decide +kernel)
  exact (golden_T 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
    ⟨x0, x2, by rw [x3]; norm_num, by rw [x3]; norm_num⟩
    ⟨by rw [y0]; norm_num, y2, by rw [y3]; norm_num, by rw [y3]; norm_num⟩).1

/-- La réciproque, sur un cas non doré : pour `s = 7`, `a = 3` (`9 + 3 - 1 = 11`, non divisible par 7),
aucune égalité `J(w) = ± uᵏ Σ(w')` n'est possible, quels que soient les mots de premières colonnes `(3, 7)`, `(2, 7)`. -/
theorem example_not_7 (w w' : Word) (hw : (m w).1 0 0 = 3 ∧ (m w).1 1 0 = 7)
    (hw' : (m w').1 0 0 = 2 ∧ (m w').1 1 0 = 7) (ε k : ℤ) (hε : ε = 1 ∨ ε = -1) :
    J w ≠ (ε : LP) * LaurentPolynomial.T k * Sig w' := by
  intro h
  have := golden_converse 7 3 (by norm_num) w w' hw ⟨by rw [hw'.1]; norm_num, hw'.2⟩ ε k hε h
  norm_num at this

end Golden
end Obstruction

#print axioms Obstruction.Golden.psi_S
#print axioms Obstruction.Golden.rep_congr
#print axioms Obstruction.Golden.exists_word
#print axioms Obstruction.Golden.vector_twist
#print axioms Obstruction.Golden.m_twist
#print axioms Obstruction.Golden.golden_twist
#print axioms Obstruction.Golden.golden_T
#print axioms Obstruction.Golden.golden_any
#print axioms Obstruction.Golden.golden_converse
#print axioms Obstruction.Golden.example_5
#print axioms Obstruction.Golden.example_11
#print axioms Obstruction.Golden.example_not_7

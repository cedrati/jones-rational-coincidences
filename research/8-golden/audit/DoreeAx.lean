import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
open Matrix

/-! Famille dorée : identité vectorielle quantique.
Modèle 1 : ρ(S) = !![0,-1;1,0], ρ(T) = !![u,1;0,u⁻¹].  Forme hermitienne (×δ) : Hm. -/

variable {K : Type*} [Field K]

def rT (u : K) : Matrix (Fin 2) (Fin 2) K := !![u, 1; 0, u⁻¹]
def rS : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]
def Em : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]
def Hm (u : K) : Matrix (Fin 2) (Fin 2) K := !![u - u⁻¹, 1; -1, u - u⁻¹]

/-- unitarité sur le générateur T : ρ(T)'ᵀ H ρ(T) = H -/
theorem unit_T (u : K) (hu : u ≠ 0) : (rT u⁻¹)ᵀ * Hm u * rT u = Hm u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rT, Hm, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring_nf

/-- unitarité sur le générateur S -/
theorem unit_S (u : K) : (rS : Matrix (Fin 2) (Fin 2) K)ᵀ * Hm u * rS = Hm u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rS, Hm, Matrix.mul_apply, Fin.sum_univ_two]

/-- involution ε : E ρ(T)' E = ρ(T)⁻¹ = ρ(T̄) -/
theorem bar_T (u : K) (hu : u ≠ 0) : Em * rT u⁻¹ * Em * rT u = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rT, Em, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem bar_S : (Em : Matrix (Fin 2) (Fin 2) K) * rS * Em * rS = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rS, Em, Matrix.mul_apply, Fin.sum_univ_two]

/-- relation dorée quantique : K + Q = I, avec K = ρ(U) E [[δ,1],[-1,δ]] J0⁻¹, Q = ρ(U)Eρ(U)'E. -/
theorem golden_relation (u : K) (hu : u ≠ 0) :
    rS * rT u * Em * !![u - u⁻¹, 1; -1, u - u⁻¹] * !![0, -1; 1, 0]
      + rS * rT u * Em * (rS * rT u⁻¹) * Em = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rS, rT, Em, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring_nf

/-- Identité principale. G = ρ(g), G2 joue ρ(g)' (unitarité). Alors
ρ(γ) w₋ = e₁ − ρ(γ γ̄) e₁ pour γ = g U ḡ⁻¹, où ρ(γ) = G ρ(U) E G2⁻¹ E. -/
theorem golden_vector (u : K) (hu : u ≠ 0) (x y z w x2 y2 z2 w2 : K)
    (hdet : x * w - y * z = 1)
    (hU : (!![x2, y2; z2, w2])ᵀ * Hm u * !![x, y; z, w] = Hm u) :
    (!![x, y; z, w] * (rS * rT u) * Em * adjugate !![x2, y2; z2, w2] * Em)
        *ᵥ ![1, -(u - u⁻¹)]
      = ![1, 0] - (!![x, y; z, w] * (rS * rT u * Em * (rS * rT u⁻¹) * Em)
            * adjugate !![x, y; z, w]) *ᵥ ![1, 0] := by
  have h := fun i j => congrFun (congrFun hU i) j
  have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
  simp [Hm, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i; fin_cases i
  · simp [rS, rT, Em, adjugate_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    linear_combination (norm := skip)
      (w * (x - u * y) / u) * h00 + (-z * (x - u * y) / u) * h01
      + (-u * w * y) * h10 + (u * y * z) * h11
      + (-(-u^4*y*y2 + u^3*w2*y - u^3*x2*y + u^2*x*x2 + u^2*y*y2 + u^2*y*z2 - u^2
          - u*x*z2 + u*x2*y - x*x2) / u^2) * hdet
    field_simp
    ring
  · simp [rS, rT, Em, adjugate_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    linear_combination (norm := skip)
      (w * (z - u * w) / u) * h00 + (-z * (z - u * w) / u) * h01
      + (-u * w^2) * h10 + (u * w * z) * h11
      + (-(-u^4*w*y2 + u^3*w*w2 - u^3*w*x2 + u^2*w*y2 + u^2*w*z2 + u^2*x2*z
          + u*w*x2 - u*z*z2 - x2*z) / u^2) * hdet
    field_simp
    ring

/-- Côté classique : si a(a+1) − b s = 1, alors γ γ̄ = −γ_{a−1} T⁻¹, avec
γ = !![a,b;s,a+1], γ̄ = !![a,-b;-s,a+1], γ_{a−1} = !![a-1, a-1-b; s, s-a-2]. -/
theorem classical_gg (a b s : ℤ) (h : a * (a + 1) - b * s = 1) :
    !![a, b; s, a + 1] * !![a, -b; -s, a + 1]
      = -(!![a - 1, a - 1 - b; s, s - a - 2] * !![1, -1; 0, 1]) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h | linear_combination -h

/-- γ_{a-1} est bien de déterminant 1. -/
theorem det_prev (a b s : ℤ) (h : a * (a + 1) - b * s = 1) :
    (a - 1) * (s - a - 2) - (a - 1 - b) * s = 1 := by linear_combination -h

#print axioms unit_T
#print axioms unit_S
#print axioms bar_T
#print axioms bar_S
#print axioms golden_relation
#print axioms golden_vector
#print axioms classical_gg
#print axioms det_prev

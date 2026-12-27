/-
The rational knots 943/173 and 943/196 are not joined by any chain of moves of Lawrence and Rosenstein.
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

* `no_chain_943`: no chain of moves of Theorem 7.10 and of Theorem 6.8, in both directions, of any length, with sequences of any
  length, leads from a sequence of the knot 943/173 to a sequence of the knot 943/196.

Nothing is assumed on the sequences in the middle of the chain, and no list of knots is used: the file proves that every
sequence of the chain presents 943/173. The obstruction is a count of the passages on one marked edge, in each orientation.

Not in this file: the two knots have the same Jones polynomial (checked by an exact program), and the moves of the paper are
the moves of the type `Move` (a reading of the paper).
-/
import Criterion
import Mathlib.Data.ZMod.Basic

namespace Obstruction
open Matrix

/-! ## Membership in `Γ_t` with integers -/

/-- `x ∈ Γ_(n/b)`, with integers only. -/
def Mem (n b : ℤ) (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
  b ∣ n * x.2.2.1 ∧ b ^ 2 ∣ n * b * (x.2.2.2 - x.1) - n ^ 2 * x.2.2.1

instance (n b : ℤ) (x) : Decidable (Mem n b x) := by unfold Mem; infer_instance

def tup (x : SLZ) : ℤ × ℤ × ℤ × ℤ := (x.1 0 0, x.1 0 1, x.1 1 0, x.1 1 1)

theorem mem_iff (n b : ℤ) (hb : b ≠ 0) (x : SLZ) : x ∈ Gam ((n : ℚ) / b) ↔ Mem n b (tup x) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  constructor
  · rintro ⟨z, hz⟩
    constructor
    · refine ⟨z.1 0 0 - x.1 0 0, ?_⟩
      have := hz.a
      push_cast at this
      field_simp at this
      have h2 : (n : ℚ) * x.1 1 0 = b * (z.1 0 0 - x.1 0 0) := by linear_combination -this
      change n * x.1 1 0 = _
      exact_mod_cast h2
    · refine ⟨z.1 0 1 - x.1 0 1, ?_⟩
      have := hz.b
      push_cast at this
      field_simp at this
      have h2 : (n : ℚ) * b * (x.1 1 1 - x.1 0 0) - n ^ 2 * x.1 1 0 = b ^ 2 * (z.1 0 1 - x.1 0 1) := by
        linear_combination -this
      change n * b * (x.1 1 1 - x.1 0 0) - n ^ 2 * x.1 1 0 = _
      exact_mod_cast h2
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    change n * x.1 1 0 = _ at hk
    change n * b * (x.1 1 1 - x.1 0 0) - n ^ 2 * x.1 1 0 = _ at hl
    have hkq : (n : ℚ) * x.1 1 0 = b * k := by exact_mod_cast hk
    have hlq : (n : ℚ) * b * (x.1 1 1 - x.1 0 0) - n ^ 2 * x.1 1 0 = b ^ 2 * l := by exact_mod_cast hl
    have hd := det_e x
    have hdet : (x.1 0 0 + k) * (x.1 1 1 - k) - (x.1 0 1 + l) * x.1 1 0 = 1 := by
      have h1 : b ^ 2 * ((x.1 0 0 + k) * (x.1 1 1 - k) - (x.1 0 1 + l) * x.1 1 0 - 1) = 0 := by
        linear_combination b ^ 2 * hd + x.1 1 0 * hl - (b * (x.1 1 1 - x.1 0 0) - b * k - n * x.1 1 0) * hk
      have := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hb)
      linarith
    refine ⟨⟨!![x.1 0 0 + k, x.1 0 1 + l; x.1 1 0, x.1 1 1 - k], by rw [Matrix.det_fin_two]; simpa using hdet⟩, ?_⟩
    constructor
    · change ((x.1 0 0 + k : ℤ) : ℚ) = _
      push_cast; field_simp; linear_combination -hkq
    · change ((x.1 0 1 + l : ℤ) : ℚ) = _
      push_cast; field_simp; linear_combination -hlq
    · change ((x.1 1 0 : ℤ) : ℚ) = _
      push_cast; ring
    · change ((x.1 1 1 - k : ℤ) : ℚ) = _
      push_cast; field_simp; linear_combination hkq

/-! ## The weight of one edge -/

section Edge
variable {Γ : Subgroup SLZ}
open Classical in
/-- `1` at the class `q₀`, `-1` at the class at the other end of the edge `S`. -/
noncomputable def edge (q₀ : SLZ ⧸ Γ) (q : SLZ ⧸ Γ) : ℚ :=
  (if q = q₀ then 1 else 0) - (if q = matS⁻¹ • q₀ then 1 else 0)

theorem wsum_T (s : SLZ ⧸ Γ → ℚ) (k : ℕ) (q : SLZ ⧸ Γ) :
    wsum s (wT ^ k) q = ∑ i ∈ Finset.range k, s ((matT⁻¹) ^ i • q) := by
  induction k with
  | zero => simp [wsum, run_one]
  | succ k ih =>
    rw [pow_succ, wsum_mul, ih, Finset.sum_range_succ, map_pow, m_T, ← inv_pow]
    congr 1
    simp [wsum, run_T]

theorem sum_shift (F : ℕ → ℚ) (k : ℕ) (hF : ∀ i, F (i + k) = F i) (j : ℕ) :
    ∑ i ∈ Finset.range k, F (i + j) = ∑ i ∈ Finset.range k, F i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun i => F (i + j)) k
    have h2 := Finset.sum_range_succ (fun i => F (i + j)) k
    have h3 : F (k + j) = F (0 + j) := by rw [add_comm k j, hF, zero_add]
    have h4 : ∑ i ∈ Finset.range k, F (i + (j + 1)) = ∑ i ∈ Finset.range k, F (i + 1 + j) :=
      Finset.sum_congr rfl (fun i _ => by congr 1; ring)
    rw [h4]; linarith

/-- If the two ends of the edge are in the same cycle of `T`, this is a weight. -/
theorem edge_weight (hn : (-1 : SLZ) ∈ Γ) (q₀ : SLZ ⧸ Γ) (j : ℕ) (hj : (matT⁻¹) ^ j • q₀ = matS⁻¹ • q₀) :
    IsWeight (edge q₀) where
  anti q := by
    have e1 : (matS⁻¹ • q = q₀) ↔ (q = matS⁻¹ • q₀) := by
      constructor
      · intro h; rw [← h, S2_smul hn]
      · intro h; rw [h, S2_smul hn]
    have e2 : (matS⁻¹ • q = matS⁻¹ • q₀) ↔ (q = q₀) := (MulAction.injective matS⁻¹).eq_iff
    unfold edge
    split_ifs <;> first | (exfalso; tauto) | ring
  face q k hk := by
    classical
    rw [wsum_T]
    unfold edge
    rw [Finset.sum_sub_distrib]
    have per : ∀ i, (matT⁻¹) ^ (i + k) • q = (matT⁻¹) ^ i • q := by
      intro i; rw [pow_add, mul_smul, hk]
    have h1 := sum_shift (fun i => if (matT⁻¹) ^ i • q = matS⁻¹ • q₀ then (1 : ℚ) else 0) k
      (fun i => by change (if (matT⁻¹) ^ (i + k) • q = _ then (1 : ℚ) else 0) = _; rw [per]) j
    rw [← h1, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro i _
    have e : ((matT⁻¹) ^ (i + j) • q = matS⁻¹ • q₀) ↔ ((matT⁻¹) ^ i • q = q₀) := by
      rw [← hj, add_comm, pow_add, mul_smul]
      exact (MulAction.injective ((matT⁻¹) ^ j)).eq_iff
    simp only [e]
end Edge

/-! ## The count, with integers -/

abbrev Q4 := ℤ × ℤ × ℤ × ℤ
def mul4 (x y : Q4) : Q4 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2, x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
    x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)
def inv4 (x : Q4) : Q4 := (x.2.2.2, -x.2.1, -x.2.2.1, x.1)
theorem tup_mul (x y : SLZ) : tup (x * y) = mul4 (tup x) (tup y) := by simp only [tup, mul4, mul_e]
theorem tup_inv (x : SLZ) : tup x⁻¹ = inv4 (tup x) := by simp only [tup, inv4, inv00, inv01, inv10, inv11]
theorem tup_inj {x y : SLZ} (h : tup x = tup y) : x = y := by
  simp only [tup, Prod.mk.injEq] at h
  exact SL_ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- A word with the letters `T` (true) and `S` (false). -/
def wl : List Bool → Word
  | [] => 1
  | b :: l => FreeGroup.of b * wl l
def let4 (b : Bool) : Q4 := if b then (1, 1, 0, 1) else (0, -1, 1, 0)
def mat4 : List Bool → Q4
  | [] => (1, 0, 0, 1)
  | b :: l => mul4 (let4 b) (mat4 l)
theorem tup_of (b : Bool) : tup (m (FreeGroup.of b)) = let4 b := by
  cases b
  · rw [show m (FreeGroup.of false) = matS from m_S]; rfl
  · rw [show m (FreeGroup.of true) = matT from m_T]; rfl
theorem tup_wl (l : List Bool) : tup (m (wl l)) = mat4 l := by
  induction l with
  | nil => rw [wl, map_one]; rfl
  | cons b l ih => rw [wl, map_mul, tup_mul, ih, tup_of]; rfl

/-- The passages on the edge that leaves the class of `z`, counted along a word that starts from `x`. -/
def cnt (n b : ℤ) (z : Q4) : Q4 → List Bool → ℤ
  | _, [] => 0
  | x, c :: l => (if Mem n b (mul4 x (inv4 z)) then 1 else 0) -
      (if Mem n b (mul4 x (inv4 (mul4 z (0, -1, 1, 0)))) then 1 else 0) + cnt n b z (mul4 x (let4 c)) l

theorem cnt_eq (n b : ℤ) (hb : b ≠ 0) (z : SLZ) (l : List Bool) : ∀ x : SLZ,
    wsum (edge ((z⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b))) (wl l) ((x⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) =
      cnt n b (tup z) (tup x) l := by
  classical
  induction l with
  | nil => intro x; simp [wl, wsum, run_one, cnt]
  | cons c l ih =>
    intro x
    have key : ∀ y : SLZ, (((x⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) = ((y⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b))) ↔
        Mem n b (mul4 (tup x) (inv4 (tup y))) := by
      intro y
      rw [QuotientGroup.eq, inv_inv, mem_iff n b hb, tup_mul, tup_inv]
    have hstep : (m (FreeGroup.of c))⁻¹ • ((x⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) =
        (((x * m (FreeGroup.of c))⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) := by
      rw [mul_inv_rev]; rfl
    have hone : ∀ (s : SLZ ⧸ Gam ((n : ℚ) / b) → ℚ) q, wsum s (FreeGroup.of c) q = s q := by
      intro s q
      cases c
      · change wsum s wS q = _; simp [wsum, run_S]
      · change wsum s wT q = _; simp [wsum, run_T]
    have hS : matS⁻¹ • ((z⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) = (((z * matS)⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) := by
      rw [mul_inv_rev]; rfl
    have hSt : tup matS = (0, -1, 1, 0) := rfl
    rw [wl, wsum_mul, hone, hstep, ih, tup_mul, tup_of, cnt]
    push_cast
    congr 1
    unfold edge
    rw [hS]
    simp only [key, tup_mul, hSt]

/-! ## The matrices of the four sequences -/

/-- Numerator and denominator of the continued fraction `n₁ - 1/(n₂ - 1/(⋯ - 1/n_r))`. -/
def cf : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | n :: l => (n * (cf l).1 - (cf l).2, (cf l).1)

theorem cf_eq (l : List ℤ) : (m (W l)).1 0 0 = -(cf l).2 ∧ (m (W l)).1 1 0 = (cf l).1 := by
  induction l with
  | nil => rw [W, m_S]; exact ⟨rfl, rfl⟩
  | cons n l ih =>
    obtain ⟨a, b, c, d⟩ := matT_zpow n
    obtain ⟨s0, s1, s2, s3⟩ := matS_e
    rw [W, map_mul, map_mul, m_S, m_Tz]
    simp only [mul_e, a, b, c, d, s0, s1, s2, s3, ih.1, ih.2, cf]
    constructor <;> ring

def g173 : Word := W [6, 2, 6, 3, 2, 4]
def g196 : Word := W [5, 6, 2, 2, 4, 4]

def tupW : List ℤ → Q4
  | [] => (0, -1, 1, 0)
  | n :: l => mul4 (mul4 (0, -1, 1, 0) (1, n, 0, 1)) (tupW l)
theorem tupW_eq (l : List ℤ) : tup (m (W l)) = tupW l := by
  induction l with
  | nil => rw [W, m_S]; rfl
  | cons n l ih =>
    obtain ⟨a, b, c, d⟩ := matT_zpow n
    have : tup (matT ^ n) = (1, n, 0, 1) := by simp only [tup, a, b, c, d]
    rw [W, map_mul, map_mul, m_S, m_Tz, tup_mul, tup_mul, this, ih]; rfl

theorem t173 : tup (m g173) = (-173, 51, 943, -278) := by rw [g173, tupW_eq]; decide +kernel
theorem t196 : tup (m g196) = (-196, 53, 943, -255) := by rw [g196, tupW_eq]; decide +kernel
theorem tup_bw (w : Word) : tup (m (bw w)) =
    ((tup (m w)).2.2.2, (tup (m w)).2.1, (tup (m w)).2.2.1, (tup (m w)).1) := by rw [m_bw]; rfl

/-- The letters of the words. -/
def lets (l : List ℕ) : List Bool := false :: l.flatMap (fun n => List.replicate n true ++ [false])
def L173 := lets [6, 2, 6, 3, 2, 4]
def L196 := lets [5, 6, 2, 2, 4, 4]
def L255 := lets [4, 4, 2, 2, 6, 5]
theorem w173 : m g173 = m (wl L173) := by apply tup_inj; rw [t173, tup_wl]; decide +kernel
theorem w196 : m g196 = m (wl L196) := by apply tup_inj; rw [t196, tup_wl]; decide +kernel
theorem w255 : m (bw g196) = m (wl L255) := by apply tup_inj; rw [tup_bw, t196, tup_wl]; decide +kernel

/-! ## The two counts -/

/-- The first orientation: `t = -1/41`. The marked edge separates the two words. -/
theorem count41 : cnt (-1) 41 (-7, -3, 26, 11) (1, 0, 0, 1) L173 = 0 ∧
    cnt (-1) 41 (-7, -3, 26, 11) (1, 0, 0, 1) L255 = 1 := by decide +kernel
theorem face41 : Mem (-1) 41 (mul4 (mul4 (-7, -3, 26, 11) (1, 141, 0, 1)) (inv4 (mul4 (-7, -3, 26, 11) (0, -1, 1, 0)))) := by
  decide +kernel
/-- The second orientation: `t = -2/23`. -/
theorem count23 : cnt (-2) 23 (-11, -20, 60, 109) (1, 0, 0, 1) L173 = 1 ∧
    cnt (-2) 23 (-11, -20, 60, 109) (1, 0, 0, 1) L196 = -1 := by decide +kernel
theorem face23 : Mem (-2) 23 (mul4 (mul4 (-11, -20, 60, 109) (1, 17, 0, 1)) (inv4 (mul4 (-11, -20, 60, 109) (0, -1, 1, 0)))) := by
  decide +kernel

/-- One marked edge gives different counts, so the two words are not linked for this `t`. -/
theorem separate (n b : ℤ) (hb : b ≠ 0) (z : SLZ) (j : ℕ) (l l' : List Bool)
    (hf : Mem n b (mul4 (mul4 (tup z) (1, j, 0, 1)) (inv4 (mul4 (tup z) (0, -1, 1, 0)))))
    (hc : cnt n b (tup z) (1, 0, 0, 1) l ≠ cnt n b (tup z) (1, 0, 0, 1) l') {x y : Word}
    (hx : m x = m (wl l)) (hy : m (bw y) = m (wl l')) :
    ¬ ∀ s : SLZ ⧸ Gam ((n : ℚ) / b) → ℚ, IsWeight s →
      wsum s x ((1 : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) = wsum s (bw y) ((1 : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) := by
  intro H
  have hn := neg_one_mem ((n : ℚ) / b)
  have hw : IsWeight (edge ((z⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b))) := by
    apply edge_weight hn _ j
    have e1 : (matT⁻¹) ^ j • ((z⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) =
        (((z * matT ^ (j : ℤ))⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) := by
      rw [mul_inv_rev, zpow_natCast, inv_pow]; rfl
    have e2 : matS⁻¹ • ((z⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) = (((z * matS)⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) := by
      rw [mul_inv_rev]; rfl
    rw [e1, e2, QuotientGroup.eq, inv_inv, mem_iff n b hb, tup_mul, tup_mul, tup_inv, tup_mul]
    obtain ⟨p, q, r, s⟩ := matT_zpow (j : ℤ)
    have e3 : tup (matT ^ (j : ℤ)) = (1, (j : ℤ), 0, 1) := by simp only [tup, p, q, r, s]
    rw [e3]; exact hf
  have h := H _ hw
  rw [wsum_congr _ hw hn (Or.inl hx), wsum_congr _ hw hn (Or.inl hy)] at h
  have one : ((1 : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) = ((1⁻¹ : SLZ) : SLZ ⧸ Gam ((n : ℚ) / b)) := by rw [inv_one]
  have t1 : tup (1 : SLZ) = (1, 0, 0, 1) := rfl
  rw [one, cnt_eq n b hb, cnt_eq n b hb, t1] at h
  exact hc (by exact_mod_cast h)

/-- The powers of `T` and the signs are forced by the entry 943 and by the trace. -/
theorem forced {x y : SLZ} (hx : x.1 1 0 = 943) (hy : y.1 1 0 = 943) (ht : x.1 0 0 + x.1 1 1 = y.1 0 0 + y.1 1 1) {n : ℤ}
    {t : ℚ} {e : ℤ} (h : Rel t e x (y * matT ^ n)) :
    n = 0 ∧ t = ((y.1 0 0 : ℚ) - x.1 0 0) / 943 := by
  obtain ⟨a, b, c, d⟩ := matT_zpow n
  have h1 := h.c; have h2 := h.a; have h3 := h.d
  simp only [mul_e, a, b, c, d, hx, hy] at h1 h2 h3
  push_cast at h1 h2 h3
  have he1 : (e : ℚ) = 1 := by linarith
  rw [he1] at h2 h3
  have htq : ((x.1 0 0 : ℚ) + x.1 1 1) = y.1 0 0 + y.1 1 1 := by exact_mod_cast ht
  have hn : (n : ℚ) = 0 := by linarith
  refine ⟨by exact_mod_cast hn, ?_⟩
  field_simp; linarith

theorem ent {x : SLZ} {a b c d : ℤ} (h : tup x = (a, b, c, d)) : x.1 0 0 = a ∧ x.1 0 1 = b ∧ x.1 1 0 = c ∧ x.1 1 1 = d := by
  simpa only [tup, Prod.mk.injEq] using h

/-- **The two knots are not joined**, in any of the two orientations. -/
theorem not_joined : ¬ Joined g173 g196 := by
  obtain ⟨a1, a2, a3, a4⟩ := ent t173
  have t255 : tup (m (bw g196)) = (-255, 53, 943, -196) := by rw [tup_bw, t196]
  obtain ⟨b1, b2, b3, b4⟩ := ent t196
  obtain ⟨c1, c2, c3, c4⟩ := ent t255
  have hc : (m g173).1 1 0 ≠ 0 := by rw [a3]; norm_num
  rintro ⟨n, h | h⟩
  · obtain ⟨t, e, he, hr, H⟩ := weight_eq h hc
    rw [map_mul, m_Tz] at hr
    obtain ⟨hn, ht⟩ := forced a3 b3 (by rw [a1, a4, b1, b4]; norm_num) hr
    subst hn
    have ht' : t = ((-1 : ℤ) : ℚ) / ((41 : ℤ) : ℚ) := by rw [ht, a1, b1]; norm_num
    subst ht'
    let z : SLZ := ⟨!![-7, -3; 26, 11], by rw [Matrix.det_fin_two]; decide⟩
    have hz : tup z = (-7, -3, 26, 11) := rfl
    refine separate (-1) 41 (by norm_num) z 141 L173 L255 ?_ ?_ w173 ?_ H
    · rw [hz]; exact face41
    · rw [hz, count41.1, count41.2]; norm_num
    · rw [zpow_zero, mul_one]; exact w255
  · obtain ⟨t, e, he, hr, H⟩ := weight_eq h hc
    rw [map_mul, m_Tz] at hr
    obtain ⟨hn, ht⟩ := forced a3 c3 (by rw [a1, a4, c1, c4]; norm_num) hr
    subst hn
    have ht' : t = ((-2 : ℤ) : ℚ) / ((23 : ℤ) : ℚ) := by rw [ht, a1, c1]; norm_num
    subst ht'
    let z : SLZ := ⟨!![-11, -20; 60, 109], by rw [Matrix.det_fin_two]; decide⟩
    have hz : tup z = (-11, -20, 60, 109) := rfl
    refine separate (-2) 23 (by norm_num) z 17 L173 L196 ?_ ?_ w173 ?_ H
    · rw [hz]; exact face23
    · rw [hz, count23.1, count23.2]; norm_num
    · rw [zpow_zero, mul_one, bw_bw]; exact w196

/-! ## Every sequence of the chain presents one of the two knots -/

/-- Linked words have the same lower left entry, up to the sign. -/
theorem Linked.c {x y : Word} (h : Linked uL x y) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (m y).1 1 0 = e * (m x).1 1 0 := by
  obtain ⟨D, L, hD, hT, hS, h1, h2⟩ := h
  obtain ⟨e, he, hg⟩ := hS.compat uL
  have hT1 : Compat uL D 1 wT wT := by unfold Compat; rw [rep_T, hT, Int.cast_one, one_smul]
  have k1 := hg.trace uL evL evL_u hD
  have k2 := (hg.mul uL hT1).trace uL evL evL_u hD
  have hc : (m (right L)).1 1 0 = e * (m (left L)).1 1 0 := by
    simp only [map_mul, m_T, mul_e, matT00, matT01, matT10, matT11] at k2; linarith
  rcases h1.m uL evL evL_u with p | p <;> rcases h2.m uL evL evL_u with q | q <;> rw [p, q]
  · exact ⟨e, he, hc⟩
  · exact ⟨-e, by rcases he with rfl | rfl <;> simp, by rw [neg_e, hc]; ring⟩
  · exact ⟨-e, by rcases he with rfl | rfl <;> simp, by rw [neg_e, hc]; ring⟩
  · exact ⟨e, he, by rw [neg_e, neg_e, hc]; ring⟩

/-- If all the pieces have numerator `0`, so has the whole sequence. -/
theorem joinW_zero (F : List ℤ → Word) (x : List ℤ) (L : List (ℤ × List ℤ))
    (h : ∀ y ∈ x :: L.map Prod.snd, (m (F y)).1 1 0 = 0) : (m (joinW F x L)).1 1 0 = 0 := by
  induction L generalizing x with
  | nil => exact h x (by simp)
  | cons p L ih =>
    obtain ⟨d, y⟩ := p
    have h1 := h x (by simp)
    have h2 := ih y (fun z hz => h z (by simp only [List.map_cons, List.mem_cons] at hz ⊢; tauto))
    obtain ⟨_, _, c1, d1⟩ := matT_zpow d
    rw [joinW, map_mul, map_mul, m_Tz]
    simp only [mul_e, h1, h2, c1, d1]; ring

/-- A move keeps the numerator different from `0`, in both directions. -/
theorem Move.c_iff {a b : List ℤ} (H : Move a b) : (m (W a)).1 1 0 = 0 ↔ (m (W b)).1 1 0 = 0 := by
  have link : ∀ {x y : Word}, Linked uL x y → ((m x).1 1 0 = 0 ↔ (m y).1 1 0 = 0) := by
    intro x y h
    obtain ⟨e, he, h⟩ := h.c
    rw [h]; rcases he with rfl | rfl <;> simp
  cases H with
  | one x L hp =>
    have hb : (m (W (rjoin x L))).1 1 0 = (m (bw (W (rjoin x L)))).1 1 0 := by rw [m_bw, tau10]
    rw [hb]
    by_cases hex : ∃ y ∈ x :: L.map Prod.snd, (m (W y)).1 1 0 ≠ 0
    · obtain ⟨y, hy, hcy⟩ := hex
      apply link
      refine ⟨D1 uL (W y), pcs x L, D1_det uL evL evL_u uL_ne _ hcy, D1_T uL _, ?_, ?_, ?_⟩
      · refine pcs_simple uL (fun d => ?_) x L (fun z hz => piece_compat uL evL evL_u _ _ (hp y hy z hz))
        unfold Compat; rw [commute_zpow uL (D1_T uL _), Int.cast_one, one_smul]
      · rw [left_pcs, ← W_join]; exact PM.refl uL _
      · rw [right_pcs, ← bw_rjoin]; exact PM.refl uL _
    · push Not at hex
      rw [bw_rjoin, W_join, joinW_zero W x L hex, joinW_zero _ x L (fun y hy => by rw [m_bw, tau10]; exact hex y hy)]
  | two n B L =>
    by_cases hq : (m (W n)).1 1 0 = 0
    · rcases move2_degenerate uL evL evL_u n B L hq with h | h <;> rw [h]
      rw [neg_e, neg_eq_zero]
    · exact link (move2_linked uL evL evL_u n B L hq)

/-- Two matrices with the same nonzero lower left entry `c`, the same trace, and upper left entries equal modulo `c`, differ by
powers of `T`. -/
theorem same_up_to_T {x y : SLZ} (hc : x.1 1 0 ≠ 0) (h : y.1 1 0 = x.1 1 0) (ht : y.1 0 0 + y.1 1 1 = x.1 0 0 + x.1 1 1)
    {i : ℤ} (hi : y.1 0 0 = x.1 0 0 + i * x.1 1 0) : y = matT ^ i * x * matT ^ (-i) := by
  obtain ⟨a, b, c, d⟩ := matT_zpow i
  obtain ⟨a', b', c', d'⟩ := matT_zpow (-i)
  have hd : y.1 1 1 = x.1 1 1 - i * x.1 1 0 := by linarith
  apply SL_ext <;> simp only [mul_e, a, b, c, d, a', b', c', d']
  · rw [hi]; ring
  · have d1 := det_e x; have d2 := det_e y
    rw [hi, hd, h] at d2
    have : x.1 1 0 * (y.1 0 1 - ((1 * x.1 0 0 + i * x.1 1 0) * -i + (1 * x.1 0 1 + i * x.1 1 1) * 1)) = 0 := by
      linear_combination d1 - d2
    have := (mul_eq_zero.mp this).resolve_left hc
    linarith
  · rw [h]; ring
  · rw [hd]; ring

/-- The equation of note A for 943: `X (-451 - X) ≡ 1` has only four solutions. -/
theorem four_roots : ∀ a : ZMod 943, a * (-451 - a) = 1 → a = -173 ∨ a = -278 ∨ a = -196 ∨ a = -255 := by decide +kernel

/-- **Note A for 943.** A word linked with `g173` presents 943/173 or 943/196. -/
theorem linked_173 {y : Word} (h : Linked uL g173 y) : Pres g173 y ∨ Pres g196 y := by
  obtain ⟨a1, a2, a3, a4⟩ := ent t173
  obtain ⟨b1, b2, b3, b4⟩ := ent t196
  have t278 : tup (m (bw g173)) = (-278, 51, 943, -173) := by rw [tup_bw, t173]
  have t255 : tup (m (bw g196)) = (-255, 53, 943, -196) := by rw [tup_bw, t196]
  obtain ⟨c1, c2, c3, c4⟩ := ent t278
  obtain ⟨d1, d2, d3, d4⟩ := ent t255
  obtain ⟨t, e, he, hr, _⟩ := weight_eq h (by rw [a3]; norm_num)
  -- the matrix with the sign removed
  obtain ⟨Y, hY, hYc, hYt⟩ : ∃ Y : SLZ, Pm (m y) Y ∧ Y.1 1 0 = 943 ∧ Y.1 0 0 + Y.1 1 1 = -451 := by
    have h1 := hr.c; have h2 := hr.a; have h3 := hr.d
    rw [a3] at h1 h2 h3; rw [a1] at h2; rw [a4] at h3
    rcases he with rfl | rfl
    · refine ⟨m y, Or.inl rfl, ?_, ?_⟩
      · push_cast at h1; exact_mod_cast (by linarith : ((m y).1 1 0 : ℚ) = 943)
      · push_cast at h2 h3; exact_mod_cast (by linarith : ((m y).1 0 0 : ℚ) + (m y).1 1 1 = -451)
    · refine ⟨-m y, Or.inr (by rw [neg_neg]), ?_, ?_⟩
      · push_cast at h1; rw [neg_e]; exact_mod_cast (by linarith : (-(m y).1 1 0 : ℚ) = 943)
      · push_cast at h2 h3; rw [neg_e, neg_e]; exact_mod_cast (by linarith : (-(m y).1 0 0 : ℚ) + -(m y).1 1 1 = -451)
  have hd := det_e Y
  have hz : ((Y.1 0 0 : ℤ) : ZMod 943) * (-451 - ((Y.1 0 0 : ℤ) : ZMod 943)) = 1 := by
    have e1 : Y.1 0 0 * (-451 - Y.1 0 0) = 1 + 943 * Y.1 0 1 := by
      have : Y.1 1 1 = -451 - Y.1 0 0 := by linarith
      rw [this, hYc] at hd; linarith
    have e2 := congrArg (Int.cast : ℤ → ZMod 943) e1
    push_cast at e2
    have e3 : (943 : ZMod 943) = 0 := by decide +kernel
    rw [e3, zero_mul, add_zero] at e2; exact e2
  -- one of the four cases
  have conc : ∀ (w : Word) (r : ℤ), (m w).1 0 0 = r → (m w).1 1 0 = 943 → (m w).1 0 0 + (m w).1 1 1 = -451 →
      ((Y.1 0 0 : ℤ) : ZMod 943) = ((r : ℤ) : ZMod 943) → ∃ i j : ℤ, Pm (m y) (m (wT ^ i * w * wT ^ j)) := by
    intro w r h1 h2 h3 h4
    have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h4.symm
    obtain ⟨i, hi⟩ := h5
    refine ⟨i, -i, ?_⟩
    have := same_up_to_T (x := m w) (y := Y) (by rw [h2]; norm_num) (by rw [hYc, h2]) (by rw [hYt, h3]) (i := i)
      (by rw [h1, h2]; push_cast at hi; linarith)
    rw [map_mul, map_mul, m_Tz, m_Tz, ← this]; exact hY
  rcases four_roots _ hz with h | h | h | h
  · left; obtain ⟨i, j, hh⟩ := conc g173 (-173) a1 a3 (by rw [a1, a4]; norm_num) (by rw [h]; norm_num)
    exact ⟨i, j, Or.inl hh⟩
  · left; obtain ⟨i, j, hh⟩ := conc (bw g173) (-278) c1 c3 (by rw [c1, c4]; norm_num) (by rw [h]; norm_num)
    exact ⟨i, j, Or.inr hh⟩
  · right; obtain ⟨i, j, hh⟩ := conc g196 (-196) b1 b3 (by rw [b1, b4]; norm_num) (by rw [h]; norm_num)
    exact ⟨i, j, Or.inl hh⟩
  · right; obtain ⟨i, j, hh⟩ := conc (bw g196) (-255) d1 d3 (by rw [d1, d4]; norm_num) (by rw [h]; norm_num)
    exact ⟨i, j, Or.inr hh⟩

theorem Pres.refl (g : Word) : Pres g g := ⟨0, 0, Or.inl (Or.inl (by simp))⟩

/-- A word linked with `g173` presents the same knot 943/173. -/
theorem linked_173' {y : Word} (h : Linked uL g173 y) : Pres g173 y := by
  rcases linked_173 h with h1 | h1
  · exact h1
  · exact absurd (orientations uL evL evL_u (Pres.refl g173) h1 h) not_joined

theorem Pres.of_mul_T {g w : Word} {n : ℤ} (h : Pres g (w * wT ^ n)) : Pres g w := by
  obtain ⟨i, j, h⟩ := h
  have key : ∀ a : Word, Pm (m (w * wT ^ n)) (m (wT ^ i * a * wT ^ j)) → Pm (m w) (m (wT ^ i * a * wT ^ (j - n))) := by
    intro a h
    have h1 := Pm.mul h (Or.inl rfl : Pm (matT ^ (-n)) (matT ^ (-n)))
    have e1 : m (w * wT ^ n) * matT ^ (-n) = m w := by rw [map_mul, m_Tz]; group
    have e2 : m (wT ^ i * a * wT ^ j) * matT ^ (-n) = m (wT ^ i * a * wT ^ (j - n)) := by
      rw [map_mul, map_mul (m) _ (wT ^ (j - n)), m_Tz, m_Tz, mul_assoc, ← zpow_add, sub_eq_add_neg]
    rwa [e1, e2] at h1
  exact ⟨i, j - n, h.imp (key _) (key _)⟩

/-- **One step.** A move, in any direction, from a sequence of 943/173 leads to a sequence of 943/173. -/
theorem step_173 {a b : List ℤ} (H : Move a b ∨ Move b a) (ha : Pres g173 (W a)) : Pres g173 (W b) := by
  obtain ⟨a1, a2, a3, a4⟩ := ent t173
  have cg : (m g173).1 1 0 ≠ 0 := by rw [a3]; norm_num
  have ca := ha.c_ne cg
  have cb : (m (W b)).1 1 0 ≠ 0 := by
    rcases H with H | H
    · exact fun h => ca (H.c_iff.mpr h)
    · exact fun h => ca (H.c_iff.mp h)
  rcases Move.joined H ha (Pres.refl (W b)) cg cb with ⟨w, h1, h2⟩ | ⟨n, h | h⟩
  · -- the same knot
    obtain ⟨i, j, h1⟩ := h1
    obtain ⟨k, l, h2⟩ := h2
    -- `W b` is `w` up to powers of `T` and a reversal
    have inv : ∀ c d : Word, Pm (m w) (m (wT ^ k * c * wT ^ l)) → Pm (m w) (m (wT ^ i * d * wT ^ j)) →
        Pm (m c) (m (wT ^ (i - k) * d * wT ^ (j - l))) := by
      intro c d p q
      have r := Pm.mul (Pm.mul (Or.inl rfl : Pm (matT ^ (-k)) (matT ^ (-k))) (p.symm.trans q))
        (Or.inl rfl : Pm (matT ^ (-l)) (matT ^ (-l)))
      have e1 : matT ^ (-k) * m (wT ^ k * c * wT ^ l) * matT ^ (-l) = m c := by
        rw [map_mul, map_mul, m_Tz, m_Tz]; group
      have e2 : matT ^ (-k) * m (wT ^ i * d * wT ^ j) * matT ^ (-l) = m (wT ^ (i - k) * d * wT ^ (j - l)) := by
        simp only [map_mul, m_Tz]; rw [sub_eq_neg_add, sub_eq_add_neg, zpow_add, zpow_add]; simp only [mul_assoc]
      rwa [e1, e2] at r
    rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
    · exact ⟨_, _, Or.inl (inv _ _ h2 h1)⟩
    · exact ⟨_, _, Or.inr (inv _ _ h2 h1)⟩
    · have : Pres g173 (bw (W b)) := ⟨_, _, Or.inl (inv _ _ h2 h1)⟩
      have := this.bw; rwa [bw_bw] at this
    · have : Pres g173 (bw (W b)) := ⟨_, _, Or.inr (inv _ _ h2 h1)⟩
      have := this.bw; rwa [bw_bw] at this
  · exact (linked_173' h).of_mul_T
  · have := (linked_173' h).of_mul_T.bw; rwa [bw_bw] at this

/-! ## The final statement, with fractions -/

/-- The sequence `l` presents the rational knot `p/q`: its continued fraction is `± p / q'` with `q' ≡ q` or `q' q ≡ 1`
modulo `p` (Schubert's condition for the same knot). -/
def IsKnot (l : List ℤ) (p q : ℤ) : Prop :=
  ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e * (cf l).1 = p ∧ (e * (cf l).2 ≡ q [ZMOD p] ∨ e * (cf l).2 * q ≡ 1 [ZMOD p])

theorem four_roots' : ∀ a : ZMod 943, (a = 173 ∨ a * 173 = 1 → a = 173 ∨ a = 278) ∧ (a = 196 ∨ a * 196 = 1 → a = 196 ∨ a = 255) := by
  decide +kernel

/-- From a fraction to the word: a sequence of 943/173 presents `g173`. -/
theorem pres_of_knot {l : List ℤ} (h : IsKnot l 943 173) : Pres g173 (W l) := by
  obtain ⟨e, he, h1, h2⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := ent t173
  have t278 : tup (m (bw g173)) = (-278, 51, 943, -173) := by rw [tup_bw, t173]
  obtain ⟨c1, c2, c3, c4⟩ := ent t278
  obtain ⟨k1, k2⟩ := cf_eq l
  -- the matrix with the sign removed
  obtain ⟨Y, hY, hYc, hYa⟩ : ∃ Y : SLZ, Pm (m (W l)) Y ∧ Y.1 1 0 = 943 ∧ Y.1 0 0 = -(e * (cf l).2) := by
    rcases he with rfl | rfl
    · exact ⟨m (W l), Or.inl rfl, by rw [k2]; linarith, by rw [k1]; ring⟩
    · exact ⟨-m (W l), Or.inr (by rw [neg_neg]), by rw [neg_e, k2]; linarith, by rw [neg_e, k1]; ring⟩
  have hz : ((e * (cf l).2 : ℤ) : ZMod 943) = 173 ∨ ((e * (cf l).2 : ℤ) : ZMod 943) = 278 := by
    apply (four_roots' _).1
    rcases h2 with h2 | h2
    · left; have := (ZMod.intCast_eq_intCast_iff _ _ 943).mpr h2; simpa using this
    · right; have := (ZMod.intCast_eq_intCast_iff _ _ 943).mpr h2; simpa using this
  have hd := det_e Y
  -- a matrix with the same first column modulo 943 is the same up to powers of `T`
  have conc : ∀ (w : Word) (r : ℤ), (m w).1 0 0 = -r → (m w).1 1 0 = 943 → ((e * (cf l).2 : ℤ) : ZMod 943) = ((r : ℤ) : ZMod 943) →
      ∃ i j : ℤ, Pm (m (W l)) (m (wT ^ i * w * wT ^ j)) := by
    intro w r g1 g2 g3
    obtain ⟨i, hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp g3
    -- `T^(-i) Y` has the same first column as `w`, so it is `w T^j`
    let Z : SLZ := (m w)⁻¹ * (matT ^ (-i) * Y)
    obtain ⟨a, b, c, d⟩ := matT_zpow (-i)
    have hZ : Z.1 1 0 = 0 := by
      change ((m w)⁻¹ * (matT ^ (-i) * Y)).1 1 0 = 0
      simp only [mul_e, inv10, inv11, a, b, c, d, g1, g2, hYc, hYa]
      push_cast at hi; linear_combination (-943 : ℤ) * hi
    obtain ⟨j, hj⟩ := of_c_zero Z hZ
    have e1 : Y = matT ^ i * m w * Z := by
      change Y = matT ^ i * m w * ((m w)⁻¹ * (matT ^ (-i) * Y)); group
    refine ⟨i, j, hY.trans ?_⟩
    rw [map_mul, map_mul, m_Tz, m_Tz]
    rcases hj with hj | hj <;> rw [hj] at e1
    · exact Or.inl e1
    · right; rw [e1, mul_neg]
  rcases hz with hz | hz
  · obtain ⟨i, j, h⟩ := conc g173 173 a1 a3 (by rw [hz]; norm_num); exact ⟨i, j, Or.inl h⟩
  · obtain ⟨i, j, h⟩ := conc (bw g173) 278 c1 c3 (by rw [hz]; norm_num); exact ⟨i, j, Or.inr h⟩

/-- A sequence that presents `g173` is not a sequence of 943/196. -/
theorem not_knot_of_pres {l : List ℤ} (h : Pres g173 (W l)) : ¬ IsKnot l 943 196 := by
  obtain ⟨a1, a2, a3, a4⟩ := ent t173
  have t278 : tup (m (bw g173)) = (-278, 51, 943, -173) := by rw [tup_bw, t173]
  obtain ⟨c1, c2, c3, c4⟩ := ent t278
  obtain ⟨k1, k2⟩ := cf_eq l
  rintro ⟨e, he, h1, h2⟩
  have z943 : (943 : ZMod 943) = 0 := by decide +kernel
  have hz : ((e * (cf l).2 : ℤ) : ZMod 943) = 196 ∨ ((e * (cf l).2 : ℤ) : ZMod 943) = 255 := by
    apply (four_roots' _).2
    rcases h2 with h2 | h2
    · left; have := (ZMod.intCast_eq_intCast_iff _ _ 943).mpr h2; simpa using this
    · right; have := (ZMod.intCast_eq_intCast_iff _ _ 943).mpr h2; simpa using this
  have conc : ∀ (w : Word) (r : ℤ), (m w).1 0 0 = -r → (m w).1 1 0 = 943 → ∀ i j : ℤ, Pm (m (W l)) (m (wT ^ i * w * wT ^ j)) →
      ((e * (cf l).2 : ℤ) : ZMod 943) = ((r : ℤ) : ZMod 943) := by
    intro w r g1 g2 i j hp
    obtain ⟨a, b, c, d⟩ := matT_zpow i
    obtain ⟨a', b', c', d'⟩ := matT_zpow j
    have key : e * (cf l).2 = r - 943 * i := by
      rcases hp with hp | hp <;>
        · have u1 := congrArg (fun x : SLZ => x.1 0 0) hp
          have u2 := congrArg (fun x : SLZ => x.1 1 0) hp
          simp only [neg_e, map_mul, m_Tz, mul_e, a, b, c, d, a', b', c', d', k1, k2, g1, g2] at u1 u2
          rcases he with rfl | rfl <;> linarith
    rw [key]; push_cast; rw [z943]; ring
  have bad : ((e * (cf l).2 : ℤ) : ZMod 943) = 173 ∨ ((e * (cf l).2 : ℤ) : ZMod 943) = 278 := by
    obtain ⟨i, j, h | h⟩ := h
    · left; rw [conc g173 173 a1 a3 i j h]; norm_num
    · right; rw [conc (bw g173) 278 c1 c3 i j h]; norm_num
  have ne : ∀ a : ZMod 943, (a = 196 ∨ a = 255) → (a = 173 ∨ a = 278) → False := by decide +kernel
  exact ne _ hz bad

/-- **The theorem.** No chain of moves of Theorems 7.10 and 6.8 of Lawrence and Rosenstein, used in both directions, of any
length and with sequences of any length, leads from a sequence of the knot 943/173 to a sequence of the knot 943/196. -/
theorem no_chain_943 {a b : List ℤ} (chain : Relation.ReflTransGen (fun a b => Move a b ∨ Move b a) a b)
    (ha : IsKnot a 943 173) : ¬ IsKnot b 943 196 := by
  apply not_knot_of_pres
  induction chain with
  | refl => exact pres_of_knot ha
  | tail _ h ih => exact step_173 h ih

/-- The statement is not empty: both knots have sequences. -/
theorem both_knots : IsKnot [6, 2, 6, 3, 2, 4] 943 173 ∧ IsKnot [5, 6, 2, 2, 4, 4] 943 196 := by
  refine ⟨⟨1, Or.inl rfl, by decide, Or.inl ?_⟩, ⟨1, Or.inl rfl, by decide, Or.inl ?_⟩⟩ <;>
    (unfold Int.ModEq; decide)
end Obstruction

#print axioms Obstruction.not_joined
#print axioms Obstruction.no_chain_943
#print axioms Obstruction.both_knots

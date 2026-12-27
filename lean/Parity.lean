/-
A parity that no pivot move can change.
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

* `depends_only_on_matrix`: in a group with `s ^ 2 = 1` and `(s t) ^ 3 = 1`, two words in `s`, `t` with the same
  matrix, up to sign, have the same value.
* `same_pieces`: pieces that keep the state `(0 : 1)`, put in the opposite order, have the same parity.
* `fix_of_dvd`: a piece whose numerator is a multiple of `l` keeps this state.
* `no_pivot_23`, `no_pivot_41`: if the numerators of all the pieces are multiples of 23 (or all of 41), putting them in
  the opposite order never leads from the knot 943/173 to the knot 943/196.

Not in this file: why the numerators of the pieces of a pivot move must be multiples of 23, or all of 41 (PROOF.md, step 2).
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

namespace Parity
open Matrix

abbrev SL := SpecialLinearGroup (Fin 2) ℤ
/-- Words in the letters `S` (true) and `T` (false), and their inverses. -/
abbrev W := FreeGroup Bool

def mS : SL := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩
def mT : SL := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- Value of a word in a group. -/
def val {G : Type} [Group G] (s t : G) : W →* G := FreeGroup.lift fun b => if b then s else t

/-! ## A normal form for words: `r ^ b * (s r^e₁) * ... * (s r^eₙ) * s ^ c`, with `r = s t` -/

structure NF where
  b : ℕ
  l : List Bool
  c : Bool

section group
variable {G : Type} [Group G]

def blk (s r : G) (e : Bool) : G := if e then s * (r * r) else s * r
def NF.eval (s r : G) (n : NF) : G := r ^ n.b * (n.l.reverse.map (blk s r)).prod * if n.c then s else 1

def NF.mulS (n : NF) : NF := ⟨n.b, n.l, !n.c⟩
def NF.mulR : NF → NF
  | ⟨b, l, true⟩ => ⟨b, false :: l, false⟩
  | ⟨b, [], false⟩ => ⟨(b + 1) % 3, [], false⟩
  | ⟨b, false :: l, false⟩ => ⟨b, true :: l, false⟩
  | ⟨b, true :: l, false⟩ => ⟨b, l, true⟩

lemma eval_mulS {s r : G} (hs : s * s = 1) (n : NF) : n.mulS.eval s r = n.eval s r * s := by
  rcases n with ⟨b, l, c⟩
  cases c <;> simp [NF.eval, NF.mulS, mul_assoc, hs]

lemma eval_mulR {s r : G} (hr : r * (r * r) = 1) (n : NF) : n.mulR.eval s r = n.eval s r * r := by
  rcases n with ⟨b, l, c⟩
  cases c
  · rcases l with _ | ⟨e, l⟩
    · have h3 : r ^ 3 = 1 := by rw [pow_succ', pow_two]; exact hr
      simp only [NF.eval, NF.mulR, List.reverse_nil, List.map_nil, List.prod_nil, mul_one,
        Bool.false_eq_true, ite_false]
      rw [← pow_eq_pow_mod _ h3, pow_succ]
    · cases e <;> simp [NF.eval, NF.mulR, blk, mul_assoc, hr]
  · simp [NF.eval, NF.mulR, blk, mul_assoc]

lemma mulR_b (n : NF) (h : n.b < 3) : n.mulR.b < 3 := by
  rcases n with ⟨b, l, c⟩
  cases c
  · rcases l with _ | ⟨e, l⟩
    · exact Nat.mod_lt _ (by norm_num)
    · cases e <;> exact h
  · exact h
end group

/-- Every word has a normal form, the same in all groups with the two relations. -/
lemma exists_nf (w : W) : ∃ n : NF, n.b < 3 ∧ ∀ (G : Type) [Group G] (s t : G), s * s = 1 →
    (s * t) * ((s * t) * (s * t)) = 1 → val s t w = n.eval s (s * t) := by
  -- right multiplication by a letter
  have key : ∀ (L : List (Bool × Bool)), ∃ n : NF, n.b < 3 ∧ ∀ (G : Type) [Group G] (s t : G), s * s = 1 →
      (s * t) * ((s * t) * (s * t)) = 1 → val s t (FreeGroup.mk L) = n.eval s (s * t) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => exact ⟨⟨0, [], false⟩, by norm_num, fun G _ s t _ _ => by simp [NF.eval, val]⟩
    | append_singleton L x ih =>
      obtain ⟨n, hb, hn⟩ := ih
      have e : ∀ (G : Type) [Group G] (s t : G), val s t (FreeGroup.mk (L ++ [x])) =
          val s t (FreeGroup.mk L) * (if x.2 then (if x.1 then s else t) else (if x.1 then s else t)⁻¹) := by
        intro G _ s t
        rw [← FreeGroup.mul_mk, map_mul]
        congr 1
        rcases x with ⟨a, b⟩
        cases a <;> cases b <;> simp [val]
      rcases x with ⟨a, b⟩
      have si : ∀ (G : Type) [Group G] (s : G), s * s = 1 → s⁻¹ = s := fun G _ s h => inv_eq_of_mul_eq_one_left h
      cases a
      · cases b
        · -- multiplication by `t⁻¹ = r r s`
          refine ⟨n.mulR.mulR.mulS, mulR_b _ (mulR_b _ hb), fun G _ s t hs hr => ?_⟩
          rw [e, hn G s t hs hr, eval_mulS hs, eval_mulR hr, eval_mulR hr]
          have : t⁻¹ = (s * t) * (s * t) * s := by
            rw [inv_eq_iff_mul_eq_one]
            calc t * ((s * t) * (s * t) * s) = s⁻¹ * ((s * t) * ((s * t) * (s * t))) * s := by group
              _ = 1 := by rw [hr]; group
          simp [this, mul_assoc]
        · -- multiplication by `t = s r`
          refine ⟨n.mulS.mulR, mulR_b _ hb, fun G _ s t hs hr => ?_⟩
          rw [e, hn G s t hs hr, eval_mulR hr, eval_mulS hs]
          have : t = s * (s * t) := by rw [← mul_assoc, hs, one_mul]
          simp only [Bool.false_eq_true, ite_false, ite_true, mul_assoc]
          rw [← this]
      · refine ⟨n.mulS, hb, fun G _ s t hs hr => ?_⟩
        rw [e, hn G s t hs hr, eval_mulS hs]
        cases b <;> simp [si G s hs]
  obtain ⟨L, rfl⟩ := Quot.exists_rep w
  exact key L

/-! ## A normal form equal to `± 1` is empty -/

/-- Up to sign, the entries are not negative, and at least 1 on the diagonal. -/
def Pos (M : SL) (k : ℤ) : Prop := ∃ e : ℤ, e * e = 1 ∧ 1 ≤ e * M.1 0 0 ∧ 0 ≤ e * M.1 0 1 ∧ 0 ≤ e * M.1 1 0 ∧
  1 ≤ e * M.1 1 1 ∧ k ≤ e * M.1 0 0 + e * M.1 0 1 + e * M.1 1 0 + e * M.1 1 1

lemma blk_false : (blk mS (mS * mT) false).1 = !![-1, -1; 0, -1] := by decide +kernel
lemma blk_true : (blk mS (mS * mT) true).1 = !![-1, 0; -1, -1] := by decide +kernel
lemma s_coe : mS.1 = !![0, -1; 1, 0] := rfl
lemma r_coe : (mS * mT : SL).1 = !![0, -1; 1, 1] := by decide +kernel

lemma pos_blk {M : SL} {k : ℤ} (h : Pos M k) (e : Bool) : Pos (M * blk mS (mS * mT) e) (k + 1) := by
  obtain ⟨a, ha, h1, h2, h3, h4, h5⟩ := h
  refine ⟨-a, by linarith, ?_⟩
  cases e
  · rw [SpecialLinearGroup.coe_mul, blk_false]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rw [SpecialLinearGroup.coe_mul, blk_true]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma pos_prod (l : List Bool) : ∃ k : ℤ, 2 ≤ k ∧ (l ≠ [] → 3 ≤ k) ∧
    Pos (l.reverse.map (blk mS (mS * mT))).prod k := by
  induction l with
  | nil => exact ⟨2, le_rfl, by simp, 1, by norm_num, by simp⟩
  | cons e l ih =>
    obtain ⟨k, h1, -, h3⟩ := ih
    refine ⟨k + 1, by omega, fun _ => by omega, ?_⟩
    simpa using pos_blk h3 e

lemma nf_trivial (n : NF) (hb : n.b < 3) (h : n.eval mS (mS * mT) = 1 ∨ n.eval mS (mS * mT) = -1) :
    n = ⟨0, [], false⟩ := by
  rcases n with ⟨b, l, c⟩
  obtain ⟨k, k2, k3, a, ha, h1, h2, h3, h4, h5⟩ := pos_prod l
  set P := (l.reverse.map (blk mS (mS * mT))).prod with hP
  have eq : ∃ s : ℤ, s * s = 1 ∧ (mS * mT : SL).1 ^ b * P.1 * (if c then mS.1 else 1) = s • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h' : (mS * mT) ^ b * P * (if c then mS else 1) = 1 ∨ (mS * mT) ^ b * P * (if c then mS else 1) = -1 := h
    rcases h' with h | h
    · refine ⟨1, by norm_num, ?_⟩
      have := congrArg Subtype.val h
      cases c <;> simpa only [ite_true, Bool.false_eq_true, ite_false, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one, one_smul] using this
    · refine ⟨-1, by norm_num, ?_⟩
      have := congrArg Subtype.val h
      cases c <;> simpa only [ite_true, Bool.false_eq_true, ite_false, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one, SpecialLinearGroup.coe_neg, neg_smul, one_smul] using this
  obtain ⟨s, hs, eq⟩ := eq
  have as : a = 1 ∨ a = -1 := by
    have : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  have ss : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  have m : ∀ i j, ((mS * mT : SL).1 ^ b * P.1 * (if c then mS.1 else 1)) i j = (s • (1 : Matrix (Fin 2) (Fin 2) ℤ)) i j :=
    fun i j => by rw [eq]
  rw [r_coe, s_coe] at m
  have m00 := m 0 0
  have m01 := m 0 1
  have m10 := m 1 0
  have m11 := m 1 1
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by simp only at hb; omega
  rcases hb' with rfl | rfl | rfl <;> cases c <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] at m00 m01 m10 m11 <;>
    rcases as with rfl | rfl <;> rcases ss with rfl | rfl <;>
    first
    | (exfalso; omega)
    | (by_cases hl : l = []
       · subst hl; rfl
       · have := k3 hl; exfalso; omega)

/-- **The value of a word depends only on its matrix, up to sign.** -/
theorem depends_only_on_matrix {G : Type} [Group G] {s t : G} (hs : s * s = 1)
    (hr : (s * t) * ((s * t) * (s * t)) = 1) {w w' : W}
    (h : val mS mT w = val mS mT w' ∨ val mS mT w = -val mS mT w') : val s t w = val s t w' := by
  suffices H : ∀ x : W, (val mS mT x = 1 ∨ val mS mT x = -1) → val s t x = 1 by
    have := H (w * w'⁻¹) (by
      rw [map_mul, map_inv]
      rcases h with h | h <;> rw [h]
      · left; simp
      · right; ext i j; simp [neg_mul])
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    exact this
  intro x hx
  obtain ⟨n, hb, hn⟩ := exists_nf x
  -- in PSL
  let q : SL →* SL ⧸ Subgroup.center SL := QuotientGroup.mk' _
  have cen : ∀ M : SL, (M = 1 ∨ M = -1) ↔ q M = 1 := by
    intro M
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    · rintro ⟨r, hr, h⟩
      have : (r - 1) * (r + 1) = 0 := by simp at hr; rcases hr with rfl | rfl <;> norm_num
      rcases mul_eq_zero.mp this with h' | h'
      · left; obtain rfl : r = 1 := by omega
        ext i j; rw [← h]; simp
      · right; obtain rfl : r = -1 := by omega
        ext i j; rw [← h]; fin_cases i <;> fin_cases j <;> simp
  have vq : ∀ x : W, q (val mS mT x) = val (q mS) (q mT) x := by
    intro x
    have : q.comp (val mS mT) = val (q mS) (q mT) := by
      ext b; cases b <;> simp [val]
    exact DFunLike.congr_fun this x
  have eq : ∀ n : NF, q (n.eval mS (mS * mT)) = n.eval (q mS) (q mS * q mT) := by
    intro n
    have : ∀ l : List Bool, q (l.map (blk mS (mS * mT))).prod = (l.map (blk (q mS) (q mS * q mT))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih => cases e <;> simp [ih, blk]
    rcases n with ⟨b, l, c⟩
    have := this l.reverse
    cases c <;> simp only [NF.eval, map_mul, map_pow, this, ite_true, Bool.false_eq_true, ite_false, map_one]
  have r1 : q mS * q mS = 1 := by
    rw [← map_mul, ← cen]; right; decide +kernel
  have r2 : (q mS * q mT) * ((q mS * q mT) * (q mS * q mT)) = 1 := by
    simp only [← map_mul]
    rw [← cen]; right; decide +kernel
  have : n = ⟨0, [], false⟩ := by
    refine nf_trivial n hb ((cen _).mpr ?_)
    rw [eq, ← hn _ _ _ r1 r2, ← vq]
    exact (cen _).mp hx
  rw [hn G s t hs hr, this]
  simp [NF.eval]

/-! ## The states and the marked steps -/

/-- `none` is the state `(0 : 1)`, `some x` is `(1 : x)`. The second number counts the marked steps, modulo 2. -/
abbrev St (l : ℕ) := Option (ZMod l) × ZMod 2

variable (l : ℕ) (mark : List (ZMod l))

def bit (x : ZMod l) : ZMod 2 := if x ∈ mark then 1 else 0

def stepS : St l → St l
  | (none, b) => (some 0, b)
  | (some x, b) => (if x = 0 then none else some (-x ^ (l - 2)), b)
def stepT : St l → St l
  | (none, b) => (none, b)
  | (some x, b) => (some (x + 1), b + bit l mark x)
def stepT' : St l → St l
  | (none, b) => (none, b)
  | (some x, b) => (some (x - 1), b - bit l mark (x - 1))

def permT : Equiv.Perm (St l) where
  toFun := stepT' l mark
  invFun := stepT l mark
  left_inv := by rintro ⟨_ | x, b⟩ <;> simp [stepT, stepT']
  right_inv := by rintro ⟨_ | x, b⟩ <;> simp [stepT, stepT']

/-- What we check by computation: the inverses modulo `l`, and `S S` and `S T S T S T` come back, with an even count. -/
structure Good (l : ℕ) (mark : List (ZMod l)) : Prop where
  one : (1 : ZMod l) ≠ 0
  inv : ∀ x : ZMod l, x ≠ 0 → x * x ^ (l - 2) = 1
  ss : ∀ x, stepS l (stepS l x) = x
  st : ∀ x, stepS l (stepT' l mark (stepS l (stepT' l mark (stepS l (stepT' l mark x))))) = x

variable {l mark}

def permS (h : Good l mark) : Equiv.Perm (St l) := ⟨stepS l, stepS l, h.ss, h.ss⟩

/-- A word acts on the states: `w` sends a state `x` to `x · w⁻¹`. -/
def act (h : Good l mark) : W →* Equiv.Perm (St l) := val (permS h) (permT l mark)

lemma act_eq (h : Good l mark) {w w' : W} (e : val mS mT w = val mS mT w' ∨ val mS mT w = -val mS mT w') :
    act h w = act h w' :=
  depends_only_on_matrix (Equiv.ext h.ss) (Equiv.ext h.st) e

/-- The counter is only translated. -/
lemma act_shift (h : Good l mark) (w : W) : ∀ x : St l, act h w (x.1, x.2 + 1) = ((act h w x).1, (act h w x).2 + 1) := by
  let c : Equiv.Perm (St l) := ⟨fun x => (x.1, x.2 + 1), fun x => (x.1, x.2 - 1), fun x => by simp, fun x => by simp⟩
  have hs : Commute c (permS h) := by
    refine Equiv.ext ?_; rintro ⟨_ | x, b⟩ <;> rfl
  have ht : Commute c (permT l mark) := by
    refine Equiv.ext ?_
    rintro ⟨_ | x, b⟩
    · rfl
    · simp only [c, permT, stepT', Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
      rw [Prod.mk.injEq]; exact ⟨rfl, by ring⟩
  have : Commute c (act h w) := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of b => cases b <;> simpa [act, val] using by assumption
    | inv_of b hb => rw [map_inv]; exact hb.inv_right
    | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  intro x
  exact (Equiv.ext_iff.mp this x).symm

/-- The word keeps the state `(0 : 1)`. -/
def Fix (h : Good l mark) (w : W) : Prop := (act h w (none, 0)).1 = none
/-- The parity of a word. -/
def par (h : Good l mark) (w : W) : ZMod 2 := (act h w (none, 0)).2

lemma act_fix (h : Good l mark) {w : W} (hw : Fix h w) (b : ZMod 2) : act h w (none, b) = (none, b + par h w) := by
  have e0 : act h w (none, 0) = (none, par h w) := Prod.ext hw rfl
  have hb : b = 0 ∨ b = 0 + 1 := by revert b; decide
  rcases hb with rfl | rfl
  · rw [e0, zero_add]
  · rw [show ((none, 0 + 1) : St l) = (((none, 0) : St l).1, ((none, 0) : St l).2 + 1) from rfl, act_shift, e0]
    simp [add_comm]

lemma mul_fix (h : Good l mark) {v w : W} (hv : Fix h v) (hw : Fix h w) :
    Fix h (v * w) ∧ par h (v * w) = par h v + par h w := by
  have : act h (v * w) (none, 0) = (none, par h v + par h w) := by
    rw [map_mul, Equiv.Perm.mul_apply, act_fix h hw, act_fix h hv]; simp [add_comm]
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma prod_fix (h : Good l mark) (L : List W) (hL : ∀ w ∈ L, Fix h w) :
    Fix h L.prod ∧ par h L.prod = (L.map (par h)).sum := by
  induction L with
  | nil => simp [Fix, par]
  | cons w L ih =>
    have i := ih fun v hv => hL v (by simp [hv])
    have := mul_fix h (hL w (by simp)) i.1
    simpa [i.2] using this

/-- **The same pieces, in the opposite order, have the same parity.** -/
theorem same_pieces (h : Good l mark) (L : List W) (hL : ∀ w ∈ L, Fix h w) :
    par h L.reverse.prod = par h L.prod := by
  rw [(prod_fix h L hL).2, (prod_fix h _ fun w hw => hL w (List.mem_reverse.mp hw)).2, List.map_reverse,
    List.sum_reverse]

/-! ## The state is read on the lower row of the matrix -/

/-- The state of a lower row `(c, d)`. -/
def row (l : ℕ) (c d : ZMod l) : Option (ZMod l) := if c = 0 then none else some (d * c ^ (l - 2))

lemma mul_nz (h : Good l mark) {x y : ZMod l} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro e
  apply hy
  calc y = (x * x ^ (l - 2)) * y := by rw [h.inv x hx, one_mul]
    _ = x ^ (l - 2) * (x * y) := by ring
    _ = 0 := by rw [e, mul_zero]

lemma pow_nz (h : Good l mark) {x : ZMod l} (hx : x ≠ 0) : x ^ (l - 2) ≠ 0 := by
  intro e
  have := h.inv x hx
  rw [e, mul_zero] at this
  exact h.one this.symm

lemma cancel (h : Good l mark) {a x y : ZMod l} (ha : a ≠ 0) (e : a * x = a * y) : x = y := by
  calc x = (a * a ^ (l - 2)) * x := by rw [h.inv a ha, one_mul]
    _ = a ^ (l - 2) * (a * x) := by ring
    _ = (a * a ^ (l - 2)) * y := by rw [e]; ring
    _ = y := by rw [h.inv a ha, one_mul]

lemma v1 : (val mS mT (FreeGroup.mk [(false, false)])⁻¹).1 = !![1, 1; 0, 1] := by decide +kernel
lemma v2 : (val mS mT (FreeGroup.mk [(false, true)])⁻¹).1 = !![1, -1; 0, 1] := by decide +kernel
lemma v3 : (val mS mT (FreeGroup.mk [(true, false)])⁻¹).1 = !![0, -1; 1, 0] := by decide +kernel
lemma v4 : (val mS mT (FreeGroup.mk [(true, true)])⁻¹).1 = !![0, 1; -1, 0] := by decide +kernel

lemma act_row (h : Good l mark) (w : W) :
    (act h w (none, 0)).1 = row l ((val mS mT w⁻¹).1 1 0 : ℤ) ((val mS mT w⁻¹).1 1 1 : ℤ) := by
  -- one letter
  have S1 : ∀ (c d : ZMod l) (b : ZMod 2), (c ≠ 0 ∨ d ≠ 0) → (stepS l (row l c d, b)).1 = row l (-d) c := by
    intro c d b hcd
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by tauto
      subst hc; simp [row, stepS, hd]
    · by_cases hd : d = 0
      · subst hd; simp [row, stepS, hc]
      · have h1 := h.inv _ hc
        have h2 := h.inv _ hd
        have h3 := h.inv _ (neg_ne_zero.mpr hd)
        have h4 := h.inv _ (pow_nz h hc)
        have hp := mul_nz h hd (pow_nz h hc)
        simp only [row, hc, ite_false, stepS, hp, neg_eq_zero, hd, Option.some.injEq]
        have h5 := h.inv _ hp
        have e1 : -d * (c * (-d) ^ (l - 2)) = -d * -(d * c ^ (l - 2)) ^ (l - 2) := by
          have : d * (d * c ^ (l - 2)) ^ (l - 2) = c := by
            calc d * (d * c ^ (l - 2)) ^ (l - 2) = (c * c ^ (l - 2)) * (d * (d * c ^ (l - 2)) ^ (l - 2)) := by rw [h1, one_mul]
              _ = c * ((d * c ^ (l - 2)) * (d * c ^ (l - 2)) ^ (l - 2)) := by ring
              _ = c := by rw [h5, mul_one]
          calc -d * (c * (-d) ^ (l - 2)) = c * (-d * (-d) ^ (l - 2)) := by ring
            _ = c := by rw [h3, mul_one]
            _ = d * (d * c ^ (l - 2)) ^ (l - 2) := this.symm
            _ = _ := by ring
        exact (cancel h (neg_ne_zero.mpr hd) e1).symm
  have T1 : ∀ (c d : ZMod l) (b : ZMod 2), (stepT' l mark (row l c d, b)).1 = row l c (d - c) := by
    intro c d b
    by_cases hc : c = 0
    · simp [row, stepT', hc]
    · have h1 := h.inv _ hc
      simp only [row, hc, ite_false, stepT', sub_mul, h1]
  have T2 : ∀ (c d : ZMod l) (b : ZMod 2), (stepT l mark (row l c d, b)).1 = row l c (d + c) := by
    intro c d b
    by_cases hc : c = 0
    · simp [row, stepT, hc]
    · have h1 := h.inv _ hc
      simp only [row, hc, ite_false, stepT, add_mul, h1]
  have nz : ∀ M : SL, ((M.1 1 0 : ℤ) : ZMod l) ≠ 0 ∨ ((M.1 1 1 : ℤ) : ZMod l) ≠ 0 := by
    intro M
    by_contra hh
    push Not at hh
    have := congrArg (Int.cast : ℤ → ZMod l) (M.2)
    rw [det_fin_two] at this
    push_cast at this
    rw [hh.1, hh.2] at this
    simp only [mul_zero, sub_zero] at this
    exact h.one this.symm
  -- words
  have key : ∀ L : List (Bool × Bool), (act h (FreeGroup.mk L) (none, 0)).1 =
      row l ((val mS mT (FreeGroup.mk L)⁻¹).1 1 0 : ℤ) ((val mS mT (FreeGroup.mk L)⁻¹).1 1 1 : ℤ) := by
    intro L
    induction L with
    | nil =>
      have : (FreeGroup.mk [] : W) = 1 := rfl
      simp [this, row]
    | cons x L ih =>
      have e : (FreeGroup.mk (x :: L) : W) = FreeGroup.mk [x] * FreeGroup.mk L := by simp
      rw [e, map_mul, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
      set M := val mS mT (FreeGroup.mk L)⁻¹
      set y := act h (FreeGroup.mk L) (none, 0) with hy
      have hy' : y = (row l ((M.1 1 0 : ℤ)) ((M.1 1 1 : ℤ)), y.2) := Prod.ext ih rfl
      rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases x with ⟨a, b⟩
      rw [hy']
      cases a <;> cases b
      · have a1 : act h (FreeGroup.mk [(false, false)]) = (permT l mark)⁻¹ := by simp [act, val]
        have a2 := v1
        rw [a1, a2]
        refine (T2 _ _ _).trans ?_
        congr 1 <;> push_cast <;> simp [add_comm]
      · have a1 : act h (FreeGroup.mk [(false, true)]) = permT l mark := by simp [act, val]
        have a2 := v2
        rw [a1, a2]
        refine (T1 _ _ _).trans ?_
        congr 1 <;> push_cast <;> simp [sub_eq_add_neg, add_comm]
      · have a1 : act h (FreeGroup.mk [(true, false)]) = (permS h)⁻¹ := by simp [act, val]
        have a2 := v3
        rw [a1, a2]
        refine (S1 _ _ _ (nz M)).trans ?_
        have := nz M
        simp only [row]
        by_cases hd : ((M.1 1 1 : ℤ) : ZMod l) = 0
        · simp [hd]
        · have n1 := h.inv _ hd
          have n2 := h.inv _ (neg_ne_zero.mpr hd)
          have : (-((M.1 1 1 : ℤ) : ZMod l)) ^ (l - 2) = -(((M.1 1 1 : ℤ) : ZMod l)) ^ (l - 2) := by
            apply cancel h (neg_ne_zero.mpr hd)
            rw [n2, neg_mul_neg, n1]
          simp [hd, this]
      · have a1 : act h (FreeGroup.mk [(true, true)]) = permS h := by simp [act, val]
        have a2 := v4
        rw [a1, a2]
        refine (S1 _ _ _ (nz M)).trans ?_
        congr 1 <;> push_cast <;> simp
  obtain ⟨L, rfl⟩ := Quot.exists_rep w
  exact key L

/-- A word keeps the state `(0 : 1)` when the lower left entry of its matrix is a multiple of `l`. -/
lemma fix_of_dvd (h : Good l mark) {w : W} (hw : (l : ℤ) ∣ (val mS mT w).1 1 0) : Fix h w := by
  unfold Fix
  rw [act_row, map_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have : (((val mS mT w).1 1 0 : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw
  simp [row, this]

/-! ## The two knots -/

/-- The word of a sequence: `S T^n₁ S T^n₂ S ... S`. Its lower left entry is the numerator, up to sign. -/
def word : List ℤ → W
  | [] => FreeGroup.of true
  | n :: L => FreeGroup.of true * FreeGroup.of false ^ n * word L

def tw (n : ℤ) : W := FreeGroup.of false ^ n

lemma tw_fix (h : Good l mark) (n : ℤ) : Fix h (tw n) ∧ par h (tw n) = 0 := by
  have : act h (tw n) (none, 0) = (none, 0) := by
    rw [tw, map_zpow]
    refine Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ?_ n
    simp [act, val, permT, stepT']
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- `w` is a presentation of the fraction of `g`: same matrix up to sign and twists at the two ends. -/
def Pres (w g : W) : Prop := ∃ a b : ℤ, val mS mT w = val mS mT (tw a * g * tw b) ∨
  val mS mT w = -val mS mT (tw a * g * tw b)

lemma par_pres (h : Good l mark) {w g : W} (hg : Fix h g) (hw : Pres w g) : par h w = par h g := by
  obtain ⟨a, b, e⟩ := hw
  have h1 := mul_fix h (tw_fix h a).1 hg
  have h2 := mul_fix h h1.1 (tw_fix h b).1
  have : par h w = par h (tw a * g * tw b) := by unfold par; rw [act_eq h e]
  rw [this, h2.2, h1.2, (tw_fix h a).2, (tw_fix h b).2]; simp

/-- Sequences for 943/173, 943/278 (the same knot), 943/196 and 943/255 (the same knot). -/
def g173 : W := word [6, 2, 6, 3, 2, 4]
def g278 : W := word [4, 2, 3, 6, 2, 6]
def g196 : W := word [5, 6, 2, 2, 4, 4]
def g255 : W := word [4, 4, 2, 2, 6, 5]

/-- These words are presentations of the four fractions: the first column of the matrix is `(-q, 943)`. -/
theorem fractions : ∀ x ∈ [(g173, (173 : ℤ)), (g278, 278), (g196, 196), (g255, 255)],
    (val mS mT x.1).1 0 0 = -x.2 ∧ (val mS mT x.1).1 1 0 = 943 := by
  decide +kernel

/-- 278 is the inverse of 173, and 255 the inverse of 196. -/
theorem inverses : (173 * 278) % 943 = 1 ∧ (196 * 255) % 943 = 1 := by decide

theorem good23 : Good 23 [11, 21] := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem good41 : Good 41 [12, 16] := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem parities23 : (Fix good23 g173 ∧ Fix good23 g278 ∧ Fix good23 g196 ∧ Fix good23 g255) ∧
    par good23 g173 = 1 ∧ par good23 g278 = 1 ∧ par good23 g196 = 0 ∧ par good23 g255 = 0 := by
  unfold Fix par; decide +kernel
theorem parities41 : (Fix good41 g173 ∧ Fix good41 g278 ∧ Fix good41 g196 ∧ Fix good41 g255) ∧
    par good41 g173 = 0 ∧ par good41 g278 = 0 ∧ par good41 g196 = 1 ∧ par good41 g255 = 1 := by
  unfold Fix par; decide +kernel

/-- **No pivot move, for 23.** A word for the first knot is cut into pieces (and twists) whose lower left entries are
multiples of 23. The same pieces in the opposite order never give the second knot. -/
theorem no_pivot_23 (L : List W) (hL : ∀ w ∈ L, (23 : ℤ) ∣ (val mS mT w).1 1 0)
    (h1 : Pres L.prod g173 ∨ Pres L.prod g278) : ¬ (Pres L.reverse.prod g196 ∨ Pres L.reverse.prod g255) := by
  have e := same_pieces good23 L fun w hw => fix_of_dvd good23 (hL w hw)
  obtain ⟨⟨f1, f2, f3, f4⟩, p1, p2, p3, p4⟩ := parities23
  rintro (h2 | h2) <;> rcases h1 with h1 | h1 <;>
    simp only [par_pres good23 f1, par_pres good23 f2, par_pres good23 f3, par_pres good23 f4, h1, h2, p1, p2, p3, p4] at e <;>
    exact absurd e (by decide)

/-- **No pivot move, for 41.** -/
theorem no_pivot_41 (L : List W) (hL : ∀ w ∈ L, (41 : ℤ) ∣ (val mS mT w).1 1 0)
    (h1 : Pres L.prod g173 ∨ Pres L.prod g278) : ¬ (Pres L.reverse.prod g196 ∨ Pres L.reverse.prod g255) := by
  have e := same_pieces good41 L fun w hw => fix_of_dvd good41 (hL w hw)
  obtain ⟨⟨f1, f2, f3, f4⟩, p1, p2, p3, p4⟩ := parities41
  rintro (h2 | h2) <;> rcases h1 with h1 | h1 <;>
    simp only [par_pres good41 f1, par_pres good41 f2, par_pres good41 f3, par_pres good41 f4, h1, h2, p1, p2, p3, p4] at e <;>
    exact absurd e (by decide)

end Parity
#print axioms Parity.depends_only_on_matrix
#print axioms Parity.no_pivot_23
#print axioms Parity.no_pivot_41
#print axioms Parity.fractions

/-
The two moves and the four orientations; the version for the smaller groups of note E.
Lead author: Olivier CEDRATI. AI co-contributor: Claude (Anthropic).

* `rep_unique`: the matrix `rep w` depends, up to the sign, only on the integer matrix of the word `w`.
* `Linked`: two words are linked if their matrices are the two sides of a product of bricks and of pairs with a first term of
  trace `0`, `±1`, `±2`, all compatible for one `D`. Closed by reversal, exchange, and powers of `T`.
* `move1_linked`, `move2_linked`: the two moves of Lawrence and Rosenstein give linked words.
* `orientations` (Theorem 11 of note C): if a move joins two knots, then two *fixed* matrices of these knots are linked, in one
  of the two orientations, up to a power of `T`.
* `Linked.sameClass`, `Linked.sameSmall`: linked words cannot be separated, neither in `Γ_t` (note C) nor in the smaller
  groups `Γ'` of note E, for every specialisation of the variable `u`, degenerate or not.
-/
import Obstruction
import Parity

namespace Obstruction
open Matrix

/-! ## `rep` depends only on the integer matrix, up to the sign -/

def notHom : Word →* Parity.W := FreeGroup.map (fun b => !b)

theorem val_not {G : Type} [Group G] (F : Word →* G) (w : Word) :
    Parity.val (F wS) (F wT) (notHom w) = F w := by
  have : (Parity.val (F wS) (F wT)).comp notHom = F := by
    apply FreeGroup.ext_hom; intro b
    cases b <;> simp [notHom, Parity.val, wS, wT]
  exact DFunLike.congr_fun this w

/-- Two words with the same integer matrix, up to the sign, have the same value in every group with the two relations. -/
theorem pres {G : Type} [Group G] (F : Word →* G) (hs : F wS * F wS = 1)
    (hr : (F wS * F wT) * ((F wS * F wT) * (F wS * F wT)) = 1) {x y : Word} (h : Pm (m x) (m y)) : F x = F y := by
  rw [← val_not F x, ← val_not F y]
  apply Parity.depends_only_on_matrix hs hr
  have e : ∀ w, Parity.val Parity.mS Parity.mT (notHom w) = m w := by
    intro w
    have := val_not m w
    rw [m_S, m_T] at this
    exact this
  rw [e, e]; exact h

section Rep
variable {R : Type} [CommRing R] [IsDomain R] (u : Rˣ) (ev : R →+* ℤ)

abbrev SLR (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

/-- `{1, -1}`. -/
def pmOne (R : Type) [CommRing R] : Subgroup (SLR R) where
  carrier := {x | x = 1 ∨ x = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro x (rfl | rfl)
    · simp
    · right; rw [inv_eq_iff_mul_eq_one]; simp

instance (R : Type) [CommRing R] : (pmOne R).Normal where
  conj_mem := by rintro x (rfl | rfl) g <;> simp [pmOne] <;> exact Or.inl rfl

omit [IsDomain R] in
theorem rep_unique {x y : Word} (h : Pm (m x) (m y)) : PM u x y := by
  let F : Word →* (SLR R ⧸ pmOne R) := (QuotientGroup.mk' (pmOne R)).comp (rep u)
  have hF : ∀ w, F w = QuotientGroup.mk (rep u w) := fun w => rfl
  have huv := uv u
  have h1 : F wS * F wS = 1 := by
    rw [hF, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, rep_S]
    right; apply Subtype.ext; ext i j
    rw [mul_e]; change _ = -((1 : Matrix (Fin 2) (Fin 2) R) i j)
    fin_cases i <;> fin_cases j <;> simp [repS]
  have h2 : (F wS * F wT) * ((F wS * F wT) * (F wS * F wT)) = 1 := by
    rw [hF, hF, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
      rep_S, rep_T]
    right; apply Subtype.ext; ext i j
    change _ = -((1 : Matrix (Fin 2) (Fin 2) R) i j)
    simp only [mul_e]
    fin_cases i <;> fin_cases j <;> simp [repS, repT]
  have h3 := pres F h1 h2 h
  rw [hF, hF, QuotientGroup.eq] at h3
  have h4 : rep u y = rep u x * ((rep u x)⁻¹ * rep u y) := by group
  rcases h3 with h3 | h3 <;> rw [h3] at h4
  · exact ⟨1, Or.inl rfl, by rw [h4]; simp⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [h4]; ext i j; simp

/-! ## Linked words -/

/-- `x` and `y` are, up to the sign, the two sides of a simple list. -/
def Linked (x y : Word) : Prop :=
  ∃ (D : Matrix (Fin 2) (Fin 2) R) (L : List (Word × Word)), D.det ≠ 0 ∧ D * (repT u).1 = (repT u).1 * D ∧
    Simple u D L ∧ PM u x (left L) ∧ PM u y (right L)

omit [IsDomain R] in
theorem PM.symm {x y : Word} (h : PM u x y) : PM u y x := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, ?_⟩
  have h1 : (e : R) * e = 1 := by rcases he with rfl | rfl <;> simp
  rw [h, smul_smul, h1, one_smul]
omit [IsDomain R] in
theorem PM.trans {x y z : Word} (h : PM u x y) (h' : PM u y z) : PM u x z := by
  obtain ⟨e, he, h⟩ := h; obtain ⟨f, hf, h'⟩ := h'
  refine ⟨e * f, by rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp, ?_⟩
  rw [h, h', smul_smul]; push_cast; rfl

omit [IsDomain R] in
theorem Linked.pm {x y x' y' : Word} (h : Linked u x' y') (h1 : PM u x x') (h2 : PM u y y') : Linked u x y := by
  obtain ⟨D, L, a, b, c, d, e⟩ := h
  exact ⟨D, L, a, b, c, h1.trans u d, h2.trans u e⟩

omit [IsDomain R] in
theorem PM.bw (hu : ev u = 1) {x y : Word} (h : PM u x y) : PM u (bw x) (bw y) := by
  apply rep_unique
  rw [m_bw, m_bw]
  rcases h.m u ev hu with h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr (tau_neg _)

theorem small_tau {x : SLZ} (h : Small x) : Small (tau x) := by
  unfold Small at *; rwa [tau00, tau11, add_comm]

theorem small_of_trace {x y : SLZ} {e : ℤ} (he : e = 1 ∨ e = -1) (h : y.1 0 0 + y.1 1 1 = e * (x.1 0 0 + x.1 1 1))
    (hx : Small x) : Small y := by
  unfold Small at *; rw [h, abs_mul]; rcases he with rfl | rfl <;> simpa using hx

theorem tau_Tz (k : ℤ) : tau (matT ^ k) = matT ^ k := by rw [← m_Tz, ← m_bw, bw_zpow]

theorem Brick.symm {x y : SLZ} (h : Brick x y) : Brick y x := by
  obtain ⟨i, j, h | h⟩ := h
  · refine ⟨-j, -i, Or.inl ?_⟩
    rw [h, tau_mul, tau_mul, tau_tau, tau_Tz, tau_Tz]; group
  · refine ⟨-j, -i, Or.inr ?_⟩
    rw [h, tau_neg, tau_mul, tau_mul, tau_tau, tau_Tz, tau_Tz]
    simp only [mul_neg, neg_mul, neg_neg]; group

theorem Brick.tau {x y : SLZ} (h : Brick x y) : Brick (tau x) (tau y) := by
  obtain ⟨i, j, h | h⟩ := h
  · refine ⟨j, i, Or.inl ?_⟩
    rw [h, tau_mul, tau_mul, tau_Tz, tau_Tz, mul_assoc]
  · refine ⟨j, i, Or.inr ?_⟩
    rw [h, tau_neg, tau_mul, tau_mul, tau_Tz, tau_Tz, mul_assoc]

/-- Exchange of the two sides (Lemma 9 of note C). -/
theorem Linked.swap (hu : ev u = 1) {x y : Word} (h : Linked u x y) : Linked u y x := by
  obtain ⟨D, L, hD, hT, hS, h1, h2⟩ := h
  have adj2 : D.adjugate.det ≠ 0 := by
    rw [Matrix.det_adjugate]; simpa using hD
  have hc : ∀ (e : ℤ) (a b : Word), (e = 1 ∨ e = -1) → Compat u D e a b → Compat u D.adjugate e b a := by
    intro e a b he h
    unfold Compat at *
    have e1 : (e : R) * e = 1 := by rcases he with rfl | rfl <;> simp
    have k : D.det • (D.adjugate * (rep u a).1) = D.det • ((e : R) • ((rep u b).1 * D.adjugate)) := by
      have k1 : D.adjugate * (D * (rep u b).1) * D.adjugate = D.adjugate * ((e : R) • ((rep u a).1 * D)) * D.adjugate := by
        rw [h]
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_smul] at k1
      rw [smul_comm, k1, smul_smul, e1, one_smul]
    ext i j
    have := congrFun (congrFun k i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ hD this
  refine ⟨D.adjugate, L.map Prod.swap, adj2, ?_, ?_, ?_, ?_⟩
  · have := hc 1 wT wT (Or.inl rfl) (by unfold Compat; rw [rep_T]; simpa using hT)
    unfold Compat at this; rw [rep_T] at this; simpa using this
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨e, he, h⟩, hb⟩ := hS q hq
    refine ⟨⟨e, he, hc e _ _ he h⟩, ?_⟩
    rcases hb with hb | hb
    · exact Or.inl hb.symm
    · exact Or.inr (small_of_trace he (h.trace u ev hu hD) hb)
  · have : left (L.map Prod.swap) = right L := by simp [left, right, Function.comp_def]
    rwa [this]
  · have : right (L.map Prod.swap) = left L := by simp [left, right, Function.comp_def]
    rwa [this]

/-- Both words read backwards, and exchanged. -/
theorem Linked.bw (hu : ev u = 1) {x y : Word} (h : Linked u x y) : Linked u (bw y) (bw x) := by
  obtain ⟨D, L, hD, hT, hS, h1, h2⟩ := h
  refine ⟨D, (L.map fun p => (Obstruction.bw p.2, Obstruction.bw p.1)).reverse, hD, hT, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_reverse] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨e, he, h⟩, hb⟩ := hS q hq
    refine ⟨⟨e, he, h.bw u ev hu hT he⟩, ?_⟩
    simp only [m_bw]
    rcases hb with hb | hb
    · exact Or.inl hb.symm.tau
    · exact Or.inr (small_tau (small_of_trace he (h.trace u ev hu hD) hb))
  · have : ∀ L : List (Word × Word), left (L.map fun p => (Obstruction.bw p.2, Obstruction.bw p.1)).reverse =
        Obstruction.bw (right L) := by
      intro L
      induction L with
      | nil => simp [left, right, bw_one]
      | cons p L ih => simp only [List.map_cons, List.reverse_cons, left_append, ih]; simp [left, right, bw_mul]
    rw [this]; exact h2.bw u ev hu
  · have : ∀ L : List (Word × Word), right (L.map fun p => (Obstruction.bw p.2, Obstruction.bw p.1)).reverse =
        Obstruction.bw (left L) := by
      intro L
      induction L with
      | nil => simp [left, right, bw_one]
      | cons p L ih => simp only [List.map_cons, List.reverse_cons, right_append, ih]; simp [left, right, bw_mul]
    rw [this]; exact h1.bw u ev hu

theorem small_neg {x : SLZ} (h : Small x) : Small (-x) := by
  unfold Small at *; rw [neg_e, neg_e, ← neg_add, abs_neg]; exact h

/-- Powers of `T` at the ends, with opposite changes of the exponents on the second side (Lemma 10 of note C). -/
theorem Linked.pow {x y : Word} (h : Linked u x y) (i j s : ℤ) :
    Linked u (wT ^ i * x * wT ^ j) (wT ^ (i + s) * y * wT ^ (j - s)) := by
  obtain ⟨D, L, hD, hT, hS, h1, h2⟩ := h
  have c1 : ∀ a b : ℤ, (rep u (wT ^ a)).1 * (rep u (wT ^ b)).1 = (rep u (wT ^ (a + b))).1 := by
    intro a b; rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, ← zpow_add]
  have hDT : ∀ a : ℤ, D * (rep u (wT ^ a)).1 = (rep u (wT ^ a)).1 * D := by
    intro a
    have hh : Commute D (repT u).1 := hT
    have h1 : (repT u).1 * ((repT u)⁻¹).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    have h2 : ((repT u)⁻¹).1 * (repT u).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
    have hinv : Commute D ((repT u)⁻¹).1 := by
      calc D * ((repT u)⁻¹).1 = ((repT u)⁻¹).1 * (repT u).1 * D * ((repT u)⁻¹).1 := by rw [h2, Matrix.one_mul]
        _ = ((repT u)⁻¹).1 * (D * (repT u).1) * ((repT u)⁻¹).1 := by rw [hT, Matrix.mul_assoc ((repT u)⁻¹).1]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [map_zpow, rep_T]
    cases a with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Matrix.SpecialLinearGroup.coe_pow]; exact hh.pow_right n
    | negSucc n => rw [zpow_negSucc, ← inv_pow, Matrix.SpecialLinearGroup.coe_pow]; exact hinv.pow_right (n + 1)
  let D' := D * (rep u (wT ^ (-s))).1
  let f : Word × Word → Word × Word := fun p => (p.1, wT ^ s * p.2 * wT ^ (-s))
  have hD' : D'.det ≠ 0 := by
    change (D * (rep u (wT ^ (-s))).1).det ≠ 0
    rw [Matrix.det_mul, (rep u (wT ^ (-s))).2, mul_one]; exact hD
  have hT' : ∀ a : ℤ, D' * (rep u (wT ^ a)).1 = (rep u (wT ^ a)).1 * D' := by
    intro a; change D * _ * _ = _ * (D * _)
    rw [Matrix.mul_assoc, c1, hDT (-s + a), hDT (-s), ← Matrix.mul_assoc, c1, add_comm]
  have cT : ∀ a : ℤ, Compat u D' 1 (wT ^ a) (wT ^ a) := by
    intro a; unfold Compat; rw [hT', Int.cast_one, one_smul]
  have cf : ∀ (e : ℤ) (a b : Word), Compat u D e a b → Compat u D' e a (wT ^ s * b * wT ^ (-s)) := by
    intro e a b h
    unfold Compat at *
    change D * _ * _ = _ • (_ * (D * _))
    rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (rep u (wT ^ (-s))).1, ← Matrix.mul_assoc (rep u (wT ^ (-s))).1, c1, neg_add_cancel, zpow_zero,
      map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_assoc]
  have lf : ∀ L : List (Word × Word), left (L.map f) = left L ∧ right (L.map f) = wT ^ s * right L * wT ^ (-s) := by
    intro L
    induction L with
    | nil => simp [left, right]
    | cons p L ih =>
      obtain ⟨i1, i2⟩ := ih
      constructor
      · have : left (List.map f (p :: L)) = p.1 * left (L.map f) := by simp [left, f]
        rw [this, i1]; simp [left]
      · have : right (List.map f (p :: L)) = wT ^ s * p.2 * wT ^ (-s) * right (L.map f) := by simp [right, f]
        rw [this, i2]
        have : right (p :: L) = p.2 * right L := by simp [right]
        rw [this]; group
  refine ⟨D', (wT ^ i, wT ^ i) :: (L.map f ++ [(wT ^ j, wT ^ j)]), hD', ?_, ?_, ?_, ?_⟩
  · have := hT' 1; rwa [zpow_one, rep_T] at this
  · intro p hp
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    have sT : ∀ a : ℤ, Small (m (wT ^ a)) := fun a => by rw [m_Tz]; exact small_T a
    rcases hp with rfl | hp | rfl
    · exact ⟨⟨1, Or.inl rfl, cT i⟩, Or.inr (sT i)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨e, he, h⟩, hb⟩ := hS q hq
      refine ⟨⟨e, he, cf e _ _ h⟩, ?_⟩
      rcases hb with ⟨a, b, hb⟩ | hb
      · left; refine ⟨s + a, b - s, ?_⟩
        change m (wT ^ s * q.2 * wT ^ (-s)) = matT ^ (s + a) * tau (m q.1) * matT ^ (b - s) ∨
          m (wT ^ s * q.2 * wT ^ (-s)) = -(matT ^ (s + a) * tau (m q.1) * matT ^ (b - s))
        have hs : matT ^ (b - s) = matT ^ b * matT ^ (-s) := by rw [← zpow_add, sub_eq_add_neg]
        rw [map_mul, map_mul, m_Tz, m_Tz]
        rcases hb with hb | hb <;> rw [hb]
        · left; rw [hs, zpow_add]; simp only [mul_assoc]
        · right; rw [hs, zpow_add]; simp only [mul_neg, neg_mul, mul_assoc]
      · exact Or.inr hb
    · exact ⟨⟨1, Or.inl rfl, cT j⟩, Or.inr (sT j)⟩
  · have : left ((wT ^ i, wT ^ i) :: (L.map f ++ [(wT ^ j, wT ^ j)])) = wT ^ i * left L * wT ^ j := by
      rw [← (lf L).1]; simp [left, mul_assoc]
    rw [this]; exact PM.mul u (PM.mul u (PM.refl u _) h1) (PM.refl u _)
  · have : right ((wT ^ i, wT ^ i) :: (L.map f ++ [(wT ^ j, wT ^ j)])) = wT ^ (i + s) * right L * wT ^ (j - s) := by
      have h0 : right ((wT ^ i, wT ^ i) :: (L.map f ++ [(wT ^ j, wT ^ j)])) = wT ^ i * right (L.map f) * wT ^ j := by
        simp [right, mul_assoc]
      rw [h0, (lf L).2]; group
    rw [this]; exact PM.mul u (PM.mul u (PM.refl u _) h2) (PM.refl u _)

/-! ## The two moves give linked words -/

theorem move2_linked (hu : ev u = 1) (n : List ℤ) (B : Bool × Bool × ℤ) (L : List (ℤ × (Bool × Bool × ℤ)))
    (hq : (m (W n)).1 1 0 ≠ 0) : Linked u (W (join (block n) B L)) (W (join (block (star n)) B L)) := by
  have p1 := join_PM u (block_PM u n) B L
  have p2 := join_PM u (block_star_PM u n) B L
  rw [← left_blk] at p1
  rw [← right_blk] at p2
  refine ⟨D2 u (W n), _, D2_det u ev hu _ hq, ?_, blk_simple u ev hu (W n) (toBlk B L), p1, p2⟩
  have := comm_T u (rep u (W n)).1.trace (rep u (W n * wT⁻¹)).1.trace 1
  rwa [zpow_one, rep_T] at this

theorem commute_zpow {D : Matrix (Fin 2) (Fin 2) R} (hT : D * (repT u).1 = (repT u).1 * D) (a : ℤ) :
    D * (rep u (wT ^ a)).1 = (rep u (wT ^ a)).1 * D := by
  have hh : Commute D (repT u).1 := hT
  have h1 : (repT u).1 * ((repT u)⁻¹).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  have h2 : ((repT u)⁻¹).1 * (repT u).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have hinv : Commute D ((repT u)⁻¹).1 := by
    calc D * ((repT u)⁻¹).1 = ((repT u)⁻¹).1 * (repT u).1 * D * ((repT u)⁻¹).1 := by rw [h2, Matrix.one_mul]
      _ = ((repT u)⁻¹).1 * (D * (repT u).1) * ((repT u)⁻¹).1 := by rw [hT, Matrix.mul_assoc ((repT u)⁻¹).1]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [map_zpow, rep_T]
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Matrix.SpecialLinearGroup.coe_pow]; exact hh.pow_right n
  | negSucc n => rw [zpow_negSucc, ← inv_pow, Matrix.SpecialLinearGroup.coe_pow]; exact hinv.pow_right (n + 1)

theorem move1_linked (hu : ev u = 1) (hδ : (u : R) - ((u⁻¹ : Rˣ) : R) ≠ 0) (x : List ℤ) (L : List (ℤ × List ℤ))
    (hp : ∀ y ∈ x :: L.map Prod.snd, ∀ z ∈ x :: L.map Prod.snd, Pivot u (W y) (W z))
    (hc : (m (W (join id x L))).1 1 0 ≠ 0) :
    Linked u (W (join id x L)) (bw (W (rjoin x L))) := by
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
  refine ⟨D1 u (W y), pcs x L, D1_det u ev hu hδ _ hcy, D1_T u _, ?_, ?_, ?_⟩
  · refine pcs_simple u (fun d => ?_) x L (fun z hz => piece_compat u ev hu _ _ (hp y hy z hz))
    unfold Compat; rw [commute_zpow u (D1_T u _), Int.cast_one, one_smul]
  · rw [left_pcs, ← W_join]; exact PM.refl u _
  · rw [right_pcs, ← bw_rjoin]; exact PM.refl u _

/-! ## The four orientations (Theorem 11 of note C) -/

/-- `g` presents the same knot as `w`: the matrices are equal up to the sign, to powers of `T` on both sides, and to a
reversal. (For the fractions: `q' ≡ q` or `q q' ≡ 1` modulo `p`.) -/
def Pres (g w : Word) : Prop :=
  ∃ i j : ℤ, Pm (m w) (m (wT ^ i * g * wT ^ j)) ∨ Pm (m w) (m (wT ^ i * bw g * wT ^ j))

/-- **Theorem 11.** `g`, `h` are fixed words, `w`, `w'` any words for the same two knots. If `w` and `w'` are linked, then `g` is
linked with `h` or with `h` read backwards, up to a power of `T` on the right. -/
theorem orientations (hu : ev u = 1) {g h w w' : Word} (hg : Pres g w) (hh : Pres h w') (H : Linked u w w') :
    ∃ n : ℤ, Linked u g (h * wT ^ n) ∨ Linked u g (bw h * wT ^ n) := by
  -- first with `g` in one of the two directions
  have step : ∀ a b : Word, ∀ i j k l : ℤ, Pm (m w) (m (wT ^ i * a * wT ^ j)) → Pm (m w') (m (wT ^ k * b * wT ^ l)) →
      ∃ n : ℤ, Linked u a (b * wT ^ n) := by
    intro a b i j k l h1 h2
    have H1 := (H.pm u (rep_unique u h1).symm (rep_unique u h2).symm).pow u (-i) (-j) (i - k)
    refine ⟨l - j - i + k, ?_⟩
    convert H1 using 1 <;> group
  have turn : ∀ b : Word, ∀ n : ℤ, Linked u (bw g) (b * wT ^ n) → ∃ n' : ℤ, Linked u g (bw b * wT ^ n') := by
    intro b n h1
    have h2 := ((h1.bw u ev hu).swap u ev hu).pow u 0 0 (-n)
    rw [bw_bw, bw_mul, bw_zpow] at h2
    refine ⟨n, ?_⟩
    convert h2 using 1 <;> group
  obtain ⟨i, j, h1⟩ := hg
  obtain ⟨k, l, h2⟩ := hh
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨n, hn⟩ := step _ _ _ _ _ _ h1 h2; exact ⟨n, Or.inl hn⟩
  · obtain ⟨n, hn⟩ := step _ _ _ _ _ _ h1 h2; exact ⟨n, Or.inr hn⟩
  · obtain ⟨n, hn⟩ := step _ _ _ _ _ _ h1 h2
    obtain ⟨n', hn'⟩ := turn _ _ hn; exact ⟨n', Or.inr hn'⟩
  · obtain ⟨n, hn⟩ := step _ _ _ _ _ _ h1 h2
    obtain ⟨n', hn'⟩ := turn _ _ hn; rw [bw_bw] at hn'; exact ⟨n', Or.inl hn'⟩

/-! ## What linked words have in common -/

/-- Linked words satisfy the conclusion of the test of note C. -/
theorem Linked.sameClass (hu : ev u = 1) {x y : Word} (h : Linked u x y) (hc : (m x).1 1 0 ≠ 0) :
    SameClass (m x) (m y) := by
  obtain ⟨D, L, hD, hT, hS, h1, h2⟩ := h
  have p1 := h1.m u ev hu
  refine SameClass.of_pm (same_class u ev hu hD hT L hS ?_) p1 (h2.m u ev hu)
  intro h0; apply hc
  rcases p1 with h | h <;> rw [h]
  · exact h0
  · rw [neg_e, h0, neg_zero]

/-- A matrix that commutes with `rep T`, given by its two "diagonal" coefficients `p`, `q`. -/
def DD (p q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![((u : R) - ((u⁻¹ : Rˣ) : R)) * p, p - q; 0, ((u : R) - ((u⁻¹ : Rˣ) : R)) * q]

section Small
variable {F : Type} [CommRing F] (sp : R →+* F)

/-- The group `Γ'` of note E, for the specialisation `sp` and a matrix `M`: the matrices `x` of `Γ_t` such that, if
`z = ± T^t x T^(-t)`, then `M · sp (rep z) = ± sp (rep x) · M`. (By `rep_unique`, `rep x` and `rep z` depend, up to the sign,
only on the integer matrices, so the choice of the words does not matter.) -/
def GamS (t : ℚ) (M : Matrix (Fin 2) (Fin 2) F) : Subgroup SLZ where
  carrier := {x | ∃ w z : Word, m w = x ∧ (∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Rel t e (m w) (m z)) ∧
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ M * (rep u z).1.map sp = (e : F) • ((rep u w).1.map sp * M)}
  one_mem' := ⟨1, 1, map_one m, ⟨1, Or.inl rfl, by
    constructor <;> simp only [map_one, one00, one01, one10, one11] <;> push_cast <;> ring⟩, 1, Or.inl rfl, by simp⟩
  mul_mem' := by
    rintro x y ⟨w, z, rfl, ⟨e, he, h1⟩, f, hf, h2⟩ ⟨w', z', rfl, ⟨e', he', h1'⟩, f', hf', h2'⟩
    refine ⟨w * w', z * z', map_mul m _ _, ⟨e * e', ?_, ?_⟩, f * f', ?_, ?_⟩
    · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp
    · constructor <;> simp only [map_mul, mul_e] <;> push_cast <;>
        simp only [h1.a, h1.b, h1.c, h1.d, h1'.a, h1'.b, h1'.c, h1'.d] <;> ring
    · rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl <;> simp
    · rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul,
        Matrix.map_mul, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_assoc, h2', Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
      push_cast; rfl
  inv_mem' := by
    rintro x ⟨w, z, rfl, ⟨e, he, h1⟩, f, hf, h2⟩
    have hff : (f : F) * f = 1 := by rcases hf with rfl | rfl <;> simp
    refine ⟨w⁻¹, z⁻¹, map_inv m _, ⟨e, he, ?_⟩, f, hf, ?_⟩
    · constructor <;> simp only [map_inv, inv00, inv01, inv10, inv11] <;> push_cast <;>
        simp only [h1.a, h1.b, h1.c, h1.d] <;> ring
    · have k1 : ∀ v : Word, (rep u v).1.map sp * (rep u v⁻¹).1.map sp = 1 := by
        intro v
        rw [← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]
        simp
      have k2 : ∀ v : Word, (rep u v⁻¹).1.map sp * (rep u v).1.map sp = 1 := by
        intro v
        rw [← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one]
        simp
      calc M * (rep u z⁻¹).1.map sp = (rep u w⁻¹).1.map sp * ((rep u w).1.map sp * M) * (rep u z⁻¹).1.map sp := by
            rw [← Matrix.mul_assoc, k2, Matrix.one_mul]
        _ = (rep u w⁻¹).1.map sp * ((f : F) • (M * (rep u z).1.map sp)) * (rep u z⁻¹).1.map sp := by
            rw [h2, smul_smul, hff, one_smul]
        _ = _ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, k1, Matrix.mul_one]
end Small

omit [IsDomain R] in
theorem DD_T (p q : R) : DD u p q * (repT u).1 = (repT u).1 * DD u p q := by
  have huv := uv u
  unfold DD repT
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The matrix `D` is known, up to a factor, from any compatible pair `(x, y)`: it is `DD (al x) (± al y)`. -/
theorem compat_DD (hu : ev u = 1) (hδ : (u : R) - ((u⁻¹ : Rˣ) : R) ≠ 0) {D : Matrix (Fin 2) (Fin 2) R} (hD : D.det ≠ 0)
    (hT : D * (repT u).1 = (repT u).1 * D) {e : ℤ} (he' : e = 1 ∨ e = -1) {x y : Word}
    (h : Compat u D e x y) {f : ℤ} {a b : Word} (h' : Compat u D f a b) : Compat u (DD u (al u x) (e * al u y)) f a b := by
  have he : (e : R) * e = 1 := by rcases he' with rfl | rfl <;> simp
  have huv := uv u
  have h00 := congrFun (congrFun hT 0) 0
  have h01 := congrFun (congrFun hT 0) 1
  simp [repT, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have hr : D 1 0 = 0 := by linear_combination -h00
  have hs : D 0 0 - D 1 1 = ((u : R) - ((u⁻¹ : Rˣ) : R)) * D 0 1 := by linear_combination h01
  have hp : D 0 0 ≠ 0 := by intro h0; apply hD; rw [Matrix.det_fin_two, h0, hr]; ring
  -- the relation between the coefficients of `x` and `y`
  have hk : al u y * D 0 0 = e * (al u x * D 1 1) := by
    unfold Compat at h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, hr] at e00 e01 e10 e11
    unfold al
    generalize (rep u x).1 = X at *
    generalize (rep u y).1 = Y at *
    generalize (u : R) - ((u⁻¹ : Rˣ) : R) = δ at *
    linear_combination δ ^ 2 * e01 - δ * e00 + δ * e11 - e10 + (δ * Y 1 1 - Y 1 0 - e * (δ * X 0 0 + X 1 0)) * hs
  have key : (((u : R) - ((u⁻¹ : Rˣ) : R)) * al u x) • D = D 0 0 • DD u (al u x) (e * al u y) := by
    unfold DD
    ext i j; fin_cases i <;> fin_cases j <;> simp [hr]
    · ring
    · linear_combination (-(al u x)) * hs + (e : R) * hk + al u x * D 1 1 * he
    · linear_combination (-(((u : R) - ((u⁻¹ : Rˣ) : R)) * e)) * hk - (((u : R) - ((u⁻¹ : Rˣ) : R)) * al u x * D 1 1) * he
  unfold Compat at *
  have k2 : D 0 0 • (DD u (al u x) (e * al u y) * (rep u b).1) =
      D 0 0 • ((f : R) • ((rep u a).1 * DD u (al u x) (e * al u y))) := by
    have a1 : D 0 0 • (DD u (al u x) (e * al u y) * (rep u b).1) = (D 0 0 • DD u (al u x) (e * al u y)) * (rep u b).1 :=
      (Matrix.smul_mul _ _ _).symm
    have a2 : (rep u a).1 * (D 0 0 • DD u (al u x) (e * al u y)) = D 0 0 • ((rep u a).1 * DD u (al u x) (e * al u y)) :=
      Matrix.mul_smul _ _ _
    rw [a1, smul_comm (D 0 0), ← a2, ← key, Matrix.smul_mul, h', Matrix.mul_smul, smul_comm]
  ext i j
  have := congrFun (congrFun k2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
  exact mul_left_cancel₀ hp this

/-- **Linked words cannot be separated in the smaller groups of note E.** `sp` is any specialisation (a ring homomorphism from the
Laurent polynomials to `F`); nothing is asked on the point: it can be degenerate. -/
theorem Linked.sameSmall (hu : ev u = 1) (hδ : (u : R) - ((u⁻¹ : Rˣ) : R) ≠ 0) {x y : Word} (h : Linked u x y)
    (hc : (m x).1 1 0 ≠ 0) :
    ∃ (t : ℚ) (e : ℤ), (e = 1 ∨ e = -1) ∧ Rel t e (m x) (m y) ∧
      ∀ (F : Type) [CommRing F] (sp : R →+* F),
        ∃ (hx : m x ∈ GamS u sp t ((DD u (al u x) (e * al u y)).map sp))
          (hy : tau (m y) ∈ GamS u sp t ((DD u (al u x) (e * al u y)).map sp)),
          ∀ (A : Type) [CommGroup A] (χ : GamS u sp t ((DD u (al u x) (e * al u y)).map sp) →* A),
            (∀ z : GamS u sp t ((DD u (al u x) (e * al u y)).map sp), Small z.1 → χ z = 1) →
              χ ⟨m x, hx⟩ = χ ⟨tau (m y), hy⟩ := by
  obtain ⟨D, L, hD, hT, hS, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := h
  obtain ⟨c, hc', hg⟩ := hS.compat u
  -- `x` and `y` are themselves compatible for `D`
  have hxy : Compat u D (a * b * c) x y := by
    have haa : (a : R) * a = 1 := by rcases ha with rfl | rfl <;> simp
    unfold Compat at *
    rw [h2, h1, Matrix.mul_smul, hg, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1; push_cast; linear_combination (-(b : R) * c) * haa
  have hne : a * b * c = 1 ∨ a * b * c = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc' with rfl | rfl <;> simp
  obtain ⟨t, ht⟩ := common_shear u ev hu hD hT hne hxy hc
  refine ⟨t, a * b * c, hne, ht _ _ _ hne hxy, ?_⟩
  intro F _ sp
  set M := (DD u (al u x) (((a * b * c : ℤ) : R) * al u y)).map sp with hM
  have hTM : M * (repT u).1.map sp = (repT u).1.map sp * M := by
    rw [hM, ← Matrix.map_mul, ← Matrix.map_mul, DD_T]
  have hG : ∀ (e : ℤ) (v w : Word), (e = 1 ∨ e = -1) → Compat u D e v w → m v ∈ GamS u sp t M := by
    intro e v w he hvw
    refine ⟨v, w, rfl, ⟨e, he, ht e v w he hvw⟩, e, he, ?_⟩
    have := compat_DD u ev hu hδ hD hT hne hxy hvw
    unfold Compat at this
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N.map sp) this
    simp only [Matrix.map_mul] at this
    rw [hM, this]
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hTm : matT ∈ GamS u sp t M := by
    have := hG 1 wT wT (Or.inl rfl) (by unfold Compat; rw [rep_T, hT, Int.cast_one, one_smul])
    rwa [m_T] at this
  have hn : (-1 : SLZ) ∈ GamS u sp t M := by
    have hSS : m (wS * wS) = -1 := by
      rw [map_mul, m_S]; apply Subtype.ext; ext i j
      rw [mul_e]; fin_cases i <;> fin_cases j <;> simp [matS, neg_e, one00, one01, one10, one11]
    have hrr : (rep u (wS * wS)).1 = -1 := by
      rw [map_mul, rep_S]; ext i j
      rw [mul_e]; fin_cases i <;> fin_cases j <;> simp [repS]
    have := hG 1 (wS * wS) (wS * wS) (Or.inl rfl) (by unfold Compat; rw [hrr]; simp)
    rwa [hSS] at this
  have hxG := hG _ _ _ hne hxy
  have hyG : tau (m y) ∈ GamS u sp t M := by
    rw [← m_bw]; exact hG _ _ _ hne (hxy.bw u ev hu hT hne)
  refine ⟨hxG, hyG, ?_⟩
  intro A _ χ hχ
  have p1 := PM.m u ev hu (⟨a, ha, h1⟩ : PM u x (left L))
  have p2 := PM.m u ev hu (⟨b, hb, h2⟩ : PM u y (right L))
  have hcl : (m (left L)).1 1 0 ≠ 0 := by
    intro h0; apply hc
    rcases p1 with h | h <;> rw [h]
    · exact h0
    · rw [neg_e, h0, neg_zero]
  obtain ⟨hx', hy', hfin⟩ := same_class_small u ev hu hD hT χ hTm hn hG hχ L hS hcl
  have hneg1 : χ ⟨-1, hn⟩ = 1 := hχ _ (by unfold Small; simp only [neg_e, one00, one11]; norm_num)
  have key : ∀ (v w : SLZ) (hv : v ∈ GamS u sp t M) (hw : w ∈ GamS u sp t M), (v = w ∨ v = -w) →
      χ ⟨v, hv⟩ = χ ⟨w, hw⟩ := by
    rintro v w hv hw (rfl | rfl)
    · rfl
    · have : (⟨-w, hv⟩ : GamS u sp t M) = ⟨-1, hn⟩ * ⟨w, hw⟩ := by
        apply Subtype.ext; change -w = -1 * w; rw [neg_one_mul]
      rw [this, map_mul, hneg1, one_mul]
  rw [key _ _ hxG hx' p1, key _ _ hyG hy' (by rcases p2 with h | h <;> rw [h]; exacts [Or.inl rfl, Or.inr (tau_neg _)])]
  exact hfin
end Rep
end Obstruction

#print axioms Obstruction.rep_unique
#print axioms Obstruction.move1_linked
#print axioms Obstruction.move2_linked
#print axioms Obstruction.orientations
#print axioms Obstruction.Linked.sameClass
#print axioms Obstruction.Linked.sameSmall

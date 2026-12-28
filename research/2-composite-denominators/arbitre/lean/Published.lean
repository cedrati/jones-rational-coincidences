import Arithmetic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
/-! The bridge between `Arithmetic.lean` and the definition printed in arXiv:2403.08446, Section 2.
* `x > 1` has an expansion `c₁ - 1/(c₂ - 1/(... - 1/c_l))` with all `c_i ≥ 2`  (`hj`);
* `(R, S)ᵗ = M⁻(c₁) ... M⁻(c_l) (1,0)ᵗ`, `M⁻(c) = ([c]_q, -q^(c-1); 1, 0)`  (Proposition 2.2);
* `S_{x+n} = S_x` for `n ∈ ℤ` defines `S_x` for the other rationals  ((2.7), (2.8), Lemma 2.4). -/
open Polynomial Matrix
namespace QRat

/-- Hirzebruch-Jung continued fraction (`1/0 = 0` in Lean, so `hj [c] = c`). -/
def hj : List ℕ → ℚ
  | [] => 0
  | c :: L => c - 1 / hj L

/-- the matrix `M⁻_q(c)` of (2.4) -/
noncomputable def Mneg (c : ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] := !![qint c, -X ^ (c-1); 1, 0]

/-- the column `(R, S)` of Proposition 2.2 -/
noncomputable def col (c : List ℕ) : Fin 2 → ℤ[X] := (c.map Mneg).prod *ᵥ ![1, 0]

/-- `f` is the denominator of the q-rational `[x]_q`, as defined in the paper. -/
def IsDen (x : ℚ) (f : ℤ[X]) : Prop :=
  ∃ (n : ℤ) (c : List ℕ), c ≠ [] ∧ (∀ i ∈ c, 2 ≤ i) ∧ hj c = x + n ∧ f = col c 1

/-! ### Values at q = 1 -/
lemma step (k : ℕ) (L : List ℕ) : ev (R (k :: L)) = (k+1) * ev (R L) - ev (S L) ∧
    ev (S (k :: L)) = ev (R L) := by
  have h := ev_qint (k+1)
  simp only [ev] at h
  constructor
  · simp [R, S, M, B, ev, Matrix.mul_apply, Fin.sum_univ_two, h]; ring
  · simp [R, S, M, B, ev, Matrix.mul_apply, Fin.sum_univ_two]

lemma S_cons (k : ℕ) (L : List ℕ) : S (k :: L) = R L := by
  simp [R, S, M, B, Matrix.mul_apply, Fin.sum_univ_two]

lemma col_eq (c : List ℕ) (h : ∀ i ∈ c, 2 ≤ i) : col c 1 = S (c.map (· - 1)) := by
  have : c.map Mneg = (c.map (· - 1)).map B := by
    rw [List.map_map]; apply List.map_congr_left
    intro i hi; have := h i hi
    simp only [Function.comp, Mneg, B]; rw [Nat.sub_add_cancel (by omega)]
  simp [col, S, M, this, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma bounds (c : List ℕ) (h : ∀ i ∈ c, 2 ≤ i) :
    0 ≤ ev (S (c.map (· - 1))) ∧ ev (S (c.map (· - 1))) < ev (R (c.map (· - 1))) ∧
    (c ≠ [] → 0 < ev (S (c.map (· - 1)))) ∧
    hj c * ev (S (c.map (· - 1))) = (if c = [] then 0 else (ev (R (c.map (· - 1))) : ℚ)) := by
  induction c with
  | nil => simp [S, R, M, ev, hj]
  | cons i L ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hi := h i (List.mem_cons_self ..)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    simp only [List.map_cons]
    obtain ⟨e1, e2⟩ := step (k + 2 - 1) (L.map (· - 1))
    rw [e1, e2]
    set r := ev (R (L.map (· - 1)))
    set s := ev (S (L.map (· - 1)))
    have hk : ((k + 2 - 1 : ℕ) : ℤ) = k + 1 := by push_cast [show k + 2 - 1 = k + 1 by omega]; ring
    have hr : 0 < r := lt_of_le_of_lt h0 h1
    refine ⟨hr.le, ?_, fun _ => hr, ?_⟩
    · rw [hk]; nlinarith [mul_nonneg (Int.natCast_nonneg k) hr.le]
    · rw [ite_eq_right (by simp), hk]
      simp only [hj]
      by_cases hL : L = []
      · subst hL
        have hs : s = 0 := by simp [s, S, M, ev]
        rw [hs]; simp [hj]; left; ring
      · rw [ite_eq_right hL] at h3
        have hs : (0 : ℚ) < s := by exact_mod_cast h2 hL
        have hr' : (0 : ℚ) < r := by exact_mod_cast hr
        have hv : hj L = r / s := by rw [eq_div_iff hs.ne']; exact h3
        rw [hv]; push_cast; field_simp; ring

lemma coprime_RS (L : List ℕ) : IsCoprime (ev (R L)) (ev (S L)) := by
  obtain ⟨l, -, -, -, -, h⟩ := good_M L
  exact ⟨ev (M L 1 1), -ev (M L 0 1), by simp only [R, S]; linear_combination h⟩

/-- If `hj c = a/s + n` in lowest terms, the values at `q = 1` are `a + n s` and `s`. -/
lemma values (c : List ℕ) (hc : c ≠ []) (h : ∀ i ∈ c, 2 ≤ i) (a n : ℤ) (s : ℕ) (hs : 0 < s)
    (ha : IsCoprime a (s : ℤ)) (hv : hj c = (a : ℚ) / s + n) :
    ev (R (c.map (· - 1))) = a + n * s ∧ ev (S (c.map (· - 1))) = s := by
  obtain ⟨-, -, h2, h3⟩ := bounds c h
  have hp := h2 hc
  rw [ite_eq_right hc, hv] at h3
  have co := coprime_RS (c.map (· - 1))
  set r := ev (R (c.map (· - 1)))
  set t := ev (S (c.map (· - 1)))
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : (a + n * s) * t = r * s := by
    have : ((a : ℚ) + n * s) * t = r * s := by rw [← h3]; field_simp
    exact_mod_cast this
  have co2 : IsCoprime (a + n * s) (s : ℤ) := by
    obtain ⟨x, y, hxy⟩ := ha
    exact ⟨x, y - x * n, by linear_combination hxy⟩
  have d1 : (s : ℤ) ∣ t := co2.symm.dvd_of_dvd_mul_left ⟨r, by linear_combination e⟩
  have d2 : t ∣ (s : ℤ) := co.symm.dvd_of_dvd_mul_left ⟨a + n * s, by linear_combination -e⟩
  have hts : t = s := Int.dvd_antisymm hp.le (by positivity) d2 d1
  refine ⟨?_, hts⟩
  rw [hts] at e
  have hs2 : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  exact (mul_right_cancel₀ hs2 e).symm

/-! ### `S_x` exists and is unique -/
lemma digits_unique : ∀ (c d : List ℕ), (∀ i ∈ c, 2 ≤ i) → (∀ i ∈ d, 2 ≤ i) →
    ev (R (c.map (· - 1))) = ev (R (d.map (· - 1))) →
    ev (S (c.map (· - 1))) = ev (S (d.map (· - 1))) → c = d := by
  intro c
  induction c with
  | nil =>
    intro d _ hd _ h2
    by_contra hne
    have := (bounds d hd).2.2.1 (fun h => hne h.symm)
    rw [← h2] at this; simp [S, M, ev] at this
  | cons i L ih =>
    intro d hc hd h1 h2
    cases d with
    | nil =>
      have := (bounds _ hc).2.2.1 (by simp)
      rw [h2] at this; simp [S, M, ev] at this
    | cons j K =>
      have hL : ∀ x ∈ L, 2 ≤ x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have hK : ∀ x ∈ K, 2 ≤ x := fun x hx => hd x (List.mem_cons_of_mem _ hx)
      have hi := hc i (List.mem_cons_self ..)
      have hj' := hd j (List.mem_cons_self ..)
      simp only [List.map_cons] at h1 h2
      rw [(step _ _).2, (step _ _).2] at h2
      rw [(step _ _).1, (step _ _).1, h2] at h1
      obtain ⟨a0, a1, -, -⟩ := bounds L hL
      obtain ⟨b0, b1, -, -⟩ := bounds K hK
      rw [h2] at a1
      set r := ev (R (K.map (· - 1)))
      have key : ((i - 1 : ℕ) : ℤ) = ((j - 1 : ℕ) : ℤ) := by
        rcases lt_trichotomy ((i - 1 : ℕ) : ℤ) ((j - 1 : ℕ) : ℤ) with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      have hij : i = j := by omega
      rw [key] at h1
      have hS : ev (S (L.map (· - 1))) = ev (S (K.map (· - 1))) := by linarith
      rw [hij, ih K hL hK h2 hS]

lemma exists_admissible (p : ℕ) : ∀ a : ℕ, 0 < p → p < a → Nat.Coprime a p →
    ∃ c : List ℕ, c ≠ [] ∧ (∀ i ∈ c, 2 ≤ i) ∧
      ev (R (c.map (· - 1))) = a ∧ ev (S (c.map (· - 1))) = p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro a hp ha hc
    rcases Nat.lt_or_ge 1 p with h1 | h1
    · have hr0 : a % p ≠ 0 := by
        intro h0
        have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl p)
        rw [hc] at this
        have := Nat.le_of_dvd one_pos this
        omega
      have hm := Nat.mod_lt a hp
      have hdm := Nat.div_add_mod a p
      have hq : 1 ≤ a / p := (Nat.one_le_div_iff hp).mpr ha.le
      have hcop : Nat.Coprime p (p - a % p) := by
        have h2 : Nat.Coprime p (a % p) := by
          have : Nat.gcd p a = 1 := by rw [Nat.gcd_comm]; exact hc
          unfold Nat.Coprime
          rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact this
        exact (Nat.coprime_self_sub_right hm.le).mpr h2
      obtain ⟨L, -, h5, h3, h4⟩ := ih (p - a % p) (by omega) p (by omega) (by omega) hcop
      refine ⟨(a / p + 1) :: L, by simp, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact h5 i hi
      · simp only [List.map_cons, Nat.add_sub_cancel]
        rw [(step _ _).1, h3, h4, Nat.cast_sub hm.le]
        have h5 : (a : ℤ) = p * (a / p : ℕ) + (a % p : ℕ) := by exact_mod_cast hdm.symm
        linear_combination -h5
      · simp only [List.map_cons, Nat.add_sub_cancel]
        rw [(step _ _).2, h3]
    · have : p = 1 := by omega
      subst this
      refine ⟨[a], by simp, by intro i hi; rw [List.mem_singleton.mp hi]; exact ha, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil]
        rw [(step _ _).1]; simp [R, S, M, ev, Nat.cast_sub ha.le]
      · simp only [List.map_cons, List.map_nil]
        rw [(step _ _).2]; simp [R, M, ev]

lemma cop (x : ℚ) : IsCoprime x.num (x.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]; exact x.reduced

/-- The published definition gives exactly one polynomial for each rational number. -/
theorem existsUnique_den (x : ℚ) : ∃! f, IsDen x f := by
  have hd : 0 < x.den := x.den_pos
  have hx : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- shift by n = |num| + 2 to be larger than 1
    set n : ℤ := |x.num| + 2
    have hpos : (x.den : ℤ) < x.num + n * x.den := by
      have h1 : (1 : ℤ) ≤ x.den := by exact_mod_cast hd
      have h2 := neg_abs_le x.num
      have h3 := abs_nonneg x.num
      simp only [n]; nlinarith
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x.num + n * x.den)
    have hc : Nat.Coprime a x.den := by
      rw [← Nat.isCoprime_iff_coprime, ← ha]
      obtain ⟨u, v, huv⟩ := cop x
      exact ⟨u, v - u * n, by linear_combination huv⟩
    obtain ⟨c, c0, c2, c3, c4⟩ := exists_admissible x.den a hd (by omega) hc
    refine ⟨col c 1, n, c, c0, c2, ?_, rfl⟩
    have h := (bounds c c2).2.2.2
    rw [ite_eq_right c0, c3, c4] at h
    have hd' : (x.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have ha' : (x.num : ℚ) + n * x.den = a := by exact_mod_cast ha
    apply mul_right_cancel₀ hd'
    have h' : hj c * (x.den : ℚ) = a := by exact_mod_cast h
    rw [h', ← ha', add_mul]
    congr 1
    exact (Rat.mul_den_eq_num x).symm
  · rintro f g ⟨n, c, c0, c2, c3, rfl⟩ ⟨m, d, d0, d2, d3, rfl⟩
    rw [hx] at c3 d3
    obtain ⟨u1, u2⟩ := values c c0 c2 _ n _ hd (cop x) c3
    obtain ⟨v1, v2⟩ := values d d0 d2 _ m _ hd (cop x) d3
    rw [col_eq c c2, col_eq d d2]
    cases c with
    | nil => exact absurd rfl c0
    | cons i L =>
    cases d with
    | nil => exact absurd rfl d0
    | cons j K =>
      have hL : ∀ x ∈ L, 2 ≤ x := fun x hx => c2 x (List.mem_cons_of_mem _ hx)
      have hK : ∀ x ∈ K, 2 ≤ x := fun x hx => d2 x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons] at u1 u2 v1 v2 ⊢
      rw [(step _ _).1] at u1 v1
      rw [(step _ _).2] at u2 v2
      obtain ⟨a0, a1, -, -⟩ := bounds L hL
      obtain ⟨b0, b1, -, -⟩ := bounds K hK
      rw [u2] at a1 u1
      rw [v2] at b1 v1
      -- the two tails have denominators in [0, s) that agree mod s
      have hS : ev (S (L.map (· - 1))) = ev (S (K.map (· - 1))) := by
        have e : ev (S (L.map (· - 1))) - ev (S (K.map (· - 1)))
            = x.den * ((((i - 1 : ℕ) : ℤ) - n) - (((j - 1 : ℕ) : ℤ) - m)) := by
          linear_combination v1 - u1
        have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro _ e.symm) (by rw [abs_lt]; constructor <;> linarith)
        linarith
      rw [S_cons, S_cons, digits_unique L K hL hK (by rw [u2, v2]) hS]

/-- the denominator `S_x(q)` of the paper -/
noncomputable def Sq (x : ℚ) : ℤ[X] := (existsUnique_den x).choose

lemma Sq_spec (x : ℚ) : IsDen x (Sq x) := (existsUnique_den x).choose_spec.1

/-- `S_{x+n} = S_x` -/
theorem Sq_add_int (x : ℚ) (n : ℤ) : Sq (x + n) = Sq x := by
  obtain ⟨m, c, c0, c2, c3, c4⟩ := Sq_spec (x + n)
  exact (existsUnique_den x).unique ⟨n + m, c, c0, c2, by rw [c3]; push_cast; ring, c4⟩ (Sq_spec x)

/-- **General theorem**, for the published polynomials and any denominator `s`. -/
theorem general (s : ℕ) (hs : 0 < s) (a b : ℤ) (ha : IsCoprime a (s : ℤ)) (hb : IsCoprime b (s : ℤ))
    (h : Sq ((a : ℚ) / s) = Sq ((b : ℚ) / s)) : (s : ℤ) ∣ (a - b) * (a * b + 1) := by
  obtain ⟨n, c, c0, c2, c3, c4⟩ := Sq_spec ((a : ℚ) / s)
  obtain ⟨m, d, d0, d2, d3, d4⟩ := Sq_spec ((b : ℚ) / s)
  obtain ⟨u1, u2⟩ := values c c0 c2 a n s hs ha c3
  obtain ⟨v1, v2⟩ := values d d0 d2 b m s hs hb d3
  rw [c4, d4, col_eq c c2, col_eq d d2] at h
  obtain ⟨w, hw⟩ := congruence _ _ h
  rw [u1, u2, v1] at hw
  refine ⟨w - ((n - m) * ((a + n * s) * (b + m * s) + 1) + (a - b) * (a * m + n * b + n * m * s)), ?_⟩
  linear_combination hw

/-- **Conjecture 1.2 of arXiv:2403.08446, necessity**, for the published polynomials. -/
theorem conjecture_1_2 (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (ha : IsCoprime a (p : ℤ)) (hb : IsCoprime b (p : ℤ))
    (h : Sq ((a : ℚ) / p) = Sq ((b : ℚ) / p)) : a * b ≡ -1 [ZMOD p] ∨ a ≡ b [ZMOD p] := by
  have c := general p hp.pos a b ha hb h
  have c' : p ∣ (a - b).natAbs * (a * b + 1).natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp c
  rcases hp.dvd_mul.mp c' with c | c
  · right; exact (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr c)).symm
  · left
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    rw [sub_neg_eq_add]; exact Int.natCast_dvd.mpr c

/-- `-1` is not a square modulo a prime `l = 3 mod 4`. -/
lemma no_sqrt (l : ℕ) (hl : l.Prime) (h3 : l % 4 = 3) (x : ZMod l) (hx : x ^ 2 = -1) : False := by
  have : Fact l.Prime := ⟨hl⟩
  have hu : x * (-x) = 1 := by linear_combination -hx
  let u : (ZMod l)ˣ := ⟨x, -x, hu, by rw [mul_comm]; exact hu⟩
  have h1 : u ^ (l - 1) = 1 := by
    have := pow_card_eq_one (x := u)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hl] at this
  have h2 : x ^ (l - 1) = 1 := by
    have := congrArg (fun v : (ZMod l)ˣ => (v : ZMod l)) h1
    simpa [u] using this
  obtain ⟨k, hk⟩ : ∃ k, l - 1 = 2 * (2 * k + 1) := ⟨l / 4, by omega⟩
  rw [hk, pow_mul, hx, Odd.neg_one_pow ⟨k, rfl⟩] at h2
  have h4 : ((2 : ℕ) : ZMod l) = 0 := by push_cast; linear_combination -h2
  have h5 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 l).mp h4)
  have := hl.two_le
  omega

/-- The same for prime powers `l^e` with `l = 3 mod 4`. -/
theorem prime_power (l e : ℕ) (hl : l.Prime) (h3 : l % 4 = 3) (a b : ℤ)
    (ha : IsCoprime a ((l ^ e : ℕ) : ℤ)) (hb : IsCoprime b ((l ^ e : ℕ) : ℤ))
    (h : Sq ((a : ℚ) / (l ^ e : ℕ)) = Sq ((b : ℚ) / (l ^ e : ℕ))) :
    a * b ≡ -1 [ZMOD (l ^ e : ℕ)] ∨ a ≡ b [ZMOD (l ^ e : ℕ)] := by
  have c := general (l ^ e) (pow_pos hl.pos e) a b ha hb h
  have key : ¬ ((l : ℤ) ∣ a - b ∧ (l : ℤ) ∣ a * b + 1) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have : Fact l.Prime := ⟨hl⟩
    have : (a : ZMod l) ^ 2 = -1 := by
      have e : a ^ 2 + 1 = l * (y + a * x) := by linear_combination hy + a * hx
      have := congrArg (fun z : ℤ => (z : ZMod l)) e
      push_cast at this
      rw [ZMod.natCast_self, zero_mul] at this
      exact eq_neg_of_add_eq_zero_left this
    exact no_sqrt l hl h3 _ this
  have c' : l ^ e ∣ (a - b).natAbs * (a * b + 1).natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp c
  by_cases h1 : (l : ℤ) ∣ a - b
  · right
    have h2 : ¬ l ∣ (a * b + 1).natAbs := fun h => key ⟨h1, Int.natCast_dvd.mpr h⟩
    have := (((Nat.Prime.coprime_iff_not_dvd hl).mpr h2).pow_left e).dvd_of_dvd_mul_right c'
    exact (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr this)).symm
  · left
    have h2 : ¬ l ∣ (a - b).natAbs := fun h => h1 (Int.natCast_dvd.mpr h)
    have := (((Nat.Prime.coprime_iff_not_dvd hl).mpr h2).pow_left e).dvd_of_dvd_mul_left c'
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    rw [sub_neg_eq_add]; exact Int.natCast_dvd.mpr this

/-- Witness: the value `S_{7/5} = q³ + 2q² + q + 1` printed in Example 7.8 of the paper (7/5 = 2 - 1/(2 - 1/3)). -/
theorem example_7_5 : Sq (7/5) = X ^ 3 + 2 * X ^ 2 + X + 1 := by
  refine (existsUnique_den _).unique (Sq_spec _) ⟨0, [2, 2, 3], by simp, by simp, by norm_num [hj], ?_⟩
  simp [col, Mneg, qint, Finset.sum_range_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  ring

end QRat
#print axioms QRat.existsUnique_den
#print axioms QRat.general
#print axioms QRat.conjecture_1_2
#print axioms QRat.prime_power
#print axioms QRat.example_7_5

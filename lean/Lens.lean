/-
Arithmetic core of note 48: if `p` is odd, `q` is prime to `p` and `p ∣ (r - q) * (q * r - 1)`,
then `q * r` is a square modulo `p`.
-/
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic

namespace Lens

/-- Hensel lifting, elementary form: a square root of `u` modulo `l`, prime to `l`, lifts to
`l ^ (k+1)` when `2` is prime to `l`. -/
lemma lift (l u : ℤ) (h2 : IsCoprime (2 : ℤ) l) :
    ∀ k : ℕ, ∀ n : ℤ, IsCoprime n l → l ∣ n ^ 2 - u →
      ∃ m : ℤ, IsCoprime m l ∧ l ^ (k + 1) ∣ m ^ 2 - u := by
  intro k
  induction k with
  | zero => intro n hn hd; exact ⟨n, hn, by simpa using hd⟩
  | succ k ih =>
    intro n hn hd
    obtain ⟨m, hm, w, hw⟩ := ih n hn hd
    obtain ⟨x, y, hxy⟩ := IsCoprime.mul_left h2 hm
    refine ⟨m + l * (-(w * x) * l ^ k), ?_, ?_⟩
    · exact hm.add_mul_left_left _
    · refine ⟨w * y + (w * x) ^ 2 * l ^ k, ?_⟩
      have e2 : x * (2 * m) = 1 - y * l := by linear_combination hxy
      have : (m + l * (-(w * x) * l ^ k)) ^ 2 - u
          = l ^ (k + 1) * w * (1 - x * (2 * m)) + (w * x) ^ 2 * l ^ (2 * k + 2) := by
        linear_combination hw
      rw [this, e2]; ring

/-- The prime power case. -/
lemma prime_pow_case (l : ℕ) (k : ℕ) (hl : l.Prime) (hk : 0 < k) (q r : ℤ)
    (hodd : Odd l) (hq : ¬ (l : ℤ) ∣ q) (h : (l : ℤ) ∣ (r - q) * (q * r - 1)) :
    ∃ n : ℤ, ((l : ℤ) ^ k) ∣ n ^ 2 - q * r := by
  have hdm : ∀ X Y : ℤ, (l : ℤ) ∣ X * Y → (l : ℤ) ∣ X ∨ (l : ℤ) ∣ Y := by
    intro X Y hXY
    rw [Int.natCast_dvd, Int.natAbs_mul] at hXY
    rcases hl.dvd_mul.mp hXY with h' | h'
    · exact Or.inl (Int.natCast_dvd.mpr h')
    · exact Or.inr (Int.natCast_dvd.mpr h')
  have h2 : IsCoprime (2 : ℤ) l := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 l := (Nat.coprime_two_left).mpr hodd
    simpa [Int.gcd] using this
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases hdm _ _ h with h1 | h1
  · have hc : IsCoprime q l := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      have : ¬ l ∣ q.natAbs := fun h' => hq (Int.natCast_dvd.mpr h')
      simpa using ((Nat.Prime.coprime_iff_not_dvd hl).mpr this).symm
    obtain ⟨m, -, hm⟩ := lift (l : ℤ) (q * r) h2 k' q hc (by
      have : q ^ 2 - q * r = -(q * (r - q)) := by ring
      rw [this]; exact (dvd_mul_of_dvd_right h1 q).neg_right)
    exact ⟨m, hm⟩
  · obtain ⟨m, -, hm⟩ := lift (l : ℤ) (q * r) h2 k' 1 isCoprime_one_left (by
      have : (1 : ℤ) ^ 2 - q * r = -(q * r - 1) := by ring
      rw [this]; exact h1.neg_right)
    exact ⟨m, hm⟩

/-- Chinese remainder step. -/
lemma crt_step (a b : ℤ) (hab : IsCoprime a b) (u : ℤ) (ha : ∃ n, a ∣ n ^ 2 - u)
    (hb : ∃ n, b ∣ n ^ 2 - u) : ∃ n, a * b ∣ n ^ 2 - u := by
  obtain ⟨n1, h1⟩ := ha
  obtain ⟨n2, h2⟩ := hb
  obtain ⟨x, y, hxy⟩ := hab
  refine ⟨n1 * (y * b) + n2 * (x * a), IsCoprime.mul_dvd ⟨x, y, hxy⟩ ?_ ?_⟩
  · have : (n1 * (y * b) + n2 * (x * a)) ^ 2 - u
        = a * (x * (n2 - n1) * (n1 * (y * b) + n2 * (x * a) + n1)) + (n1 ^ 2 - u) := by
      linear_combination (n1 * (n1 * (y * b) + n2 * (x * a) + n1)) * hxy
    rw [this]; exact dvd_add (dvd_mul_right _ _) h1
  · have : (n1 * (y * b) + n2 * (x * a)) ^ 2 - u
        = b * (y * (n1 - n2) * (n1 * (y * b) + n2 * (x * a) + n2)) + (n2 ^ 2 - u) := by
      linear_combination (n2 * (n1 * (y * b) + n2 * (x * a) + n2)) * hxy
    rw [this]; exact dvd_add (dvd_mul_right _ _) h2

/-- **Arithmetic core.** `p` odd, `q` prime to `p`, `p ∣ (r - q) (q r - 1)`: then `q r` is a
square modulo `p`. -/
theorem square_of_dvd (p : ℕ) (hp : Odd p) (q r : ℤ) (hq : IsCoprime q (p : ℤ))
    (h : (p : ℤ) ∣ (r - q) * (q * r - 1)) : ∃ n : ℤ, (p : ℤ) ∣ n ^ 2 - q * r := by
  suffices H : ∀ m : ℕ, (m : ℤ) ∣ p → ∃ n : ℤ, (m : ℤ) ∣ n ^ 2 - q * r from H p dvd_rfl
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow l k hl hk =>
    intro hm
    have hl' : l.Prime := hl
    have hlp : (l : ℤ) ∣ p := (dvd_pow_self (l : ℤ) hk.ne').trans (by exact_mod_cast hm)
    have hlpn : l ∣ p := by exact_mod_cast hlp
    have hodd : Odd l := Odd.of_dvd_nat hp hlpn
    have hnq : ¬ (l : ℤ) ∣ q := by
      intro hlq
      have hu := hq.isUnit_of_dvd' hlq hlp
      rcases Int.isUnit_iff.mp hu with h1 | h1
      · have : l = 1 := by exact_mod_cast h1
        exact hl'.one_lt.ne' this
      · omega
    obtain ⟨n, hn⟩ := prime_pow_case l k hl' hk q r hodd hnq (hlp.trans h)
    exact ⟨n, by exact_mod_cast hn⟩
  | zero =>
    intro hm
    rw [Nat.cast_zero, zero_dvd_iff] at hm
    have : p = 0 := by exact_mod_cast hm
    rw [this] at hp; exact absurd hp (by decide)
  | one => intro _; exact ⟨0, by simp⟩
  | coprime a b _ _ hab iha ihb =>
    intro hm
    have hm' : ((a : ℤ) * b) ∣ p := by exact_mod_cast hm
    have hc : IsCoprime (a : ℤ) b := Nat.isCoprime_iff_coprime.mpr hab
    have := crt_step a b hc (q * r) (iha ((dvd_mul_right _ _).trans hm'))
      (ihb ((dvd_mul_left _ _).trans hm'))
    simpa using this

/-- The same, in `ZMod p`. -/
theorem isSquare_zmod (p : ℕ) (hp : Odd p) (q r : ℤ) (hq : IsCoprime q (p : ℤ))
    (h : (p : ℤ) ∣ (r - q) * (q * r - 1)) : IsSquare ((q * r : ℤ) : ZMod p) := by
  obtain ⟨n, hn⟩ := square_of_dvd p hp q r hq h
  refine ⟨(n : ZMod p), ?_⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hn
  push_cast at this ⊢
  linear_combination -this

/-- **Bridge from Note A.** If `g = [[-q, *], [p, d]]` and `h = [[-r, *], [p, d']]` are in
`SL₂(ℤ)` (so `p ∣ q d + 1` and `p ∣ r d' + 1`) and their traces agree modulo `p` (step 5 of
Note A), then `q r` is a square modulo `p`. -/
theorem square_of_trace (p : ℕ) (hp : Odd p) (q r d d' : ℤ) (hg : (p : ℤ) ∣ q * d + 1)
    (hh : (p : ℤ) ∣ r * d' + 1) (htr : (p : ℤ) ∣ (d - q) - (d' - r)) :
    ∃ n : ℤ, (p : ℤ) ∣ n ^ 2 - q * r := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  obtain ⟨c, hc⟩ := htr
  have hq : IsCoprime q (p : ℤ) := ⟨-d, a, by linear_combination -ha⟩
  refine square_of_dvd p hp q r hq ⟨q * r * c - r * a + q * b, ?_⟩
  linear_combination q * r * hc - r * ha + q * hb

end Lens

#print axioms Lens.square_of_dvd
#print axioms Lens.isSquare_zmod
#print axioms Lens.square_of_trace

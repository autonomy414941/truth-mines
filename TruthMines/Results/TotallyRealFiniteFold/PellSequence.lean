module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pell sequences over a ring

These are the coefficients of the powers of `a + √(a²-1)`. The second
coefficient records the exponent modulo `a-1`. Its size at a real place
with `a ≥ 2` has elementary exponential bounds.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

variable {R S : Type*} [CommRing R] [CommRing S]

def Solves (a x y : R) : Prop := x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1

def pellPair (a : R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => let p := pellPair a n
             (a * p.1 + (a ^ 2 - 1) * p.2, p.1 + a * p.2)

def pellX (a : R) (n : ℕ) := (pellPair a n).1

def pellY (a : R) (n : ℕ) := (pellPair a n).2

@[simp] lemma pellX_zero (a : R) : pellX a 0 = 1 := rfl
@[simp] lemma pellY_zero (a : R) : pellY a 0 = 0 := rfl

lemma pellX_succ (a : R) (n : ℕ) :
    pellX a (n + 1) = a * pellX a n + (a ^ 2 - 1) * pellY a n := rfl

lemma pellY_succ (a : R) (n : ℕ) :
    pellY a (n + 1) = pellX a n + a * pellY a n := rfl

theorem pell_solves (a : R) (n : ℕ) : Solves a (pellX a n) (pellY a n) := by
  induction n with
  | zero => simp [Solves]
  | succ n ih =>
    unfold Solves at *
    rw [pellX_succ, pellY_succ]
    apply Eq.trans _ ih
    ring

theorem pell_mod (a : R) (n : ℕ) :
    (a - 1) ∣ pellX a n - 1 ∧ (a - 1) ∣ pellY a n - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := ih
    rw [pellX_succ, pellY_succ, Nat.cast_succ]
    refine ⟨⟨a * u + 1 + (a + 1) * pellY a n, ?_⟩, ⟨u + w + pellY a n, ?_⟩⟩
    · rw [show pellX a n = (a - 1) * u + 1 by rw [← hu]; ring]
      ring
    · rw [show pellX a n = (a - 1) * u + 1 by rw [← hu]; ring,
        show pellY a n = (a - 1) * w + n by rw [← hw]; ring]
      ring

lemma Solves.map {a x y : R} (h : Solves a x y) (f : R →+* S) : Solves (f a) (f x) (f y) := by
  simpa only [Solves, map_sub, map_pow, map_mul, map_one] using congrArg f (show _ = 1 from h)

lemma map_pell (f : R →+* S) (a : R) (n : ℕ) :
    f (pellX a n) = pellX (f a) n ∧ f (pellY a n) = pellY (f a) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pellX_succ, pellY_succ, map_add, map_sub, map_mul, map_pow, map_one, ih.1, ih.2,
      and_self]

lemma Solves.reduce {a x y : R} (h : Solves a x y) :
    Solves a (a * x - (a ^ 2 - 1) * y) (a * y - x) := by
  unfold Solves at *
  apply Eq.trans _ h
  ring

lemma Solves.small {a x y : ℝ} (h : Solves a x y) (ha : |a| ≤ 1 / 2) :
    |x| ≤ 1 ∧ |y| ≤ 2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hh
  unfold Solves at h
  have hz := mul_le_mul_of_nonneg_right hh (sq_nonneg y)
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg y, sq_nonneg x]

lemma pell_nonneg {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    0 ≤ pellX a n ∧ 0 ≤ pellY a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : 0 ≤ a := by linarith
    have hh : 0 ≤ a ^ 2 - 1 := by nlinarith
    rw [pellX_succ, pellY_succ]
    exact ⟨add_nonneg (mul_nonneg ha' ih.1) (mul_nonneg hh ih.2),
      add_nonneg ih.1 (mul_nonneg ha' ih.2)⟩

theorem pell_bounds {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    a ^ n ≤ pellY a (n + 1) ∧ pellY a (n + 1) ≤ (2 * a) ^ n := by
  induction n with
  | zero => simp [pellY_succ]
  | succ n ih =>
    have ha' : 0 ≤ a := by linarith
    constructor
    · rw [pow_succ', pellY_succ]
      exact (mul_le_mul_of_nonneg_left ih.1 ha').trans
        (le_add_of_nonneg_left (pell_nonneg ha (n + 1)).1)
    · have h : pellY a (n + 1 + 1) = 2 * a * pellY a (n + 1) - pellY a n := by
        rw [pellY_succ, pellY_succ, pellX_succ]
        ring
      rw [h, pow_succ']
      exact (sub_le_self _ (pell_nonneg ha n).2).trans
        (mul_le_mul_of_nonneg_left ih.2 (by positivity))

end TruthMines.Results.TotallyRealFiniteFold

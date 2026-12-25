module

public import TruthMines.Results.TotallyRealFiniteFold.PellSequence

/-!
# Comparing Pell sequences at a and 4a

For fixed index the ratio is bounded independently of a. For increasing
index it is at least exponential, uniformly for large a. Raising the
ratio to a fixed power therefore admits exponentially large parameters
while allowing only bounded parameters at each fixed index.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

/-- F and G denote the *squares* of the two second coordinates. -/
def Ratio (q : ℕ) (a F G : ℝ) : Prop :=
  a ^ 2 * (1 + F) ^ q ≤ (5 * (1 + G)) ^ q

variable {a : ℝ}

lemma ratio_small (q : ℕ) {x y : ℝ} (ha : |a| ≤ 1) (hx : |x| ≤ 2) :
    Ratio q a (x ^ 2) (y ^ 2) := by
  have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, one_pow] at ha'
  rw [sq_abs] at hx'
  exact (mul_le_of_le_one_left (by positivity) ha').trans
    (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg y]) q)

lemma ratio_large {q n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n)
    (hu : a ^ 2 ≤ ((2 : ℝ) ^ n) ^ q) :
    Ratio q a (pellY a n ^ 2) (pellY (4 * a) n ^ 2) := by
  let f := pellY a n
  let g := pellY (4 * a) n
  have h : (2 : ℝ) ^ n * (1 + f ^ 2) ≤ 5 * (1 + g ^ 2) := by
    cases n with
    | zero => omega
    | succ k =>
      have ha' : 1 ≤ a := by linarith
      have hf : 1 ≤ pellY a (k + 1) := (one_le_pow₀ ha').trans (pell_bounds ha k).1
      have hg : (2 : ℝ) ^ k * pellY a (k + 1) ≤ pellY (4 * a) (k + 1) := by
        apply le_trans (mul_le_mul_of_nonneg_left (pell_bounds ha k).2 (by positivity))
        rw [← mul_pow, show 2 * (2 * a) = 4 * a by ring]
        exact (pell_bounds (by linarith) k).1
      have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) (zero_le_one.trans hf)) hg 2
      have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hs' : (2 : ℝ) ^ k * pellY a (k + 1) ^ 2 ≤ pellY (4 * a) (k + 1) ^ 2 := by
        rw [mul_pow] at hs
        exact (mul_le_mul_of_nonneg_right (by nlinarith : (2 : ℝ) ^ k ≤ (2 ^ k) ^ 2)
          (sq_nonneg _)).trans hs
      simp only [f, g, pow_succ (2 : ℝ) k]
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hf) (zero_le_one.trans hk)]
  apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h q

def parameterBound (q n : ℕ) : ℝ := (5 * ((8 : ℝ) ^ n) ^ 2) ^ q

theorem Ratio.bound {q n : ℕ} (ha : 2 ≤ a)
    (h : Ratio q a (pellY a n ^ 2) (pellY (4 * a) n ^ 2)) : a ≤ parameterBound q n := by
  have hg : pellY (4 * a) n ≤ (8 : ℝ) ^ n * pellY a n := by
    cases n with
    | zero => simp
    | succ k =>
      apply le_trans (pell_bounds (by linarith : 2 ≤ 4 * a) k).2
      rw [show 2 * (4 * a) = 8 * a by ring, mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        (pell_bounds ha k).1 (pow_nonneg (by linarith) _) (by positivity)
  have he : 5 * (1 + pellY (4 * a) n ^ 2) ≤
      5 * ((8 : ℝ) ^ n) ^ 2 * (1 + pellY a n ^ 2) := by
    have hh := pow_le_pow_left₀ (pell_nonneg (by linarith : 2 ≤ 4 * a) n).2 hg 2
    rw [mul_pow] at hh
    nlinarith only [hh, one_le_pow₀ (n := 2) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := n))]
  have hh := le_trans h (pow_le_pow_left₀ (by positivity) he q)
  rw [mul_pow] at hh
  exact le_trans (by nlinarith : a ≤ a ^ 2) (le_of_mul_le_mul_right hh (by positivity))

end TruthMines.Results.TotallyRealFiniteFold

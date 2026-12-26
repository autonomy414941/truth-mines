module

public import TruthMines.Results.BernoulliEndpoint.Phase
public import TruthMines.Results.BernoulliEndpoint.Channel

/-!
# Three interlaced sequences of noise laws
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

/-- Squaring separates consecutive scales. Every third scale is used
as the successor in the same entropy telescoping sum. -/
def base (j : ℕ) := (2:ℕ) ^ (2^j)

lemma base_zero : base 0 = 2 := by simp [base]

lemma base_two (j : ℕ) : 2 ≤ base j := by
  unfold base
  exact Nat.le_self_pow (by positivity) _

lemma base_cast (j : ℕ) : (2:ℝ) ≤ base j := by exact_mod_cast base_two j

lemma base_next (j : ℕ) : base (j+1) = base j ^ 2 := by
  rw [base, base, pow_succ (2:ℕ) j, pow_mul]

lemma base_three (j : ℕ) : base (j+3) = base j ^ 8 := by
  unfold base
  rw [pow_add (2:ℕ) j, pow_mul]
  rfl

variable {G : Type} [AddCommGroup G]

def noise (p : Law G) (r : ℕ) : ℕ → Law G
  | 0 | 1 | 2 => p
  | j+3 => output p (noise p r j) (base j ^ r)

lemma noise_first (p : Law G) (r j : ℕ) (hj : j < 3) : noise p r j = p := by
  have hh : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hh with rfl|rfl|rfl <;> rfl

lemma noise_three (p : Law G) (r j : ℕ) :
    noise p r (j+3) = output p (noise p r j) (base j ^ r) := by
  rw [noise]

variable [Fintype G]

lemma energy_output (p q : Law G) (χ : AddChar G ℂ) (m : ℕ) :
    energy (output p q m) χ ≤ 2 * (m:ℝ)^2 * energy p χ + 2 * energy q χ := by
  unfold energy output
  rw [Law.E_combine, ← p.mul, ← p.const (2 * q.E _), ← p.add]
  apply p.mono
  intro x _
  rw [← q.mul, ← q.const (2 * (m:ℝ)^2 * _), ← q.add]
  apply q.mono
  intro y _
  have he := (err_add χ (m • x) y).trans
    (add_le_add (err_smul χ x m) le_rfl)
  nlinarith [sq_nonneg ((m:ℝ) * err χ x - err χ y),
    pow_le_pow_left₀ (err_nn ..) he 2]

/-- The first failed test carries a cost proportional to the inverse
square of its multiplier. -/
def factor (r : ℕ) : ℝ := if r = 0 then 4 else 16
def rate (r : ℕ) : ℝ := if r = 0 then 1 else 2

lemma factor_nn (r : ℕ) : 0 ≤ factor r := by unfold factor; split <;> norm_num

lemma rate_pos (r : ℕ) : 1 ≤ rate r := by unfold rate; split <;> norm_num

lemma start_bound {D : ℝ} (hd : 2 ≤ D) (r : ℕ) :
    factor r ≤ rate r * D^(r+2) := by
  rcases r with _|r
  · simp [rate,factor]
    nlinarith
  · have hh := pow_le_pow_right₀ (a := D) (by linarith : 1 ≤ D)
      (show 3 ≤ r+1+2 by omega)
    have he := pow_le_pow_left₀ (by norm_num) hd 3
    simp only [rate, factor, Nat.succ_ne_zero, ite_false]
    linarith

lemma step_bound {D a b c : ℝ} (hd : 2 ≤ D) (r : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : factor r * a^3 ≤ rate r * D^(r+2)*b^3)
    (hh : c ≤ 2 * (D^r)^2 * b + 2 * a) :
    factor r * c^3 ≤ rate r * (D^8)^(r+2)*b^3 := by
  have hd' : 1 ≤ D := by linarith
  have hd0 : 0 ≤ D := by linarith
  have hr : 0 < rate r := by linarith [rate_pos r]
  have hs : a^3 ≤ D^(r+2) * b^3 := by
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (show rate r ≤ factor r by unfold rate factor; split <;> norm_num) (by positivity)) h
  have hu : a ≤ D^(2*r+1) * b := by
    apply (pow_le_pow_iff_left₀ ha (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow, ← pow_mul]
    exact hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd' (by omega))
      (by positivity))
  have hv : c ≤ 4 * (D^(2*r+1)*b) := by
    have := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd' (show r*2 ≤ 2*r+1 by omega)) hb
    rw [← pow_mul] at hh
    linarith
  have hw : 16 * (4 * (D^(2*r+1)*b))^3 ≤ (D^8)^(r+2)*b^3 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hp : (16:ℝ) * 4^3 ≤ D^10 := by
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hd 10)
    refine le_trans (b := D^(10 + (2*r+1)*3) * b^3) ?_ ?_
    · rw [pow_add]
      linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ D^((2*r+1)*3) * b^3 by positivity)]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd' (by omega)) (by positivity)
  refine le_trans (b := 16 * (4 * (D^(2*r+1)*b))^3)
    (mul_le_mul (by unfold factor; split <;> norm_num) (pow_le_pow_left₀ hc hv 3)
      (by positivity) (by norm_num)) ?_
  rw [mul_assoc (rate r)]
  exact hw.trans (le_mul_of_one_le_left (by positivity) (rate_pos r))

lemma energy_noise (p : Law G) (χ : AddChar G ℂ) (r j : ℕ) {b : ℝ}
    (hb : energy p χ ≤ b) :
    factor r * energy (noise p r j) χ ^ 3 ≤ rate r * (base j : ℝ)^(r+2) * b^3 := by
  have hn := (energy_nn p χ).trans hb
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 3
    · rw [noise_first p r j hj]
      exact mul_le_mul (start_bound (base_cast j) r)
        (pow_le_pow_left₀ (energy_nn ..) hb _) (pow_nonneg (energy_nn ..) _)
        ((factor_nn r).trans (start_bound (base_cast j) r))
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
      rw [noise_three, base_three, Nat.cast_pow]
      apply step_bound (base_cast k) r (energy_nn ..) hn (energy_nn ..) (ih k (by omega))
      refine (energy_output ..).trans ?_
      rw [Nat.cast_pow]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl

lemma noise_total (p : Law G) (r n : ℕ) :
    (∑ j ∈ range n, ((noise p r (j+3)).H - (noise p r j).H)) ≤ 3 * gap p := by
  let f j := (noise p r j).H
  have ht := sum_range_add f 3 n
  rw [add_comm 3 n, sum_range_add] at ht
  simp only [add_comm 3] at ht
  have h0 : ∑ j ∈ range 3, f j = 3 * p.H := by
    rw [sum_congr rfl (g := fun _ ↦ p.H) (fun j hj ↦ by
      unfold f; rw [noise_first _ _ _ (mem_range.mp hj)])]
    simp
  have h1 : ∑ j ∈ range 3, f (n+j) ≤ 3 * log (Fintype.card G) := by
    refine le_trans (b := ∑ _ ∈ range 3, log (Fintype.card G)) ?_ (by simp)
    exact sum_le_sum fun j _ ↦ sub_nonneg.mp (gap_nonneg (noise p r (n+j)))
  rw [sum_sub_distrib]
  change (∑ j ∈ range n, f (j+3)) - ∑ j ∈ range n, f j ≤ _
  unfold gap
  linarith

end TruthMines.Results.BernoulliEndpoint

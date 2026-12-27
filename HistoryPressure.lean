module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Estimates for the conditional resampling gas

The tree series is controlled at nonzero exponential weight by iteration.
The linear comparison theorem takes a weighted influence bound on a finite
system and gives decay away from a change of boundary data.
-/

@[expose] public section
namespace HistoryPressure
open Real Finset

noncomputable section

theorem exp_two_fifths : exp (2/5) < 3/2 := by
  have hp : exp (2/5)^5 < (3/2:ℝ)^5 := by
    rw [← exp_nat_mul, show (↑(5:ℕ):ℝ)*(2/5) = ↑(2:ℕ)*1 by norm_num, exp_nat_mul]
    have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
    linarith
  by_contra! h
  exact (not_le.mpr hp) (pow_le_pow_left₀ (by norm_num) h _)

theorem tilt {p B : ℝ} (hp : p ≤ 1/24000) (hB : B ≤ 2/5) :
    p * exp B ≤ 1/16000 := by
  have ht := (exp_le_exp.mpr hB).trans exp_two_fifths.le
  calc p * exp B ≤ (1/24000) * (3/2) :=
          mul_le_mul hp ht (exp_pos B).le (by norm_num)
       _ = _ := by norm_num

def treeWeight : ℝ := 3330 * exp (1/4) / 16000

theorem slack : treeWeight * exp (1/2) < 1/2 := by
  have h : exp (3/4) < 9/4 := by
    have hp : exp (3/4)^4 < (9/4:ℝ)^4 := by
      rw [← exp_nat_mul, show (↑(4:ℕ):ℝ)*(3/4) = ↑(3:ℕ)*1 by norm_num, exp_nat_mul]
      have he := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
      linarith
    by_contra! hb
    exact (not_le.mpr hp) (pow_le_pow_left₀ (by norm_num) hb _)
  unfold treeWeight
  rw [div_mul_eq_mul_div, mul_assoc, ← exp_add, show (1:ℝ)/4+1/2=3/4 by norm_num]
  linarith

def trees (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x * exp (trees x n)

def marked (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => trees x (n+1) * (1 + marked x n)

/-- A rooted tree and a rooted tree with one additional marked vertex. -/
theorem budgets {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ treeWeight) (n : ℕ) :
    (0 ≤ trees x n ∧ trees x n ≤ 1/2) ∧ (0 ≤ marked x n ∧ marked x n ≤ 1) := by
  induction n with
  | zero => norm_num [trees, marked]
  | succ n ih =>
    have h1 : 0 ≤ trees x (n+1) := by rw [trees]; positivity
    have h2 : trees x (n+1) ≤ 1/2 := by
      rw [trees]
      apply le_trans _ slack.le
      exact mul_le_mul hy (exp_le_exp.mpr ih.1.2) (exp_pos _).le (hx.trans hy)
    refine ⟨⟨h1,h2⟩, ?_⟩
    rw [marked]
    have ha := ih.2.1
    exact ⟨by positivity, by nlinarith [ih.2.2]⟩

theorem row {B M : ℝ} (hB : B ≤ 1665/8) (hM : 0 ≤ M) (hm : M ≤ 1) :
    (1665*exp (1/4)+2*B)*exp (-(1/4))*(M/3330) ≤ 5/8 := by
  have he := exp_le_one_iff.mpr (by norm_num : -(1/4:ℝ) ≤ 0)
  have hp := exp_pos (-(1/4))
  have hu : (1665*exp (1/4)+2*B)*exp (-(1/4)) ≤ 1665+1665/4 := by
    rw [add_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero]
    nlinarith
  have ht := mul_le_mul hu (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 3330))
    (div_nonneg hM (by norm_num)) (by norm_num)
  linarith

/-- A comparison for finite nonnegative systems with a distance weight.
Here d is the weight exponent including the decay rate. -/
theorem comparison {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}
    {d f : ι → ℝ} {u : ℝ}
    (hK : ∀ i j, 0 ≤ K i j)
    (hf : ∀ i, 0 ≤ f i)
    (hrow : ∀ i, ∑ j, K i j * exp (d i - d j) ≤ 5/8)
    (hs : ∀ i, f i ≤ u * exp (-d i) + ∑ j, K i j * f j)
    (p : ι) : f p ≤ (8/3 * u) * exp (-d p) := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => f j * exp (d j))
    ⟨p, mem_univ _⟩
  have ht : (∑ j, K i j * f j) * exp (d i) ≤ 5/8 * (f i * exp (d i)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i)
      (mul_nonneg (hf i) (exp_pos _).le))
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro j hj
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (hi j hj) (mul_nonneg (hK i j) (exp_pos _).le))
    rw [show K i j * exp (d i - d j) * (f j * exp (d j)) =
        K i j * f j * (exp (d i - d j) * exp (d j)) by ring,
      ← exp_add, sub_add_cancel]
  have hz := mul_le_mul_of_nonneg_right (hs i) (exp_pos (d i)).le
  rw [add_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero] at hz
  have hp : f p * exp (d p) ≤ f i * exp (d i) := hi p (mem_univ _)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  linarith

theorem boundary {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}
    {d f : ι → ℝ} {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hK : ∀ i j, 0 ≤ K i j)
    (hf : ∀ i, 0 ≤ f i)
    (hrow : ∀ i, ∑ j, K i j * exp (d i - d j) ≤ 5/8)
    (hs : ∀ i, f i ≤ (v * (exp (1/4)+2*B) * exp (-(1/4))/3330) * exp (-d i) +
          ∑ j, K i j * f j)
    (p : ι) : f p ≤ (v * (1+2*B)/1248) * exp (-d p) := by
  refine le_trans (comparison hK hf hrow hs p) (mul_le_mul_of_nonneg_right ?_
    (exp_pos _).le)
  have he := exp_le_one_iff.mpr (by norm_num : -(1/4:ℝ) ≤ 0)
  have ha : (exp (1/4)+2*B)*exp (-(1/4)) ≤ 1+2*B := by
    rw [add_mul, ← exp_add, add_neg_cancel, exp_zero]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left ha hv, mul_nonneg hv hB]


section Finite
variable {Ω I : Type*} [Fintype Ω]
variable (μ : Ω → ℝ) (P : I → Ω → Ω → ℝ) (q : I → Ω → ℝ)

/-- One mandatory success in a finite conditional resampling. The input and
output densities are taken relative to the measure μ, which need not
itself be normalized. -/
theorem reverse_update (i : I)
    (balance : ∀ x y, μ x * P i x y = μ y * P i y x)
    (f : Ω → ℝ) (y : Ω) :
    ∑ x, μ x * f x * q i x * P i x y = μ y * ∑ x, P i y x * q i x * f x := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = (μ x * P i x y) * q i x * f x := by ring
    _ = _ := by rw [balance]; ring

def reverseChain : List I → Ω → ℝ
  | [], _ => 1
  | i :: t, x => ∑ y, P i x y * q i y * reverseChain t y

theorem chain_cost
    (hP : ∀ i x y, 0 ≤ P i x y) (hq : ∀ i x, 0 ≤ q i x)
    (hc : ∀ i x, ∑ y, P i x y * q i y ≤ 1/24000)
    (w : List I) (x : Ω) :
    reverseChain P q w x ≤ (1/24000) ^ w.length := by
  induction w generalizing x with
  | nil => simp [reverseChain]
  | cons i t ih =>
    rw [reverseChain, List.length_cons, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc i x) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y)
      (mul_nonneg (hP i x y) (hq i y))

end Finite

end
end HistoryPressure


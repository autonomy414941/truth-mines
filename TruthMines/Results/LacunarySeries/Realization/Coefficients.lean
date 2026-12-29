module

public import TruthMines.Results.LacunarySeries.Realization.Sample

/-!
# Move all derivatives to the input support

An Euler derivative of order `l` introduces a factor `N^l` or `M^l`.
Moving the output to the common support `N` costs only the factor
`b^(-k)`, still of sublinear height.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}
variable {A : Coding b c ν} {i : ι} {s : Scale}

namespace Coding

variable (A : Coding b c ν)

theorem shift_limit (d : ℕ) :
    Tendsto (fun n => (A.k n : ℝ)^d / A.M n) atTop (𝓝 0) := by
  have hb : (1 : ℝ) < b := by exact_mod_cast A.base
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_)
    ((tendsto_pow_const_div_const_pow_of_one_lt d hb).comp A.k_grows)
  exact div_le_div_of_nonneg_left (by positivity)
    (pow_pos (zero_lt_one.trans hb) _) (by exact_mod_cast A.growth n)

def coeff : Option ι × ℕ → ℕ → ℚ
  | (none,l) => weight A.M (fun n => point b ^ A.k n) l
  | (some i,l) => weight A.N (digit ν (some i)) l

theorem common (j : Option ι × ℕ) :
    A.euler j = ∑' n, rat (A.coeff j n * point b ^ A.N n) := by
  rcases j with ⟨_ | i,l⟩
  · apply tsum_congr
    intro n
    simp only [coeff,support,weight,digit,mul_one]
    rw [mul_assoc, ← pow_add, add_comm (A.k n), ← A.pair]
  · rfl

theorem small (j : Option ι × ℕ) : Small A.N (A.coeff j) := by
  rcases j with ⟨_ | i,l⟩
  · have hk : Small A.M (fun n => point b ^ A.k n) := by
      simpa only [Small,height_pow,pow_one,zero_mul,div_mul_eq_mul_div] using
        (A.shift_limit 1).mul_const (height (point b))
    have ht := (show Tendsto _ _ _ from hk.weight A.hadamard_M l).const_mul 2
    rw [mul_zero] at ht
    refine squeeze_zero (fun n => div_nonneg (height_nonneg _) (Nat.cast_nonneg _))
      (fun n => ?_) ht
    rw [← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr (A.N_pos n))
      (Nat.cast_pos.mpr (A.M_pos n)),mul_right_comm 2, mul_comm (2 * _)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast A.M_le n) (height_nonneg _)
  · exact (digit_small _ _ _).weight A.hadamard_N l

def multiplier (n : ℕ) : ℂ := rat (point b) ^ A.k n

end Coding

namespace Sample

theorem slow_multiplier : Slow s A.multiplier := by
  refine slow_of_bounded (C := 1) (.of_forall fun n => ?_)
  rw [Coding.multiplier,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_point A.base).le

omit [Fintype ι] in
theorem slow_digit (j : ι) : Slow s (fun n => rat (digit ν (some j) n)) := by
  refine slow_of_bounded (C := 1) (.of_forall fun n => ?_)
  by_cases hn : ν n = j <;> simp [digit,hn]

variable (h : Sample A i s)
include h

theorem slow_coeff (j : Option ι × ℕ) : Slow s (fun n => rat (A.coeff j n)) := by
  rcases j with ⟨_ | t,l⟩
  · simp only [Coding.coeff,weight,map_mul,map_pow,map_natCast]
    exact (h.slow_M.pow l).mul slow_multiplier
  · simp only [Coding.coeff,weight,map_mul,map_pow,map_natCast]
    exact (h.slow_N.pow l).mul (slow_digit _)

end Sample

end TruthMines.LacunarySeries.Realization

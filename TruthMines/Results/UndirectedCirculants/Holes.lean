module

public import TruthMines.Results.UndirectedCirculants.Repetitions
public import TruthMines.Core.Combinatorics.PowerScaleCounting
public import Mathlib.Analysis.SpecificLimits.Basic


/-! # The relative cost of vanishing fractions of holes -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis TruthMines.Core.Combinatorics.PowerScaleCounting
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {k m d : ℕ} {E : ℕ → ℕ}

theorem few_holes (hm : 0 < m)
    (hE : Tendsto (fun d => (E d : ℝ) / (d : ℝ)^(k+1)) atTop (nhds 0)) :
    ∀ᶠ d : ℕ in atTop, E d + 2*k*(d+3)^k ≤ (d/m+1)^(k+1) := by
  let δ : ℝ := 1 / (m : ℝ) ^ (k+1)
  have he : Tendsto (fun d : ℕ => (E d : ℝ) / (d : ℝ)^(k+1) + 4*(k : ℝ) / (d : ℝ))
      atTop (nhds 0) := by
    simpa using hE.add (tendsto_const_div_atTop_nhds_zero_nat (4*(k : ℝ)))
  obtain ⟨N,hN⟩ := absorb k 3 (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)
  filter_upwards [he.eventually_le_const (show 0 < δ by unfold δ; positivity),
    eventually_gt_atTop N] with d hd hd'
  have dh : 0 < d := Nat.zero_lt_of_lt hd'
  have hd0 : (0:ℝ) < d := by positivity
  have hd1 : (d : ℝ) ≤ ((d/m+1 : ℕ) : ℝ) * m := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (d / m))).le
  have h : (E d : ℝ) + 4*k*(d : ℝ)^k ≤ δ * (d : ℝ)^(k+1) := by
    apply (div_le_iff₀ (by positivity)).mp
    rw [add_div, pow_succ' (d : ℝ), mul_div_mul_right _ _ (by positivity : (d : ℝ) ^ k ≠ 0)]
    rwa [pow_succ' (d : ℝ)] at hd
  have hs := hN d hd'
  rw [Nat.cast_ofNat, one_mul] at hs
  have hb : (E d : ℝ) + 2*k*((d : ℝ)+3)^k ≤ ((d/m+1 : ℕ) : ℝ)^(k+1) := calc
    _ ≤ E d + 2*(k : ℝ)*(2*(d : ℝ)^k) := by gcongr
    _ ≤ δ * (d : ℝ)^(k+1) := by convert h using 1; ring
    _ ≤ δ * (((d/m+1 : ℕ) : ℝ) * m)^(k+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0.le hd1 _) (by unfold δ; positivity)
    _ = _ := by
      unfold δ
      rw [mul_pow, one_div, mul_comm (((d/m+1 : ℕ) : ℝ) ^ _),
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact_mod_cast hb

def overhead (k : ℕ) := 4 + 2*(k+2)*2

theorem cost_bound (k : ℕ) (h : m ≤ d) :
    (d+4+2*(k+2)*(d/m+1))*m ≤ (m+overhead k)*d := by
  have hh : (d/m+1)*m ≤ 2*d := by
    rw [add_mul, one_mul, mul_comm (d / m)]
    have := Nat.mul_div_le d m
    omega
  calc
    _ = d*m + 4*m + 2*(k+2)*((d/m+1)*m) := by ring
    _ ≤ d*m + 4*d + 2*(k+2)*(2*d) := by gcongr
    _ = _ := by unfold overhead; ring

end TruthMines.Results.UndirectedCirculants

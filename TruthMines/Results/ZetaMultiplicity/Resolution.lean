module

public import TruthMines.Results.ZetaMultiplicity.LocalLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Resolution on the scale of the double logarithm

The longer test has length k times that of the average used to
control the tails. The constant in the bound for this average must
be independent of k.
-/

@[expose] public noncomputable section

open Finset Filter Real
open scoped Topology

namespace TruthMines.ZetaMultiplicity

def widthIndex (k : ℕ) (t : ℝ) : ℕ := ⌊log (log t) / (8 * k)⌋₊

def mainIndex (k : ℕ) (t : ℝ) : ℕ := k * widthIndex k t

variable {k : ℕ}

theorem width_top (hk : 0 < k) : Tendsto (widthIndex k) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const
    (by positivity : 0 < 8 * (k:ℝ)))

theorem width_bounds (hk : 0 < k) :
    ∀ᶠ t : ℝ in atTop, 0 < log (log t) ∧ 0 < widthIndex k t ∧
      8 * k * widthIndex k t ≤ log (log t) ∧ log (log t) ≤ 16 * k * widthIndex k t := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_gt_atTop 0),
    (width_top hk).eventually (eventually_ge_atTop 1)] with t ht hu
  refine ⟨ht,hu,?_,?_⟩
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (div_nonneg ht.le (by positivity))
  · have h₁ := (div_lt_iff₀ (by positivity : 0 < 8*(k:ℝ))).mp
      (Nat.lt_floor_add_one (log (log t)/(8*k)))
    have h₂ : (1:ℝ) ≤ widthIndex k t := by exact_mod_cast hu
    unfold widthIndex at *
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]

theorem slow_main (hk : 0 < k) : Slow (mainIndex k) := by
  constructor
  · exact tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left _ hk) (width_top hk)
  · have he := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const (by norm_num : (0:ℝ) < 2))
    refine squeeze_zero' ?_ ?_ he
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht using div_nonneg
        (by positivity) (log_pos ht).le
    filter_upwards [eventually_gt_atTop (1:ℝ),width_bounds hk] with t ht hu
    rw [div_le_iff₀ (log_pos ht)]
    change (4:ℝ)^mainIndex k t ≤ exp (-(log (log t)/2)) * log t
    rw [← exp_log (by norm_num : (0:ℝ) < 4), ← exp_nat_mul]
    conv_rhs => rhs; rw [← exp_log (log_pos ht)]
    rw [← exp_add,exp_le_exp, mainIndex, Nat.cast_mul]
    have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
      (show 0 ≤ (k:ℝ) * widthIndex k t by positivity)
    linarith [hu.2.2.1,hu.1]

variable (K : Type) [Field K] [NumberField K]

theorem prefix_bound (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 0 < k → ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      ∀ j ∈ range (widthIndex k t),
        tested (multiplicity K) R (focus (j+1) t) ≤ B * widthIndex k t * log t := by
  obtain ⟨C,hC,h⟩ := focus_error K line
  let D := (Module.finrank ℚ K : ℝ)/2 + 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨C + 2 * D, by positivity, fun k hk => ?_⟩
  have hp := disks_iff.mp ((poisson_limit K line).eventually (gt_mem_nhds
    (show (Module.finrank ℚ K : ℝ)/2 < D by unfold D; linarith)))
  filter_upwards [hp,eventually_ge_atTop (2:ℝ),
    (slow_main hk).small.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht₂ he
  have hl := log_pos (show 1 < t by linarith)
  have he' := (div_lt_iff₀ hl).mp he
  rw [one_mul] at he'
  have hu : ∀ᶠ R : ℝ in atTop, ∀ j ∈ range (widthIndex k t),
      |tested (multiplicity K) R (focus (j+1) t) -
        ↑(j+1) * tested (multiplicity K) R (poissonTest 2 t)| ≤
          C * 4^(j+1) * ↑(j+1) + tested (multiplicity K) R (poissonTest 2 t) :=
    (eventually_all_finset _).mpr fun j _ => h t ht₂ _ (Nat.succ_pos j)
  filter_upwards [ht,hu] with R hR hh j hj
  have hj' : j+1 ≤ widthIndex k t := mem_range.mp hj
  have hn : (↑(j+1):ℝ) ≤ widthIndex k t := by exact_mod_cast hj'
  have ha := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (hj'.trans (Nat.le_mul_of_pos_left _ hk))).trans he'.le
  have hb : C * 4^(j+1) * (↑(j+1):ℝ) ≤ C * log t * widthIndex k t := by gcongr
  have hc : tested (multiplicity K) R (poissonTest 2 t) ≤ D * log t :=
    ((div_lt_iff₀ hl).mp hR).le
  have hf : 1 ≤ (↑(j+1):ℝ) := by exact_mod_cast Nat.succ_pos j
  have hg := mul_le_mul_of_nonneg_right (show (↑(j+1):ℝ)+1 ≤ 2*widthIndex k t by linarith)
    (mul_pos hd hl).le
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (↑(j+1):ℝ) + 1)
  linarith only [hm, hg, hb, (abs_le.mp (hh j hj)).2]

end TruthMines.ZetaMultiplicity

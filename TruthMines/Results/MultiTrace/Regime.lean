module

public import TruthMines.Results.MultiTrace.Scale

/-!
# Simultaneous growth of alphabet size and trace count
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

open Filter Topology

variable {q t : ℕ}

namespace Parameter

variable (p : Parameter)

lemma slope_pos : 0 < (Parameter.slope p) := by
  have he := (one_lt_div (Parameter.base_pos p)).mpr ((Parameter.base_lt p).trans (Parameter.growth_gt p))
  exact inv_pos.mpr (mul_pos (by norm_num) (log_pos he))

lemma growth_sqrt (hq : 0 < q) (ht : (t:ℝ) ≤ (Parameter.slope p) * log q) :
    ((Parameter.growth p) / (Parameter.base p))^t ≤ √(q:ℝ) := by
  have he := log_pos ((one_lt_div (Parameter.base_pos p)).mpr ((Parameter.base_lt p).trans (Parameter.growth_gt p)))
  rw [slope,inv_mul_eq_div,le_div_iff₀ (by positivity)] at ht
  have hp := div_pos (zero_lt_one.trans (Parameter.growth_gt p)) (Parameter.base_pos p)
  rw [sqrt_eq_rpow,rpow_def_of_pos (by positivity),← exp_log (pow_pos hp t),log_pow,exp_le_exp]
  linarith only [ht]

def tolerance (q : ℕ) := (27 + 13*log 2 + 13*log q) / √(q:ℝ)

lemma tolerance_limit : Tendsto tolerance atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have hc := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (27 + 13*log 2)
  unfold tolerance
  simpa only [Function.comp_def,zero_add,mul_zero,
    show ∀ q : ℕ, (27 + 13*log 2 + 13*log q) / √(q:ℝ) =
      (27 + 13*log 2) / √(q:ℝ) + 13 * (log q / √(q:ℝ)) from fun q => by ring] using
    hc.add ((hh.comp tendsto_natCast_atTop_atTop).const_mul 13)

lemma accuracy (hq : 0 < q) (ht : 0 < t) (h : (t:ℝ) ≤ (Parameter.slope p) * log q) :
    |((Parameter.leading p) q t - (Parameter.capacity p) q t) / (Parameter.base p)^t - (Parameter.loss p) t / (Parameter.base p)^t| ≤ tolerance q := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb := pow_pos (Parameter.base_pos p) t
  have hg := pow_pos (zero_lt_one.trans (Parameter.growth_gt p)) t
  have hh := (Parameter.growth_sqrt p) hq h
  have hl := log_nonneg hq'
  have hu : log ((q:ℝ)+1) ≤ log 2 + log q := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  let A := 27 + 13 * log 2 + 13 * log q
  have ha : 2 ≤ A := by unfold A; linarith only [hl,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have he : |(Parameter.leading p) q t - (Parameter.capacity p) q t - (Parameter.loss p) t| ≤ A * (Parameter.growth p)^t / q := by
    rw [abs_le]
    constructor
    · have h₁ := div_le_div_of_nonneg_right (((Parameter.charge_growth p) t).trans
        (mul_le_mul_of_nonneg_right ha hg.le)) (by positivity : 0 ≤ (q:ℝ))
      linarith only [(Parameter.capacity_upper p) hq ht,h₁]
    have h₂ := ((Parameter.error_growth p) q t).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 27 + 13*log ((q:ℝ)+1) ≤ A by
        unfold A; linarith only [hu]) hg.le) (by positivity))
    linarith only [(Parameter.capacity_lower p) hq ht,h₂]
  rw [← sub_div,abs_div,abs_of_pos hb]
  apply (div_le_div_of_nonneg_right he hb.le).trans
  calc
    _ = A * ((Parameter.growth p) / (Parameter.base p))^t / q := by rw [div_pow]; ring
    _ ≤ A * √(q:ℝ) / q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by linarith)) (by positivity)
    _ = tolerance q := by
      change A * √(q:ℝ) / (q:ℝ) = A / √(q:ℝ)
      rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,mul_self_sqrt (by positivity)]

end Parameter

end

end TruthMines.Results.MultiTrace

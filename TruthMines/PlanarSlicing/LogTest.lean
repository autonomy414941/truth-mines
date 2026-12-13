module

public import TruthMines.PlanarSlicing.Observation
public import TruthMines.PlanarSlicing.LogLine

/-!
# Testing projection costs against a logarithmic charge
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

def logCharge (hh : 0 < h) : Charge where
  fee := logFee h
  continuous := by
    unfold logFee
    exact continuousOn_id.mul ((continuousOn_const.add
      (continuousOn_id.div_const h)).log (fun d hd => by
        have h0 := hd.1
        dsimp
        positivity))
  nonneg _ hd := logFee_nonneg hh hd
  bound := logFee h 2
  le d h0 h2 := by
    apply mul_le_mul h2 _ (log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)
    exact log_le_log (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_right h2 hh.le))

def exponentialPenalty (h : ℝ) (g : ℂ → ℝ) (z : ℂ) (x : Disk) :=
  linePenalty (field h g z ⟪(x:ℂ),z⟫)

lemma exponentialPenalty_continuous (hh : 0 < h) (hg : Bounded g) :
    Continuous (Function.uncurry (exponentialPenalty h g)) :=
  linePenalty_continuous.comp (pullback (field_continuous hh hg))

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma log_observed_test (hh : 0 < h) (hg : Bounded g) (hz : ‖z‖ = 1) :
    (∫ x, observed h g z x ∂μ) - (∫ x, observed h g z x ∂ν) ≤
      logPrice * projectionCost μ ν (logCharge hh) z +
        h * ∫ x, exponentialPenalty h g z x ∂ν := by
  have hc := segment_continuous (profile_continuous hh hg) z
  have he := linePenalty_continuous.comp (segment_continuous (field_continuous hh hg) z)
  let p : Potentials Segment (logCharge hh) := {
    left := ⟨fun u => profile h g z u / logPrice, by fun_prop⟩
    right := ⟨fun v => (-profile h g z v - h * linePenalty (field h g z v)) / logPrice,
      by exact ((hc.neg.sub (continuous_const.mul he)).div_const _)⟩
    feasible := fun u v => by
      simp only [ContinuousMap.coe_mk, logCharge]
      rw [← add_div, div_le_iff₀ logPrice_pos, Subtype.dist_eq, Real.dist_eq]
      linarith only [log_line hh hg hz u v] }
  have hi : Integrable (observed h g z) ν :=
    section_int ν (observed_continuous hh hg) z
  have hj : Integrable (exponentialPenalty h g z) ν :=
    section_int ν (exponentialPenalty_continuous hh hg) z
  have H : payoff μ ν (project z) p ≤ projectionCost μ ν (logCharge hh) z :=
    le_ciSup (projectionCost_bdd μ ν (logCharge hh) z) p
  simp only [payoff, p, ContinuousMap.coe_mk, project_unit hz, integral_div] at H
  change (∫ x, observed h g z x ∂μ) / logPrice +
    (∫ x, -observed h g z x - h * exponentialPenalty h g z x ∂ν) / logPrice ≤ _ at H
  rw [integral_sub (f := fun x => -observed h g z x) hi.neg (hj.const_mul _),
    integral_neg, integral_const_mul,
    ← add_div, div_le_iff₀ logPrice_pos] at H
  linarith only [H]

end TruthMines.PlanarSlicing

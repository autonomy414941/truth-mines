module

public import TruthMines.Results.PlanarSlicing.Dual
public import TruthMines.Results.PlanarSlicing.LineTest

/-!
# Quadratic transport controls the regularized potential

First test a single line by a continuous dual pair. Then integrate
in the direction, putting the energy term under the original second
measure before applying the square function estimate.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

def observed (h : ℝ) (g : ℂ → ℝ) (z : ℂ) (x : Disk) :=
  profile h g z ⟪(x:ℂ),z⟫

def penalty (h : ℝ) (g : ℂ → ℝ) (z : ℂ) (x : Disk) :=
  field h g z ⟪(x:ℂ),z⟫ ^ 2

def regularized (h : ℝ) (g : ℂ → ℝ) (x : Disk) :=
  ∫ y, g y * log (shift h ((x:ℂ)-y)) ∂patch

lemma pullback {f : ℂ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p : ℂ × Disk => f p.1 ⟪(p.2:ℂ),p.1⟫) :=
  hf.comp (show Continuous (fun p : ℂ × Disk => (p.1, ⟪(p.2:ℂ),p.1⟫)) by fun_prop)

lemma observed_continuous (hh : 0 < h) (hg : Bounded g) :
    Continuous (Function.uncurry (observed h g)) :=
  pullback (profile_continuous hh hg)

lemma penalty_continuous (hh : 0 < h) (hg : Bounded g) :
    Continuous (Function.uncurry (penalty h g)) :=
  (pullback (field_continuous hh hg)).pow 2

lemma segment_continuous {f : ℂ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (z : ℂ) : Continuous (fun t : Segment => f z t) :=
  hf.comp (show Continuous (fun x : Segment => (z,(x:ℝ))) by fun_prop)

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma section_int {f : ℂ → Disk → ℝ} (hf : Continuous (Function.uncurry f))
    (z : ℂ) : Integrable (f z) ν := by
  apply disk_int
  exact hf.comp (show Continuous (fun x : Disk => (z,x)) by fun_prop)

lemma observed_test (hh : 0 < h) (hg : Bounded g) (hz : ‖z‖ = 1) :
    h * ((∫ x, observed h g z x ∂μ) - ∫ x, observed h g z x ∂ν) ≤
      lineCost * projected μ ν z + h^2 * ∫ x, penalty h g z x ∂ν := by
  have hc := segment_continuous (profile_continuous hh hg) z
  have he := segment_continuous (field_continuous hh hg) z
  let p : Potentials Segment := {
    left := ⟨fun u => h * profile h g z u / lineCost, by fun_prop⟩
    right := ⟨fun v => (-h * profile h g z v - h^2 * field h g z v ^ 2) / lineCost,
      by fun_prop⟩
    feasible := fun u v => by
      simp only [ContinuousMap.coe_mk, quadratic]
      rw [← add_div, div_le_iff₀ lineCost_pos, Subtype.dist_eq, Real.dist_eq, sq_abs]
      linarith only [line_test hh hg hz u v] }
  have hi : Integrable (observed h g z) ν :=
    section_int ν (observed_continuous hh hg) z
  have hj : Integrable (penalty h g z) ν :=
    section_int ν (penalty_continuous hh hg) z
  have H : payoff μ ν (project z) p ≤ projected μ ν z := le_ciSup (projected_bdd μ ν z) p
  simp only [payoff, p, ContinuousMap.coe_mk, project_unit hz, integral_div] at H
  change (∫ x, h * observed h g z x ∂μ) / lineCost +
    (∫ x, -h * observed h g z x - h^2 * penalty h g z x ∂ν) / lineCost ≤ _ at H
  rw [integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, ← add_div, div_le_iff₀ lineCost_pos] at H
  linarith only [H]

end TruthMines.Results.PlanarSlicing

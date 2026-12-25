module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Normalized smooth compactly supported complex Schwartz tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology SchwartzMap BigOperators ContDiff NNReal ENNReal InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration
open scoped ContDiff SchwartzMap

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth radial bump of outer radius r and inner radius r/2. -/
def radiusBump (c : G) (r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  ⟨r/2,r,by positivity,by linarith⟩

variable [FiniteDimensional ℝ G] [HasContDiffBump G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)] {c : G}

theorem normalizedComplexBump_compactFun (ψ : ContDiffBump c) :
    HasCompactSupport (fun x : G => (ψ.normed volume x : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (ψ.hasCompactSupport_normed (μ := volume))
  intro x hx
  apply subset_closure
  simpa [Function.mem_support,Complex.ofReal_eq_zero] using hx

/-- The complex Schwartz test of an actual Haar-normalized smooth bump. -/
def normalizedComplexBump (ψ : ContDiffBump c) : 𝓢(G,ℂ) :=
  (normalizedComplexBump_compactFun ψ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ψ.contDiff_normed)

theorem normalizedComplexBump_compact (ψ : ContDiffBump c) :
    HasCompactSupport (normalizedComplexBump ψ : G → ℂ) :=
  normalizedComplexBump_compactFun ψ

theorem normalizedComplexBump_tsupport (ψ : ContDiffBump c) :
    tsupport (normalizedComplexBump ψ : G → ℂ) = Metric.closedBall c ψ.rOut := by
  have h : Function.support (normalizedComplexBump ψ : G → ℂ) =
      Function.support (ψ.normed volume) := by
    ext x
    change ((ψ.normed volume x : ℂ) ≠ 0) ↔ ψ.normed volume x ≠ 0
    simp
  rw [tsupport,h,←tsupport,ContDiffBump.tsupport_normed_eq]

theorem normalizedComplexBump_integral (ψ : ContDiffBump c) :
    ∫ x : G, normalizedComplexBump ψ x = 1 := by
  change (∫ x : G, (ψ.normed volume x : ℂ)) = 1
  rw [integral_complex_ofReal,ContDiffBump.integral_normed,Complex.ofReal_one]

theorem normalizedComplexBump_norm_integral (ψ : ContDiffBump c) :
    ∫ x : G, ‖normalizedComplexBump ψ x‖ = 1 := by
  change (∫ x : G, ‖(ψ.normed volume x : ℂ)‖) = 1
  calc
    _ = ∫ x : G, ψ.normed volume x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Complex.norm_real,Real.norm_of_nonneg (ψ.nonneg_normed x)]
    _ = 1 := ψ.integral_normed

theorem normalizedComplexBump_support_ball (ψ : ContDiffBump c) {x : G}
    (hx : normalizedComplexBump ψ x ≠ 0) : x ∈ Metric.ball c ψ.rOut := by
  have h : x ∈ Function.support (ψ.normed volume) := by
    change (ψ.normed volume x : ℂ) ≠ 0 at hx
    simpa [Function.mem_support] using hx
  rwa [ContDiffBump.support_normed_eq] at h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration

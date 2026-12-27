module

public import TruthMines.Results.MatchedSpinEnds.RayCoefficients
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A projective curvature equation along any accumulating sequence separates two adjacent orders. -/
@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

lemma separate {u v : ℝ → ℂ} {a : ℂ}
    (hu : HasDerivAt u 0 0) (hv : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 a))
    (h : ∃ᶠ s in 𝓝[>] (0:ℝ), (ofReal s)^5*u s + (ofReal s)^6*v s = 0) : a = 0 := by
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have he : ∃ᶠ s in 𝓝[>] (0:ℝ), u s = -(ofReal s) * v s := by
    apply (h.and_eventually hp).mono
    rintro s ⟨hs,hs'⟩
    have hn : (ofReal s) ≠ 0 := ofReal_ne_zero.mpr hs'.ne'
    apply mul_left_cancel₀ (pow_ne_zero 5 hn)
    rw [eq_neg_of_add_eq_zero_left hs]
    ring
  have hc : Tendsto (fun s : ℝ => (ofReal s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt (x := 0)).continuousWithinAt
      (s := Ioi 0) |>.tendsto
  have h₀ : u 0 = 0 := by
    simpa using tendsto_nhds_unique_of_frequently_eq
      (hu.continuousAt.continuousWithinAt.tendsto) (hc.neg.mul hv) he
  have hd : Tendsto (fun s : ℝ => (ofReal s)⁻¹ * u s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [h₀, Complex.real_smul] using hu.tendsto_slope_zero_right
  suffices -a = 0 from neg_eq_zero.mp this
  refine tendsto_nhds_unique_of_frequently_eq hv.neg hd ?_
  apply (he.and_eventually hp).mono
  rintro s ⟨hs,hp'⟩
  have hn : (ofReal s) ≠ 0 := ofReal_ne_zero.mpr hp'.ne'
  rw [hs]
  field_simp

end TruthMines.Results.MatchedSpinEnds

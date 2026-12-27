module

public import TruthMines.Results.MatchedSpinEnds.Remainder
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! A second-order curvature error is little-o of inverse radius to the sixth power. -/
@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}

def remainder (f : E → ℂ) (x v : E) (s : ℝ) : ℂ :=
  (s^6)⁻¹ • (f (x + s^3 • v) - (f x + fderiv ℝ f x (s^3 • v)))

lemma remainder_bound (hf : ContDiff ℝ 2 f) (x v : E) (s : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 1, ‖remainder f x v s‖ ≤ ‖secondAt f (x + t • s^3 • v) v‖ := by
  obtain ⟨t, ht, hb⟩ := first_error hf x (s^3 • v)
  refine ⟨t, ht, ?_⟩
  by_cases hs : s = 0
  · simp [remainder, hs]
  have he (y : E) : secondAt f y (s^3 • v) = s^6 • secondAt f y v := by
    simp only [secondAt, map_smul, _root_.smul_apply, smul_smul, ← pow_add]
  rw [he, norm_smul] at hb
  rw [remainder, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero 6 hs))]
  exact hb

lemma remainder_tendsto (hf : ContDiff ℝ 2 f) {x v : ℝ → E} (hx : ContinuousAt x 0)
    (hv : ContinuousAt v 0) (h₀ : x 0 = 0) (hq : quad f (v 0) = 0) :
    Tendsto (fun s => remainder f (x s) (v s) s) (𝓝 0) (𝓝 0) := by
  choose t ht h using fun s => remainder_bound hf (x s) (v s) s
  apply squeeze_zero_norm h
  have hs : Tendsto (fun s => s^3 • v s) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).pow 3).smul hv.tendsto
  have hu : Tendsto (fun s => t s • s^3 • v s) (𝓝 (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s => ‖s^3 • v s‖) (fun s => ?_) ?_
    · rw [norm_smul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (ht s).1]
      exact (ht s).2
    · simpa using hs.norm
  have hh := ((second_continuous hf).tendsto _).comp
    ((hx.tendsto.add hu).prodMk_nhds hv.tendsto)
  simpa [Function.comp_def, secondAt, h₀, show fderiv ℝ (fderiv ℝ f) 0 (v 0) (v 0) = 0 from hq]
    using hh.norm

end TruthMines.Results.MatchedSpinEnds

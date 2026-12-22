module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Action

/-!
# Strong continuity of translations from the orbit kernel

On each translate of the original Hilbert space, continuity in the
strong topology of C controls the norm difference. Isometry gives
continuity on the completed Euclidean space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

open HermitianFlow

namespace Ambient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C : ℝ≥0 → H →L[ℂ] H} [Fact (kernel C).PosSemidef]

theorem continuous_atTime (h : HermitianFlow C) (x : H) :
    Continuous (fun t : ℝ => atTime C t x) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let f := fun t : ℝ => (inner ℂ x (C (nndist t s) x)).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_const.inner
      ((h.continuous x).comp (continuous_id.nndist continuous_const)))
  have hg : Continuous (fun t => (inner ℂ x x).re + (inner ℂ x x).re - 2 * f t) :=
    continuous_const.sub (continuous_const.mul hf)
  have ht := (Real.continuous_sqrt.comp hg).tendsto s
  have he (t : ℝ) :
      Real.sqrt ((inner ℂ x x).re + (inner ℂ x x).re - 2 * f t) =
        dist (atTime C t x) (atTime C s x) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hre (z : ℂ) : RCLike.re z = z.re := rfl
    simp only [gram, nndist_self, h.zero, f, hre]
    congr 1
    ring
  simp only [Function.comp_def, he, dist_self] at ht
  exact ht

theorem continuous_translate (h : HermitianFlow C) (f : Ambient C) :
    Continuous (fun t : ℝ => translate C t f) := by
  let v := fun p : ℝ × H => atTime C p.1 p.2
  have hd : ∀ u : ℝ × H →₀ ℂ,
      Continuous fun t : ℝ => translate C t (Finsupp.linearCombination ℂ v u) := by
    intro u
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, v, translate_atTime]
    refine continuous_finsetSum _ fun p _ => ?_
    have ht : Continuous (fun t : ℝ => t + p.1) := continuous_id.add continuous_const
    exact (continuous_const (y := u p)).smul ((continuous_atTime h p.2).comp ht)
  apply Metric.continuous_iff.mpr
  intro t ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨u, hu⟩ := (total C).dense.exists_dist_lt f he
  let g := Finsupp.linearCombination ℂ v u
  change dist f g < ε/3 at hu
  obtain ⟨δ, hδ, hh⟩ := Metric.continuous_iff.mp (hd u) t _ he
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hm : dist (translate C s g) (translate C t g) < ε/3 := hh s hs
  have h₁ := dist_triangle (translate C s f) (translate C s g) (translate C t f)
  have h₂ := dist_triangle (translate C s g) (translate C t g) (translate C t f)
  rw [(translate C s).dist_map] at h₁
  rw [(translate C t).dist_map, dist_comm g f] at h₂
  linarith only [h₁, h₂, hm, hu]

end Ambient

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

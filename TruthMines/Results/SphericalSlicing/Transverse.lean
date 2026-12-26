module

public import TruthMines.Results.SphericalSlicing.Coordinates
public import TruthMines.Results.SphericalSlicing.Smooth

/-!
# Gaussian distance to the slicing plane
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private theorem remove_axis {x : E} (hx : ‖x‖ = 1) {f : E → ℝ} (hf : Measurable f) :
    (∫ y, f (y - ⟪x,y⟫ • x) ∂γ) = ∫ y, f y ∂stdGaussian (ℝ ∙ x)ᗮ := by
  rw [← split_gaussian hx, integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)]
  simp only [axis_inner hx, add_sub_cancel_left]
  rw [integral_fun_snd (fun y : (ℝ ∙ x)ᗮ => f y)]
  simp

/-- After removing the two axes there are precisely n−1 independent coordinates. -/
theorem transverse {n : ℕ} (hd : Module.finrank ℝ E = n+1) (hn : 1 ≤ n)
    {p : E × E} (hp : Good p) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f ‖away p x‖ ∂γ) = ∫ z : Model (n-1), f ‖z‖ ∂stdGaussian _ := by
  let V := (ℝ ∙ p.1)ᗮ
  let v : V := ⟨p.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp.2.2⟩
  have hv : ‖v‖ = 1 := hp.2.1
  have : Fact (Module.finrank ℝ E = n+1) := ⟨hd⟩
  have hdim : Module.finrank ℝ V = n-1+1 := by
    rw [Nat.sub_add_cancel hn]
    exact Submodule.finrank_orthogonal_span_singleton
      (norm_ne_zero_iff.mp (by rw [hp.1]; norm_num : ‖p.1‖ ≠ 0))
  obtain ⟨J,hJ⟩ := model_split hdim hv
  let F (y : E) := f ‖y - ⟪p.2,y⟫ • p.2‖
  have he (x : E) : f ‖away p x‖ = F (x - ⟪p.1,x⟫ • p.1) := by
    have hh : ⟪p.2,p.1⟫ = 0 := by rw [real_inner_comm, hp.2.2]
    simp only [away, lift, raw_re, raw_im, F, inner_sub_right, real_inner_smul_right,
      hh, mul_zero, sub_zero, real_inner_comm p.1 x, real_inner_comm p.2 x, sub_add_eq_sub_sub]
  simp_rw [he]
  rw [remove_axis hp.1 (f := F) (by unfold F; fun_prop)]
  change (∫ y : V, f ‖y - ⟪v,y⟫ • v‖ ∂stdGaussian _) = _
  rw [← hJ, integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)]
  simp only [axis_inner hv, add_sub_cancel_left, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  rw [integral_fun_snd (fun z : Model (n-1) => f ‖z‖)]
  simp

end TruthMines.SphericalSlicing.Sharp

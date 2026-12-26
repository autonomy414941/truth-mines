module

public import TruthMines.Results.Quantization.Regular

/-!
# Gram invariance of the Gaussian objective and change of dimension
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [FiniteDimensional ℝ F]

theorem embedding (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    Nonempty (E →ₗᵢ[ℝ] F) := by
  classical
  let s := Finset.univ.image (Fin.castLEEmb h)
  let b := OrthonormalBasis.span (stdOrthonormalBasis ℝ F).orthonormal s
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Fintype.card (↥s) := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ (Fin.castLEEmb h).injective, Finset.card_univ]
  let e := (stdOrthonormalBasis ℝ E).equiv b (Fintype.equivOfCardEq hc)
  exact ⟨(Submodule.subtypeₗᵢ _).comp e.toLinearIsometry⟩

private def linearScores (c : ι → E) (x : E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => ⟪c i,x⟫)

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
private theorem scores_cont (c : ι → E) : Continuous (linearScores c) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fun_prop)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq ι] in
private theorem char_scores (c : ι → E) (u : EuclideanSpace ℝ ι) :
    charFun ((stdGaussian E).map (linearScores c)) u =
    Complex.exp (-((‖∑ i, u i • c i‖ : ℝ) : ℂ)^2/2) := by
  rw [← charFun_stdGaussian, charFun_apply, charFun_apply, integral_map
    (scores_cont c).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : ⟪linearScores c x, u⟫ = ⟪x,∑ i, u i • c i⟫ := by
    rw [PiLp.inner_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_right, real_inner_comm (c i) x]
    simp [linearScores, RCLike.inner_apply]
  simp only [he]

omit [DecidableEq ι] in
private theorem value_rep [Nonempty ι] (c : ι → E) :
    value c = ∫ z : EuclideanSpace ℝ ι, peak (fun i => z i - ‖c i‖^2 / 2)
      ∂((stdGaussian E).map (linearScores c)) := by
  rw [integral_map (scores_cont c).aemeasurable (by apply Continuous.aestronglyMeasurable; fun_prop)]
  unfold value
  apply integral_congr_ae
  apply ae_of_all
  intro x
  apply congrArg peak
  ext i
  simp [linearScores, score]

theorem gram_value [Nonempty ι] {c : ι → E} {d : ι → F}
    (h : ∀ i j, ⟪c i,c j⟫ = ⟪d i,d j⟫) : value c = value d := by
  have hn (i : ι) : ‖c i‖^2 = ‖d i‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
  have hm : (stdGaussian E).map (linearScores c) = (stdGaussian F).map (linearScores d) := by
    apply Measure.ext_of_charFun
    ext1 u
    have hu : ‖∑ i, u i • c i‖ = ‖∑ i, u i • d i‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, h]
    rw [char_scores, char_scores, hu]
  rw [value_rep, value_rep, hm]
  simp_rw [hn]

theorem isometry_value [Nonempty ι] (L : E →ₗᵢ[ℝ] F) (c : ι → E) :
    value (fun i => L (c i)) = value c := gram_value (fun _ _ => L.inner_map_map _ _)

end TruthMines.Results.Quantization

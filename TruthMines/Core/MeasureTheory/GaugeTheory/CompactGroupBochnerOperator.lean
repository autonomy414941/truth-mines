module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupPositiveType
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactKernelIntegral
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionAction

/-!
# Positive type and the actual Haar Fourier multipliers

The finite Gram condition is equivalent to positivity of the
integrated right regular representation. The proof identifies its
continuous-vector quadratic form with the Haar product integral and
then uses the actual rowwise Fourier decomposition.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexOrder ComplexConjugate ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

private theorem isPositive_iff_inner_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    T.IsPositive ↔ ∀ v, 0 ≤ ⟪v, T v⟫_ℂ := by
  refine ⟨fun h v => h.inner_nonneg_right v, ?_⟩
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro h v
  have hv := Complex.nonneg_iff.mp (h v)
  refine ⟨Complex.ext rfl ?_, ?_⟩
  · change (0 : ℝ) = (⟪T v, v⟫_ℂ).im
    have hi : (⟪T v, v⟫_ℂ).im = -(⟪v, T v⟫_ℂ).im :=
      inner_im_symm (𝕜 := ℂ) (T v) v
    rw [hi, ← hv.2, neg_zero]
  · rw [inner_re_symm]
    exact hv.1

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular]

private def groupGramKernel (f : C(G, ℂ)) : C(G × G, ℂ) :=
  f.comp ⟨fun p => p.1⁻¹ * p.2, continuous_fst.inv.mul continuous_snd⟩

private theorem inner_rightConvolution_haarToL2 [T2Space G]
    (f F : C(G, ℂ)) :
    ⟪haarToL2 μ F, rightConvolution μ f (haarToL2 μ F)⟫_ℂ =
      kernelQuadratic μ F (groupGramKernel f) := by
  let R : C(G, C(G, ℂ)) :=
    ContinuousMap.curry (F.comp ⟨fun p : G × G => p.2 * p.1, continuous_snd.mul continuous_fst⟩)
  let Z (g : G) := f g • R g
  have hZ : Integrable Z μ :=
    (f.continuous.smul R.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : rightConvolution μ f (haarToL2 μ F) = haarToL2 μ (∫ g, Z g ∂μ) := by
    rw [rightConvolution_apply, ← (haarToL2 μ).integral_comp_comm hZ]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro g
    change f g • rightRegular μ g (haarToL2 μ F) = haarToL2 μ (f g • R g)
    rw [rightRegular_haarToL2, map_smul]
    rfl
  have hJ : Integrable (fun p : G × G => star (F p.1) * groupGramKernel f p * F p.2)
      (μ.prod μ) := by
    have hC : Continuous (fun p : G × G => star (F p.1) * groupGramKernel f p * F p.2) := by
      fun_prop
    exact integrable_continuousKernel_prod ⟨_, hC⟩ μ μ
  rw [hc, ContinuousMap.inner_toLp, kernelQuadratic_apply, integral_prod _ hJ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hx : (∫ g, Z g ∂μ) x = ∫ g, f g * F (x * g) ∂μ :=
    ((ContinuousMap.evalCLM ℂ x).integral_comp_comm hZ).symm
  have hshift : (∫ g, f g * F (x * g) ∂μ) = ∫ y, f (x⁻¹ * y) * F y ∂μ := by
    -- Use a fixed translation; joint product measurability is not needed.
    let H (y : G) := f (x⁻¹ * y) * F y
    have hm : MeasurableEmbedding (fun y => x * y) := (Homeomorph.mulLeft x).measurableEmbedding
    have he : (∫ y, H (x * y) ∂μ) = ∫ y, H y ∂μ := by
      rw [← hm.integral_map, map_mul_left_eq_self]
    simpa only [H, inv_mul_cancel_left] using he
  change (∫ g, Z g ∂μ) x * conj (F x) =
    ∫ y, star (F x) * groupGramKernel f (x,y) * F y ∂μ
  rw [hx, hshift, ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change f (x⁻¹ * y) * F y * conj (F x) = star (F x) * f (x⁻¹ * y) * F y
  rw [Complex.star_def]
  ring

theorem isPositiveType_iff_rightConvolution_isPositive [T2Space G]
    (f : C(G, ℂ)) : IsPositiveType f ↔ (rightConvolution μ f).IsPositive := by
  let inst : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) univ isCompact_univ (by simp)
  rw [isPositive_iff_inner_right]
  constructor
  · intro h v
    let S : Set (HaarL2 μ) := {w | 0 ≤ ⟪w, rightConvolution μ f w⟫_ℂ}
    have hS : IsClosed S := isClosed_complexNonneg.preimage
      (continuous_id.inner (rightConvolution μ f).continuous)
    have hsub : Set.range (haarToL2 μ) ⊆ S := by
      rintro _ ⟨F,rfl⟩
      change 0 ≤ ⟪haarToL2 μ F, rightConvolution μ f (haarToL2 μ F)⟫_ℂ
      rw [inner_rightConvolution_haarToL2]
      exact kernelQuadratic_nonneg_of_gram μ (groupGramKernel f) h F
    have hDense : DenseRange (haarToL2 μ) :=
      ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ (by norm_num)
    have hv := closure_mono hsub (hDense v)
    rw [hS.closure_eq] at hv
    exact hv
  · intro h n xs
    exact gram_posSemidef_of_kernelQuadratic μ (groupGramKernel f) (fun F => by
      rw [← inner_rightConvolution_haarToL2]
      exact h _) n xs

omit [μ.IsMulRightInvariant] [μ.WeaklyRegular] in
private theorem isPositive_fourierBlocksRepresentation_iff
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) (A : CompactDualLinf G) :
    (fourierBlocksRepresentation μ h A).IsPositive ↔ ∀ a, (A a).IsPositive := by
  simp only [isPositive_iff_inner_right]
  constructor
  · intro hp a v
    let r : HaarFourierRow G := ⟨a, ⟨0, Nat.zero_lt_succ _⟩⟩
    have hv := hp (haarFourierEmbed μ r v)
    rw [fourierBlocksRepresentation_apply_row, (haarFourierEmbed μ r).inner_map_map] at hv
    exact hv
  · intro hp v
    let U := h.linearIsometryEquiv v
    let V := blockOperator (repeatFourierBlocks A) U
    change 0 ≤ ⟪v, h.linearIsometryEquiv.symm V⟫_ℂ
    rw [← h.linearIsometryEquiv.inner_map_map v _, LinearIsometryEquiv.apply_symm_apply]
    change 0 ≤ ⟪U, V⟫_ℂ
    have hs := lp.hasSum_inner (𝕜 := ℂ) U V
    have hh (r : HaarFourierRow G) : 0 ≤ ⟪U r, V r⟫_ℂ := by
      change 0 ≤ ⟪U r, A r.1 (U r)⟫_ℂ
      exact hp r.1 _
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [← (Complex.hasSum_re hs).tsum_eq]
      exact tsum_nonneg (fun r => (Complex.nonneg_iff.mp (hh r)).1)
    · rw [← (Complex.hasSum_im hs).tsum_eq]
      have hz (r : HaarFourierRow G) : (⟪U r, V r⟫_ℂ).im = 0 :=
        (Complex.nonneg_iff.mp (hh r)).2.symm
      simp only [hz, tsum_zero]

/-- The finite Gram test sees positivity in every irreducible block
whenever the row decomposition is complete, without metrizability. -/
theorem isPositiveType_iff_fourierIrrepBlock_isPositive_of_hilbertSum [T2Space G]
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) (f : C(G, ℂ)) :
    IsPositiveType f ↔ ∀ a, (fourierIrrepBlock μ f a).IsPositive := by
  rw [isPositiveType_iff_rightConvolution_isPositive μ,
    rightConvolution_eq_fourierBlocksRepresentation μ h]
  exact isPositive_fourierBlocksRepresentation_iff μ h _

omit [μ.WeaklyRegular] in
/-- Compact matrix-group Bochner positivity, with the actual Haar Fourier
blocks: Gram positivity is equivalent to positivity of every block. -/
theorem isPositiveType_iff_fourierIrrepBlock_isPositive {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ)
    (f : C(G, ℂ)) :
    IsPositiveType f ↔ ∀ a, (fourierIrrepBlock μ f a).IsPositive := by
  let coords (g : G) : I → I → ℂ := fun i j => (ρ g).1 i j
  have hc : Continuous coords :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_subtype_val.comp hρ).matrix_elem i j
  have hi : Function.Injective coords := by
    intro x y hxy
    apply hfaithful (Subtype.ext ?_)
    ext i j
    exact congrFun (congrFun hxy i) j
  let emb : Topology.IsEmbedding coords := (hc.isClosedEmbedding hi).isEmbedding
  let instT₂ : T2Space G := emb.t2Space
  let instPM : TopologicalSpace.PseudoMetrizableSpace G := emb.isInducing.pseudoMetrizableSpace
  let instμ : μ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  let h := isHilbertSum_haarFourier μ ρ hρ hfaithful
  exact isPositiveType_iff_fourierIrrepBlock_isPositive_of_hilbertSum μ h f

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

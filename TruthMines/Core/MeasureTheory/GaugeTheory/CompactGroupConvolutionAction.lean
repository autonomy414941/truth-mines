module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionSymbol

/-!
# Right convolution acts by its Fourier matrices

The translation formula is first proved on each row, then integrated
as a vector-valued integral. The Hilbert sum extends that calculation
to the genuine operator on every Haar-`L²` class.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem rightTranslate_normalizedCoefficient (a : IrrepClass G)
    (i j : Fin a.dimension) (g : G) :
    rightTranslate g (normalizedCoefficient a i j) =
      ∑ k, (a.representative.matrices g).1 k j • normalizedCoefficient a i k := by
  ext x
  simp only [rightTranslate, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    normalizedCoefficient_apply, map_mul, Submonoid.coe_mul, Matrix.mul_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Measure.IsMulRightInvariant μ] in
private theorem haarFourierEmbed_basisFun (r : HaarFourierRow G) (j : Fin r.1.dimension) :
    haarFourierEmbed μ r (EuclideanSpace.basisFun (Fin r.1.dimension) ℂ j) =
      haarFourierAtom μ ⟨r.1,r.2,j⟩ := by
  rw [haarFourierEmbed_apply]
  simp [EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']

theorem rightRegular_haarFourierEmbed (r : HaarFourierRow G) (g : G) (x : HaarFourierRowSpace r) :
    rightRegular μ g (haarFourierEmbed μ r x) = haarFourierEmbed μ r (irrepActionCLM r.1 g x) := by
  let L := (rightRegular μ g).toLinearMap.comp (haarFourierEmbed μ r).toLinearMap
  let M := (haarFourierEmbed μ r).toLinearMap.comp (irrepActionCLM r.1 g).toLinearMap
  have he : L = M := by
    apply (EuclideanSpace.basisFun (Fin r.1.dimension) ℂ).toBasis.ext
    intro j
    change rightRegular μ g
      (haarFourierEmbed μ r (EuclideanSpace.basisFun (Fin r.1.dimension) ℂ j)) =
      haarFourierEmbed μ r (irrepActionCLM r.1 g (EuclideanSpace.basisFun (Fin r.1.dimension) ℂ j))
    rw [haarFourierEmbed_basisFun]
    change rightRegular μ g (haarToL2 μ (normalizedCoefficient r.1 r.2 j)) = _
    rw [rightRegular_haarToL2, rightTranslate_normalizedCoefficient, map_sum, haarFourierEmbed_apply]
    simp only [map_smul, haarFourierAtom, irrepActionCLM_apply_coordinates]
    simp [EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']
  exact congrArg (fun f : HaarFourierRowSpace r →ₗ[ℂ] HaarL2 μ => f x) he

variable [μ.WeaklyRegular]

theorem rightConvolution_haarFourierEmbed (f : C(G, ℂ)) (r : HaarFourierRow G)
    (v : HaarFourierRowSpace r) :
    rightConvolution μ f (haarFourierEmbed μ r v) =
      haarFourierEmbed μ r (fourierIrrepBlock μ f r.1 v) := by
  let L := (haarFourierEmbed μ r).toContinuousLinearMap
  rw [rightConvolution_apply, fourierIrrepBlock_apply]
  change _ = L (∫ g, f g • irrepActionCLM r.1 g v ∂μ)
  rw [← L.integral_comp_comm (integrable_fourierIrrep_apply μ f r.1 v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f g • rightRegular μ g (haarFourierEmbed μ r v) =
    L (f g • irrepActionCLM r.1 g v)
  rw [rightRegular_haarFourierEmbed, map_smul]
  rfl

/-- The actual right regular integral acts by the computed Fourier block
on each copy of the corresponding irreducible space. -/
theorem rightConvolution_eq_fourierBlocksRepresentation
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) (f : C(G, ℂ)) :
    rightConvolution μ f = fourierBlocksRepresentation μ h (compactGroupFourierSymbol μ f) := by
  apply ContinuousLinearMap.ext
  intro v
  have hs : HasSum (fun r => haarFourierEmbed μ r (h.linearIsometryEquiv v r)) v := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      h.hasSum_linearIsometryEquiv_symm (h.linearIsometryEquiv v)
  have h₁ := hs.map (rightConvolution μ f).toLinearMap.toAddMonoidHom
    (rightConvolution μ f).continuous
  have h₂ := hs.map
    (fourierBlocksRepresentation μ h (compactGroupFourierSymbol μ f)).toLinearMap.toAddMonoidHom
    (fourierBlocksRepresentation μ h (compactGroupFourierSymbol μ f)).continuous
  calc
    _ = ∑' r, rightConvolution μ f (haarFourierEmbed μ r (h.linearIsometryEquiv v r)) :=
      h₁.tsum_eq.symm
    _ = ∑' r, fourierBlocksRepresentation μ h (compactGroupFourierSymbol μ f)
        (haarFourierEmbed μ r (h.linearIsometryEquiv v r)) := by
      apply tsum_congr
      intro r
      exact (rightConvolution_haarFourierEmbed μ f r _).trans (by
        rw [fourierBlocksRepresentation_apply_row, compactGroupFourierSymbol_apply])
    _ = _ := h₂.tsum_eq

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

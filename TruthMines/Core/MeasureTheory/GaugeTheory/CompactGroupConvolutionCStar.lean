module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactFourierC0
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarFourierBasis
import TruthMines.Core.OperatorTheory.Resolvent

/-!
# Fourier decomposition of the reduced group C*-algebra

The finite-dimensional blocks are all inequivalent irreducible unitary
representations. The norm closure is in the actual bounded operators on
normalized Haar L², using the integrated right regular representation.
The concrete convolution identification for compact groups admitting a
faithful unitary matrix model is in `CompactGroupConvolutionCompleteness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G]

abbrev IrrepCarrier (a : IrrepClass G) := EuclideanSpace ℂ (Fin a.dimension)

abbrev CompactDualC0 (G : Type*) [Group G] [TopologicalSpace G] :=
  c0Blocks (IrrepCarrier (G := G))

abbrev CompactDualLinf (G : Type*) [Group G] [TopologicalSpace G] :=
  BoundedBlocks (IrrepCarrier (G := G))

def repeatFourierBlocks :
    CompactDualLinf G →⋆ₙₐ[ℂ] BoundedBlocks (HaarFourierRowSpace (G := G)) where
  toFun A := ⟨fun r => A r.1, memℓp_infty_iff.mpr ((lp.memℓp A).bddAbove.mono (by
    rintro _ ⟨r,rfl⟩
    exact ⟨r.1,rfl⟩))⟩
  map_zero' := lp.ext (funext fun _ => rfl)
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)
  map_mul' _ _ := lp.ext (funext fun _ => rfl)
  map_star' _ := lp.ext (funext fun _ => rfl)

@[simp] theorem repeatFourierBlocks_apply (A : CompactDualLinf G) (r : HaarFourierRow G) :
    repeatFourierBlocks A r = A r.1 :=
  rfl

@[simp] theorem norm_repeatFourierBlocks (A : CompactDualLinf G) :
    ‖repeatFourierBlocks A‖ = ‖A‖ := by
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (norm_nonneg A) (fun r =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero A r.1)
  · apply lp.norm_le_of_forall_le (norm_nonneg (repeatFourierBlocks A))
    intro a
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (repeatFourierBlocks A)
      ⟨a, ⟨0, Nat.zero_lt_succ _⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

def fourierBlocksRepresentation (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) :
    CompactDualLinf G →⋆ₙₐ[ℂ] (HaarL2 μ →L[ℂ] HaarL2 μ) :=
  h.linearIsometryEquiv.symm.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp
    (blockOperatorHom.comp repeatFourierBlocks)

theorem fourierBlocksRepresentation_apply_row
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    (A : CompactDualLinf G) (r : HaarFourierRow G) (v : HaarFourierRowSpace r) :
    fourierBlocksRepresentation μ h A (haarFourierEmbed μ r v) =
      haarFourierEmbed μ r (A r.1 v) := by
  classical
  have hv : h.linearIsometryEquiv (haarFourierEmbed μ r v) =
      lp.single 2 r v := by
    apply h.linearIsometryEquiv.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, h.linearIsometryEquiv_symm_apply_single]
  change h.linearIsometryEquiv.symm (blockOperator (repeatFourierBlocks A)
    (h.linearIsometryEquiv (haarFourierEmbed μ r v))) = _
  rw [hv, blockOperator_single, h.linearIsometryEquiv_symm_apply_single, repeatFourierBlocks_apply]

@[simp] theorem norm_fourierBlocksRepresentation
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) (A : CompactDualLinf G) :
    ‖fourierBlocksRepresentation μ h A‖ = ‖A‖ := by
  let U := h.linearIsometryEquiv.symm
  let T := blockOperator (repeatFourierBlocks A)
  change ‖U.conjStarAlgEquiv T‖ = ‖A‖
  have he : U.conjStarAlgEquiv T = TruthMines.Core.conjIsometry U T := by
    apply ContinuousLinearMap.ext
    intro v
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, TruthMines.Core.conjIsometry_apply]
  rw [he, TruthMines.Core.norm_conjIsometry]
  exact (norm_blockOperator _).trans (norm_repeatFourierBlocks A)

theorem isometry_fourierBlocksRepresentation
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) :
    Isometry (fourierBlocksRepresentation μ h) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_fourierBlocksRepresentation μ h)

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionMatrixUnit

/-!
# The c₀ Fourier decomposition of compact-group convolution

Finite matrix blocks of the integrated regular representation are exact
continuous kernels. Uniform approximation and the operator norm identify
their entire closure with the c₀ direct sum.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G]

private abbrev singleBlock [DecidableEq (IrrepClass G)] (a : IrrepClass G)
    (X : IrrepCarrier a →L[ℂ] IrrepCarrier a) : CompactDualLinf G :=
  lp.single (E := fun b : IrrepClass G => IrrepCarrier b →L[ℂ] IrrepCarrier b) ∞ a X

private theorem singleBlock_self [DecidableEq (IrrepClass G)] (a : IrrepClass G)
    (X : IrrepCarrier a →L[ℂ] IrrepCarrier a) : singleBlock a X a = X :=
  lp.single_apply_self (E := fun b : IrrepClass G => IrrepCarrier b →L[ℂ] IrrepCarrier b) ∞ a X

private theorem singleBlock_ne [DecidableEq (IrrepClass G)] (a : IrrepClass G)
    (X : IrrepCarrier a →L[ℂ] IrrepCarrier a) {b : IrrepClass G} (h : b ≠ a) :
    singleBlock a X b = 0 :=
  lp.single_apply_ne (E := fun b : IrrepClass G => IrrepCarrier b →L[ℂ] IrrepCarrier b) ∞ a X h

private theorem singleBlock_finite [DecidableEq (IrrepClass G)] (a : IrrepClass G)
    (X : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    singleBlock a X ∈ finitelySupportedBlocks (IrrepCarrier (G := G)) :=
  (Set.finite_singleton a).subset (fun b hb => by
    by_contra he
    have hn : b ≠ a := he
    exact hb (singleBlock_ne a X hn))

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular]

private theorem convolution_scaledStarCoefficient
    [DecidableEq (IrrepClass G)]
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    (a : IrrepClass G) (i j : Fin a.dimension) :
    rightConvolution μ (scaledStarCoefficient a i j) =
      fourierBlocksRepresentation μ h (singleBlock a (irrepMatrixUnit a i j)) := by
  rw [rightConvolution_eq_fourierBlocksRepresentation μ h,
    compactGroupFourierSymbol_scaledStarCoefficient]

private theorem singleOp_mem_convolutionRange [DecidableEq (IrrepClass G)]
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    (a : IrrepClass G) (X : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    fourierBlocksRepresentation μ h (singleBlock a X) ∈
      LinearMap.range (rightConvolutionₗ μ) := by
  let F : CompactDualLinf G →ₗ[ℂ] (HaarL2 μ →L[ℂ] HaarL2 μ) :=
    { toFun := fourierBlocksRepresentation μ h
      map_add' := map_add _
      map_smul' := map_smul _ }
  let L := F.comp (lp.lsingle (𝕜 := ℂ)
    (E := fun b : IrrepClass G => IrrepCarrier b →L[ℂ] IrrepCarrier b) ∞ a)
  change L X ∈ LinearMap.range (rightConvolutionₗ μ)
  rw [← irrepMatrixUnit_expansion a X, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  exact ⟨scaledStarCoefficient a i j, convolution_scaledStarCoefficient μ h a i j⟩

private theorem finiteOp_mem_convolutionRange
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    (A : CompactDualLinf G) (hA : A ∈ finitelySupportedBlocks (IrrepCarrier (G := G))) :
    fourierBlocksRepresentation μ h A ∈ Set.range (rightConvolution μ) := by
  classical
  change {b | A b ≠ 0}.Finite at hA
  let s := hA.toFinset
  have he : A = ∑ a ∈ s, singleBlock a (A a) := by
    apply lp.ext
    funext b
    simp only [lp.coeFn_sum, Finset.sum_apply]
    by_cases hb : b ∈ s
    · rw [Finset.sum_eq_single b]
      · exact (singleBlock_self b (A b)).symm
      · intro a _ ha
        exact singleBlock_ne a (A a) (Ne.symm ha)
      · exact fun hn => (hn hb).elim
    · have hzero : A b = 0 := by
        by_contra hc
        exact hb (hA.mem_toFinset.mpr hc)
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      have hn : b ≠ a := by
        intro hba
        subst b
        exact hb ha
      exact singleBlock_ne a (A a) hn
  change fourierBlocksRepresentation μ h A ∈ LinearMap.range (rightConvolutionₗ μ)
  rw [he, map_sum]
  apply Submodule.sum_mem
  intro a _
  exact singleOp_mem_convolutionRange μ h a (A a)

private abbrev fourierC0Range
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) :=
  NonUnitalStarSubalgebra.map (fourierBlocksRepresentation μ h) (CompactDualC0 G)

private abbrev preimageC0
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) : Submodule ℂ C(G, ℂ) :=
  (fourierC0Range μ h).toNonUnitalSubalgebra.toSubmodule.comap (rightConvolutionₗ μ)

private theorem scaledStar_mem_preimageC0
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    (a : IrrepClass G) (i j : Fin a.dimension) :
    scaledStarCoefficient a i j ∈ preimageC0 μ h := by
  classical
  change rightConvolution μ (scaledStarCoefficient a i j) ∈ fourierC0Range μ h
  let X := singleBlock a (irrepMatrixUnit a i j)
  have hX : X ∈ (CompactDualC0 G) := by
    change X ∈ closure (finitelySupportedBlocks (IrrepCarrier (G := G)) : Set (CompactDualLinf G))
    exact subset_closure (singleBlock_finite a _)
  exact ⟨X, hX, (convolution_scaledStarCoefficient μ h a i j).symm⟩

private theorem star_irrepSpan_mem_preimageC0
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    {f : C(G, ℂ)} (hf : f ∈ irrepCoefficientSpan) : star f ∈ preimageC0 μ h := by
  let S := preimageC0 μ h
  change star f ∈ S
  refine Submodule.span_induction (p := fun f _ => star f ∈ S) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨a,i,j⟩,rfl⟩
    change star (normalizedCoefficient a i j) ∈ S
    have hm := S.smul_mem (irrepCoefficientScale a)⁻¹ (scaledStar_mem_preimageC0 μ h a i j)
    simpa only [scaledStarCoefficient, smul_smul,
      inv_mul_cancel₀ (irrepCoefficientScale_ne_zero a), one_smul] using hm
  · simpa only [star_zero] using S.zero_mem
  · intro x y _ _ hx hy
    rw [star_add]
    exact S.add_mem hx hy
  · intro c x _ hx
    rw [star_smul]
    exact S.smul_mem _ hx

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private theorem isClosed_fourierC0Range
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) :
    IsClosed (fourierC0Range μ h : Set (HaarL2 μ →L[ℂ] HaarL2 μ)) := by
  have hi := isometry_fourierBlocksRepresentation μ h
  change IsClosed (fourierBlocksRepresentation μ h ''
    closure (finitelySupportedBlocks (IrrepCarrier (G := G)) : Set (CompactDualLinf G)))
  exact hi.isClosedEmbedding.isClosedMap _ isClosed_closure

private theorem allKernels_mem_fourierC0Range
    (hd : Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ)))
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) (f : C(G, ℂ)) :
    rightConvolution μ f ∈ fourierC0Range μ h := by
  let C : C(G, ℂ) →L[ℂ] (HaarL2 μ →L[ℂ] HaarL2 μ) :=
    (rightConvolutionₗ μ).mkContinuous 1 (fun g => by
      simpa only [one_mul, rightConvolutionₗ_apply] using norm_rightConvolution_le μ g)
  have hClosed : IsClosed (preimageC0 μ h : Set C(G, ℂ)) :=
    (isClosed_fourierC0Range μ h).preimage C.continuous
  have hsub : (irrepCoefficientSpan (G := G)) ≤ preimageC0 μ h := fun g hg => by
    simpa only [star_star] using star_irrepSpan_mem_preimageC0 μ h (star_mem_irrepCoefficientSpan hg)
  have hDense : Dense (preimageC0 μ h : Set C(G, ℂ)) :=
    hd.mono hsub
  have hf := hDense f
  rwa [hClosed.closure_eq] at hf

private theorem fourierConvImage_eq_closure_of_dense
    (hd : Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ)))
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) :
    fourierBlocksRepresentation μ h '' (CompactDualC0 G : Set (CompactDualLinf G)) =
      closure (Set.range (rightConvolution μ)) := by
  let F := fourierBlocksRepresentation μ h
  have hi : Isometry F := isometry_fourierBlocksRepresentation μ h
  apply le_antisymm
  · change F '' closure (finitelySupportedBlocks (IrrepCarrier (G := G)) :
      Set (CompactDualLinf G)) ⊆ _
    rw [← hi.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous hi.continuous]
    apply closure_mono
    rintro _ ⟨A,hA,rfl⟩
    exact finiteOp_mem_convolutionRange μ h A hA
  · change closure (Set.range (rightConvolution μ)) ⊆
      (fourierC0Range μ h : Set (HaarL2 μ →L[ℂ] HaarL2 μ))
    apply closure_minimal _ (isClosed_fourierC0Range μ h)
    rintro _ ⟨f,rfl⟩
    exact allKernels_mem_fourierC0Range μ hd h f

/-- The c₀ matrix fields give exactly the operator-norm closure of
convolution by continuous kernels. -/
theorem fourierConvImage_eq_closure {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ)
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) :
    fourierBlocksRepresentation μ h '' (CompactDualC0 G : Set (CompactDualLinf G)) =
      closure (Set.range (rightConvolution μ)) :=
  fourierConvImage_eq_closure_of_dense μ (dense_irrepCoefficientSpan ρ hρ hfaithful) h

private theorem fourierSymbol_mem_c0_of_dense
    (hd : Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ)))
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ)) (f : C(G, ℂ)) :
    compactGroupFourierSymbol μ f ∈ CompactDualC0 G := by
  have hmem : rightConvolution μ f ∈ fourierC0Range μ h :=
    allKernels_mem_fourierC0Range μ hd h f
  obtain ⟨A, hA, hAf⟩ := hmem
  have he : A = compactGroupFourierSymbol μ f :=
    (isometry_fourierBlocksRepresentation μ h).injective
      (hAf.trans (rightConvolution_eq_fourierBlocksRepresentation μ h f))
  rwa [he] at hA

/-- The Fourier matrices of a continuous function vanish at infinity
in operator norm, in the compact matrix-group scope. -/
theorem compactGroupFourierVanishing {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ)
    (f : C(G, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    {a | ε ≤ ‖compactGroupFourierSymbol μ f a‖}.Finite := by
  let h := isHilbertSum_haarFourier μ ρ hρ hfaithful
  exact (mem_c0Blocks_iff _).1
    (fourierSymbol_mem_c0_of_dense μ (dense_irrepCoefficientSpan ρ hρ hfaithful) h f) ε hε

/-- In the compact matrix-group scope, the actual Fourier multiplier map
is isometric, intertwines continuous convolution kernels with their
computed Fourier symbols, and carries the c₀ direct sum onto the
operator-norm closure of the integrated continuous kernels.
Its action on each labelled row is `fourierBlocksRepresentation_apply_row`. -/
def CompactGroupConvolutionC0Target : Prop :=
  (∃ (n : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ),
      Continuous ρ ∧ Function.Injective ρ) →
    ∃ h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ),
      Isometry (fourierBlocksRepresentation μ h) ∧
      (∀ f : C(G, ℂ),
        fourierBlocksRepresentation μ h (compactGroupFourierSymbol μ f) = rightConvolution μ f) ∧
      fourierBlocksRepresentation μ h '' (CompactDualC0 G : Set (CompactDualLinf G)) =
        closure (Set.range (rightConvolution μ))

/-- The concrete reduced compact-group convolution algebra is the c₀
direct sum of its Fourier matrix blocks, in the compact matrix-group scope. -/
theorem compactGroupConvolutionC0 : CompactGroupConvolutionC0Target μ := by
  rintro ⟨n,ρ,hρ,hfaithful⟩
  let h := isHilbertSum_haarFourier μ ρ hρ hfaithful
  exact ⟨h, isometry_fourierBlocksRepresentation μ h,
    fun f => (rightConvolution_eq_fourierBlocksRepresentation μ h f).symm,
    fourierConvImage_eq_closure μ ρ hρ hfaithful h⟩

/-- For a compact Hausdorff group equipped with a weakly regular,
bi-invariant Borel probability Haar measure, the concrete reduced group
C*-algebra is the c₀ direct sum of its irreducible Fourier matrices.
No faithful finite-dimensional model is assumed. The continuous-kernel
symbols intertwine with Haar convolution and vanish in operator norm
at infinity. -/
theorem compactHausdorffGroupConvolutionC0 [T2Space G] :
    ∃ h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ),
      Isometry (fourierBlocksRepresentation μ h) ∧
      (∀ f : C(G, ℂ),
        fourierBlocksRepresentation μ h (compactGroupFourierSymbol μ f) = rightConvolution μ f) ∧
      (∀ f : C(G, ℂ), compactGroupFourierSymbol μ f ∈ CompactDualC0 G) ∧
      fourierBlocksRepresentation μ h '' (CompactDualC0 G : Set (CompactDualLinf G)) =
        closure (Set.range (rightConvolution μ)) := by
  have hd := dense_irrepCoefficientSpan_compactHausdorff μ
  let h := isHilbertSum_haarFourier_of_dense μ hd
  exact ⟨h, isometry_fourierBlocksRepresentation μ h,
    fun f => (rightConvolution_eq_fourierBlocksRepresentation μ h f).symm,
    fourierSymbol_mem_c0_of_dense μ hd h, fourierConvImage_eq_closure_of_dense μ hd h⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

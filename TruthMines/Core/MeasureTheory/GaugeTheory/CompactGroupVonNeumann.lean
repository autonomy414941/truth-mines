module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupBochnerTerms
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionAction
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# The group von Neumann algebra of a compact group

On the actual Haar space, the bicommutant of the right translations is
the isometric image of the bounded irreducible Fourier blocks. The
same block acts on every multiplicity row. Single-block convolutions
localize an operator commuting with translations, and the matrix units
between multiplicity rows recover a unique block from a bicommutant
element. The result uses the Mathlib concrete von Neumann algebra on
this Hilbert space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular]

local notation "Op" => (HaarL2 μ →L[ℂ] HaarL2 μ)

private abbrev rightTranslationOp (g : G) : Op :=
  (rightRegular μ g).toContinuousLinearMap

/-- The actual right Haar translation operators, not their integrated span. -/
def rightTranslationSet : Set Op :=
  Set.range (fun g : G => (rightRegular μ g).toContinuousLinearMap)

variable (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private def rowRead (r : HaarFourierRow G) : HaarL2 μ →L[ℂ] HaarFourierRowSpace r :=
  (lp.evalCLM ℂ (HaarFourierRowSpace (G := G)) 2 r).comp
    h.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private theorem rowRead_norm_le (r : HaarFourierRow G) (x : HaarL2 μ) :
    ‖rowRead μ h r x‖ ≤ ‖x‖ := by
  change ‖h.linearIsometryEquiv x r‖ ≤ ‖x‖
  exact (lp.norm_apply_le_norm (by norm_num) (h.linearIsometryEquiv x) r).trans_eq
    (h.linearIsometryEquiv.norm_map x)

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private theorem rowRead_on_self (r : HaarFourierRow G) (x : HaarFourierRowSpace r) :
    rowRead μ h r (haarFourierEmbed μ r x) = x := by
  classical
  change h.linearIsometryEquiv (haarFourierEmbed μ r x) r = x
  rw [haarFourierCoordinates_embed μ h, lp.single_apply_self]

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private theorem rowRead_on_ne {r s : HaarFourierRow G} (hrs : r ≠ s) (x : HaarFourierRowSpace s) :
    rowRead μ h r (haarFourierEmbed μ s x) = 0 := by
  classical
  change h.linearIsometryEquiv (haarFourierEmbed μ s x) r = 0
  rw [haarFourierCoordinates_embed μ h, lp.single_apply_ne 2 s x hrs]

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private def rowTransfer (a : IrrepClass G) (i j : Fin a.dimension) : Op :=
  (haarFourierEmbed μ ⟨a,i⟩).toContinuousLinearMap.comp (rowRead μ h ⟨a,j⟩)

omit [μ.WeaklyRegular] in
private theorem rowTransfer_commutes (a : IrrepClass G) (i j : Fin a.dimension) :
    rowTransfer μ h a i j ∈ Set.centralizer (rightTranslationSet μ) := by
  rintro _ ⟨g,rfl⟩
  apply haarFourierRows_ext μ h
  intro r v
  by_cases hr : r = (⟨a,j⟩ : HaarFourierRow G)
  · subst r
    simp only [mul_apply_eq_comp, rowTransfer, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, rowRead_on_self, rightRegular_haarFourierEmbed]
  · have hr' : (⟨a,j⟩ : HaarFourierRow G) ≠ r := Ne.symm hr
    simp only [mul_apply_eq_comp, rowTransfer, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, rightRegular_haarFourierEmbed,
      rowRead_on_ne μ h hr', map_zero]

private def firstRow (a : IrrepClass G) : Fin a.dimension := ⟨0, Nat.zero_lt_succ _⟩

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private def recoverBlock (T : Op) (a : IrrepClass G) : IrrepCarrier a →L[ℂ] IrrepCarrier a :=
  (rowRead μ h ⟨a, firstRow a⟩).comp
    (T.comp (haarFourierEmbed μ ⟨a, firstRow a⟩).toContinuousLinearMap)

omit [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] in
private def recoverBlocks (T : Op) : CompactDualLinf G := by
  refine ⟨recoverBlock μ h T, memℓp_infty_iff.mpr ⟨‖T‖, ?_⟩⟩
  rintro _ ⟨a,rfl⟩
  apply (recoverBlock μ h T a).opNorm_le_bound (norm_nonneg _)
  intro v
  let e := haarFourierEmbed μ (⟨a, firstRow a⟩ : HaarFourierRow G)
  change ‖rowRead μ h ⟨a, firstRow a⟩ (T (e v))‖ ≤ ‖T‖ * ‖v‖
  calc
    _ ≤ ‖T (e v)‖ := rowRead_norm_le μ h _ _
    _ ≤ ‖T‖ * ‖e v‖ := T.le_opNorm _
    _ = _ := by rw [e.norm_map]

omit [μ.WeaklyRegular] in
private theorem mem_range_of_mem_rightTranslationBicommutant {T : Op}
    (hT : T ∈ Set.centralizer (Set.centralizer (rightTranslationSet μ))) :
    T ∈ Set.range (fourierBlocksRepresentation μ h) := by
  refine ⟨recoverBlocks μ h T, ?_⟩
  apply haarFourierRows_ext μ h
  rintro ⟨a,i⟩ v
  rw [fourierBlocksRepresentation_apply_row]
  let S := rowTransfer μ h a i (firstRow a)
  have he := hT S (rowTransfer_commutes μ h a i (firstRow a))
  have hx := congrArg (fun L : Op => L (haarFourierEmbed μ ⟨a, firstRow a⟩ v)) he
  change haarFourierEmbed μ ⟨a,i⟩ (recoverBlock μ h T a v) =
    T (haarFourierEmbed μ ⟨a,i⟩ v)
  simpa only [mul_apply_eq_comp, S, rowTransfer, recoverBlock,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    rowRead_on_self] using hx

omit [Measure.IsMulLeftInvariant μ] in
private theorem rightConvolution_commutes {S : Op}
    (hS : S ∈ Set.centralizer (rightTranslationSet μ)) (f : C(G, ℂ)) :
    rightConvolution μ f * S = S * rightConvolution μ f := by
  apply ContinuousLinearMap.ext
  intro x
  change rightConvolution μ f (S x) = S (rightConvolution μ f x)
  rw [rightConvolution_apply, rightConvolution_apply]
  have hi : Integrable (fun g : G => f g • rightRegular μ g x) μ :=
    (f.continuous.smul (continuous_rightRegular μ x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← S.integral_comp_comm hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun g => ?_)
  change f g • rightRegular μ g (S x) = S (f g • rightRegular μ g x)
  rw [map_smul]
  exact congrArg (fun u => f g • u)
    (congrArg (fun L : Op => L x) (hS (rightTranslationOp μ g) ⟨g,rfl⟩))

private abbrev monoBlock [DecidableEq (IrrepClass G)]
    (a : IrrepClass G) (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) : CompactDualLinf G :=
  lp.single (E := fun b : IrrepClass G => IrrepCarrier b →L[ℂ] IrrepCarrier b) ∞ a A

private theorem rightConvolution_inverseFourierBlock [DecidableEq (IrrepClass G)]
    (a : IrrepClass G) (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    rightConvolution μ (inverseFourierBlock a A) =
      fourierBlocksRepresentation μ h (monoBlock a A) := by
  rw [rightConvolution_eq_fourierBlocksRepresentation μ h]
  congr 1
  apply lp.ext
  funext b
  rw [compactGroupFourierSymbol_apply]
  by_cases he : b = a
  · subst b
    rw [lp.single_apply_self]
    exact fourierIrrepBlockCLM_inverseFourierBlock_self μ a A
  · rw [lp.single_apply_ne (E := fun b : IrrepClass G => IrrepCarrier b →L[ℂ] IrrepCarrier b) ∞ a A he]
    exact fourierIrrepBlockCLM_inverseFourierBlock_ne μ he A

private theorem mem_rightTranslationBicommutant_of_range (A : CompactDualLinf G) :
    fourierBlocksRepresentation μ h A ∈ Set.centralizer (Set.centralizer (rightTranslationSet μ)) := by
  intro S hS
  apply haarFourierRows_ext μ h
  intro r v
  classical
  let F := fourierBlocksRepresentation μ h
  let x := haarFourierEmbed μ r v
  let B := monoBlock r.1 (1 : IrrepCarrier r.1 →L[ℂ] IrrepCarrier r.1)
  let C := monoBlock r.1 (A r.1)
  have hABC : A * B = C := by
    apply lp.ext
    funext b
    change A b * B b = C b
    by_cases hba : b = r.1
    · subst b
      change A r.1 * (monoBlock r.1 1) r.1 = (monoBlock r.1 (A r.1)) r.1
      rw [lp.single_apply_self, lp.single_apply_self, mul_one]
    · change A b * (monoBlock r.1 1) b = (monoBlock r.1 (A r.1)) b
      rw [lp.single_apply_ne _ _ _ hba, lp.single_apply_ne _ _ _ hba, mul_zero]
  have hB : F B * S = S * F B := by
    rw [← rightConvolution_inverseFourierBlock μ h]
    exact rightConvolution_commutes μ hS _
  have hC : F C * S = S * F C := by
    rw [← rightConvolution_inverseFourierBlock μ h]
    exact rightConvolution_commutes μ hS _
  -- The one-block identity fixes x, and also S x because it commutes with S.
  -- This localization avoids a norm-limit argument for the bounded family A.
  have hx : F B x = x := by
    change fourierBlocksRepresentation μ h B (haarFourierEmbed μ r v) = _
    rw [fourierBlocksRepresentation_apply_row]
    simp [B, x]
  have hy : F B (S x) = S x := by
    simpa only [mul_apply_eq_comp, hx] using congrArg (fun L : Op => L x) hB
  have hFC : F A * F B = F C := by rw [← map_mul, hABC]
  have key (y : HaarL2 μ) (hh : F B y = y) : F C y = F A y := by
    rw [← hFC, mul_apply_eq_comp, hh]
  change S (F A x) = F A (S x)
  rw [← key x hx, ← key (S x) hy]
  exact (congrArg (fun L : Op => L x) hC).symm

/-- The precise Fourier image for a complete Haar row decomposition. -/
theorem fourierBlocksRepresentation_range_eq_rightTranslationBicommutant :
    Set.range (fourierBlocksRepresentation μ h) =
      Set.centralizer (Set.centralizer (rightTranslationSet μ)) := by
  ext T
  exact ⟨fun ⟨A,e⟩ => e ▸ mem_rightTranslationBicommutant_of_range μ h A,
    mem_range_of_mem_rightTranslationBicommutant μ h⟩

/-- The actual von Neumann algebra generated by the right Haar translations. -/
def compactRightGroupVonNeumann [T2Space G] : VonNeumannAlgebra (HaarL2 μ) := by
  let H := isHilbertSum_haarFourier_of_dense μ (dense_irrepCoefficientSpan_compactHausdorff μ)
  let F := fourierBlocksRepresentation μ H
  have he := fourierBlocksRepresentation_range_eq_rightTranslationBicommutant μ H
  have h1 : (1 : Op) ∈ F.range := by
    change (1 : Op) ∈ Set.range F
    rw [he]
    exact Set.one_mem_centralizer
  refine ⟨F.range.toStarSubalgebra h1, ?_⟩
  change Set.centralizer (Set.centralizer (Set.range F)) = Set.range F
  rw [he]
  simp only [Set.centralizer_centralizer_centralizer]

/-- The right group von Neumann algebra for an arbitrary compact Hausdorff
topological group with normalized bi-invariant regular Borel Haar measure. -/
theorem compactHausdorffGroupRightVonNeumann [T2Space G] :
    let H := isHilbertSum_haarFourier_of_dense μ (dense_irrepCoefficientSpan_compactHausdorff μ)
    Set.range (fourierBlocksRepresentation μ H) =
        (compactRightGroupVonNeumann μ : Set Op) ∧
      (compactRightGroupVonNeumann μ : Set Op) =
        Set.centralizer (Set.centralizer (rightTranslationSet μ)) ∧
      Isometry (fourierBlocksRepresentation μ H) := by
  intro H
  refine ⟨rfl, ?_, isometry_fourierBlocksRepresentation μ H⟩
  exact fourierBlocksRepresentation_range_eq_rightTranslationBicommutant μ H

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

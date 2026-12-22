module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupBochnerOperator
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupBochnerTerms
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bochner's theorem for compact Hausdorff groups

A continuous function is of positive type exactly when every one of its
Haar Fourier multipliers is a positive operator. Its dimension-weighted
trace series is then absolutely summable in the uniform norm and sums
to the original function. Evaluating at the identity gives the trace
normalization. No faithful finite-dimensional model or countability
assumption is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]

/-- The continuous, dimension-weighted trace term of one actual Haar Fourier block. -/
def bochnerFourierTerm (f : C(G, ℂ)) (a : IrrepClass G) : C(G, ℂ) :=
  inverseFourierBlock a (fourierIrrepBlock μ f a)

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem bochnerFourierTerm_apply (f : C(G, ℂ)) (a : IrrepClass G) (g : G) :
    bochnerFourierTerm μ f a g = (a.dimension : ℂ) * Matrix.trace
      (LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a)
        (fourierIrrepBlock μ f a).toLinearMap * (a.representative.matrices g).1ᴴ) :=
  inverseFourierBlock_apply a _ g

/-- The dimension-weighted trace of one actual Haar Fourier block. -/
def bochnerWeightedTrace (f : C(G, ℂ)) (a : IrrepClass G) : ℂ :=
  (a.dimension : ℂ) * Matrix.trace (LinearMap.toMatrix (irrepCoordinateBasis a)
    (irrepCoordinateBasis a) (fourierIrrepBlock μ f a).toLinearMap)

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem bochnerFourierTerm_at_one (f : C(G, ℂ)) (a : IrrepClass G) :
    bochnerFourierTerm μ f a 1 = bochnerWeightedTrace μ f a := by
  unfold bochnerWeightedTrace
  rw [bochnerFourierTerm_apply, map_one]
  change _ * Matrix.trace (_ * (1 : Matrix _ _ ℂ)ᴴ) = _
  rw [Matrix.conjTranspose_one, mul_one]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- A continuous positive-type function attains its uniform norm at the identity. -/
theorem IsPositiveType.uniformNorm_eq_at_one {f : C(G, ℂ)} (hf : IsPositiveType f) :
    ‖f‖ = (f 1).re := by
  have h := Complex.nonneg_iff.mp hf.one_nonneg
  apply le_antisymm ((ContinuousMap.norm_le f h.1).2 hf.norm_le_at_one)
  have he : f 1 = ((f 1).re : ℂ) := Complex.ext rfl h.2.symm
  calc
    _ = ‖((f 1).re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
    _ = ‖f 1‖ := congrArg norm he.symm
    _ ≤ ‖f‖ := f.norm_coe_le_norm 1

omit [μ.IsMulRightInvariant] in
private theorem block_truncation [DecidableEq (IrrepClass G)]
    (f : C(G, ℂ)) (s : Finset (IrrepClass G)) (b : IrrepClass G) :
    fourierIrrepBlockCLM μ b (∑ a ∈ s, bochnerFourierTerm μ f a) =
      if b ∈ s then fourierIrrepBlockCLM μ b f else 0 := by
  rw [map_sum]
  split_ifs with hb
  · rw [Finset.sum_eq_single b]
    · exact fourierIrrepBlockCLM_inverseFourierBlock_self μ b _
    · intro a _ hab
      exact fourierIrrepBlockCLM_inverseFourierBlock_ne μ hab.symm _
    · intro h
      exact (h hb).elim
  · apply Finset.sum_eq_zero
    intro a ha
    have hba : b ≠ a := by
      intro he
      exact hb (by simpa only [he] using ha)
    exact fourierIrrepBlockCLM_inverseFourierBlock_ne μ hba _

omit [Measure.IsMulRightInvariant μ] in
private theorem bochner_summable_hasSum
    (hBlocks : ∀ g : C(G, ℂ), IsPositiveType g ↔ ∀ a, (fourierIrrepBlockCLM μ a g).IsPositive)
    (f : C(G, ℂ)) (hf : IsPositiveType f) :
    (∀ a, ‖bochnerFourierTerm μ f a‖ = (bochnerWeightedTrace μ f a).re) ∧
      Summable (fun a => ‖bochnerFourierTerm μ f a‖) ∧ HasSum (bochnerFourierTerm μ f) f := by
  classical
  have hF := (hBlocks f).mp hf
  have hTerm (a : IrrepClass G) : IsPositiveType (bochnerFourierTerm μ f a) := by
    apply (hBlocks _).mpr
    intro b
    by_cases hba : b = a
    · subst b
      change (fourierIrrepBlockCLM μ a
        (inverseFourierBlock a (fourierIrrepBlock μ f a))).IsPositive
      rw [fourierIrrepBlockCLM_inverseFourierBlock_self]
      exact hF a
    · change (fourierIrrepBlockCLM μ b
        (inverseFourierBlock a (fourierIrrepBlock μ f a))).IsPositive
      rw [fourierIrrepBlockCLM_inverseFourierBlock_ne μ hba]
      exact ContinuousLinearMap.isPositive_zero
  have hR (s : Finset (IrrepClass G)) :
      IsPositiveType (f - ∑ a ∈ s, bochnerFourierTerm μ f a) := by
    apply (hBlocks _).mpr
    intro b
    rw [map_sub, block_truncation]
    split_ifs with hb
    · rw [sub_self]
      exact ContinuousLinearMap.isPositive_zero
    · rw [sub_zero]
      exact hF b
  have hnormAtOne (a : IrrepClass G) : ‖bochnerFourierTerm μ f a‖ = (bochnerFourierTerm μ f a 1).re :=
    (hTerm a).uniformNorm_eq_at_one
  have hnorm (a : IrrepClass G) : ‖bochnerFourierTerm μ f a‖ = (bochnerWeightedTrace μ f a).re := by
    rw [hnormAtOne, bochnerFourierTerm_at_one]
  have hsum : Summable (fun a => ‖bochnerFourierTerm μ f a‖) := by
    apply summable_of_sum_le (c := (f 1).re) (fun a => norm_nonneg _)
    intro s
    apply (Finset.sum_le_sum (fun a _ => (hnormAtOne a).le)).trans
    apply sub_nonneg.mp
    have hh := (Complex.nonneg_iff.mp (hR s).one_nonneg).1
    simpa only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, Complex.sub_re, Complex.re_sum]
      using hh
  refine ⟨hnorm, hsum, ?_⟩
  let S : C(G, ℂ) := ∑' a, bochnerFourierTerm μ f a
  have hS : HasSum (bochnerFourierTerm μ f) S := hsum.of_norm.hasSum
  have hSym (a : IrrepClass G) : fourierIrrepBlockCLM μ a S = fourierIrrepBlockCLM μ a f := by
    let E := fourierIrrepBlockCLM μ a
    have hES := hS.map E.toLinearMap.toAddMonoidHom E.continuous
    have hEF : HasSum (fun b => E (bochnerFourierTerm μ f b)) (E f) := by
      convert hasSum_ite_eq a (E f) using 1
      funext b
      change fourierIrrepBlockCLM μ a (inverseFourierBlock b (fourierIrrepBlock μ f b)) =
        if b = a then E f else 0
      by_cases hba : b = a
      · subst b
        rw [ite_eq_left rfl, fourierIrrepBlockCLM_inverseFourierBlock_self]
        rfl
      · rw [ite_eq_right hba, fourierIrrepBlockCLM_inverseFourierBlock_ne μ (Ne.symm hba)]
    exact hES.unique hEF
  let r := f - S
  have hr (a : IrrepClass G) : fourierIrrepBlockCLM μ a r = 0 := by
    change fourierIrrepBlockCLM μ a (f - S) = 0
    rw [map_sub, hSym, sub_self]
  have hpos : IsPositiveType r := by
    apply (hBlocks _).mpr
    intro a
    rw [hr]
    exact ContinuousLinearMap.isPositive_zero
  have hneg : IsPositiveType (-r) := by
    apply (hBlocks _).mpr
    intro a
    rw [map_neg, hr, neg_zero]
    exact ContinuousLinearMap.isPositive_zero
  have hr1 : (r 1).re = 0 := by
    apply le_antisymm _ (Complex.nonneg_iff.mp hpos.one_nonneg).1
    have hh := (Complex.nonneg_iff.mp hneg.one_nonneg).1
    simpa only [ContinuousMap.neg_apply, Complex.neg_re, neg_nonneg] using hh
  have hz : r = 0 := by
    ext x
    change r x = 0
    apply norm_eq_zero.mp
    exact le_antisymm ((hpos.norm_le_at_one x).trans_eq hr1) (norm_nonneg _)
  have he : f = S := sub_eq_zero.mp hz
  exact (congrArg (fun z => HasSum (bochnerFourierTerm μ f) z) he.symm).mp hS

/-- Bochner's compact-group theorem: exact Fourier-block positivity
and, for positive type, the absolutely uniformly summable trace
expansion with its identity normalization. -/
def CompactGroupBochnerTarget (f : C(G, ℂ)) : Prop :=
  (IsPositiveType f ↔ ∀ a, (fourierIrrepBlock μ f a).IsPositive) ∧
    (IsPositiveType f →
      (∀ a, ‖bochnerFourierTerm μ f a‖ = (bochnerWeightedTrace μ f a).re) ∧
      Summable (fun a => ‖bochnerFourierTerm μ f a‖) ∧
      HasSum (bochnerFourierTerm μ f) f ∧
      HasSum (bochnerWeightedTrace μ f) (f 1))

omit [Measure.IsMulRightInvariant μ] in
private theorem compactGroupBochner_of_blockPositivity
    (hBlocks : ∀ g : C(G, ℂ), IsPositiveType g ↔ ∀ a, (fourierIrrepBlock μ g a).IsPositive)
    (f : C(G, ℂ)) : CompactGroupBochnerTarget μ f := by
  refine ⟨hBlocks f, fun hf => ?_⟩
  obtain ⟨hnorm, hsum, hS⟩ := bochner_summable_hasSum μ hBlocks f hf
  refine ⟨hnorm, hsum, hS, ?_⟩
  let E : C(G, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (1 : G)
  have h1 := hS.map E.toLinearMap.toAddMonoidHom E.continuous
  change HasSum (fun a => bochnerFourierTerm μ f a 1) (f 1) at h1
  simpa only [bochnerFourierTerm_at_one] using h1

/-- The compact matrix-group specialization with the original interface. -/
theorem compactGroupBochner {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ)
    (f : C(G, ℂ)) : CompactGroupBochnerTarget μ f :=
  compactGroupBochner_of_blockPositivity μ
    (isPositiveType_iff_fourierIrrepBlock_isPositive μ ρ hρ hfaithful) f

omit [Measure.IsMulRightInvariant μ] in
/-- Uniqueness of normalized Haar makes the left-invariant measure right invariant. -/
private theorem compactProb_isMulRightInvariant :
    Measure.IsMulRightInvariant μ := by
  let : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) Set.univ isCompact_univ (by simp)
  let : μ.IsHaarMeasure := ⟨⟩
  constructor
  intro g
  let ν := μ.map (fun x => x * g)
  have hm : Measurable (fun x : G => x * g) := measurable_mul_const g
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    (inferInstance : IsProbabilityMeasure μ)
  let : Measure.IsMulLeftInvariant ν := MeasureTheory.isMulLeftInvariant_map_mul_right g
  let : ν.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := ν) Set.univ isCompact_univ (by simp)
  let : ν.IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ

omit [Measure.IsMulRightInvariant μ] in
/-- The full Bochner theorem for an arbitrary compact Hausdorff group
with normalized left Haar measure. Invariance on the right and regularity
are consequences, not hypotheses of this theorem. -/
theorem compactHausdorffGroupBochner [T2Space G]
    (f : C(G, ℂ)) : CompactGroupBochnerTarget μ f := by
  -- Compact left-invariant finite measures are regular (Haar uniqueness).
  let _ : μ.WeaklyRegular := inferInstance
  let _ : Measure.IsMulRightInvariant μ := compactProb_isMulRightInvariant μ
  let h := isHilbertSum_haarFourier_of_dense μ (dense_irrepCoefficientSpan_compactHausdorff μ)
  exact compactGroupBochner_of_blockPositivity μ
    (isPositiveType_iff_fourierIrrepBlock_isPositive_of_hilbertSum μ h) f

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

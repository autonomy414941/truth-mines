module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.NativePoints
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealPointHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.ComplexGaugeHaar

/-!
# Intrinsic archimedean gauge on the completion point groups

The real and complex invariant differential measures are transported to
the actual completion, through the same coordinate maps as the group
law. Their masses agree with those of the established scalar charts.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory WeierstrassCurve NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

variable {K F : Type*} [Field K] [NumberField K] [NontriviallyNormedField F]
    [SecondCountableTopology F] [Algebra K F]

/-- Move a differential gauge back along the actual completion point map. -/
def pullbackLocalGauge (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K)
    (e : v.Completion ≃ₐ[K] F) (he : Isometry e)
    (μ : @Measure (W.baseChange F).toAffine.Point (nativePointAmbientBorel (W.baseChange F))) :
    Measure (NativeCompletionPoint W v) := by
  let : TopologicalSpace (W.baseChange F).toAffine.Point :=
    nativePointAffineCompactificationTopology (W.baseChange F)
  let : MeasurableSpace (W.baseChange F).toAffine.Point :=
    nativePointAmbientBorel (W.baseChange F)
  exact Measure.map (completionPointHomeomorph W e he).symm μ

/-- The coordinate map preserves total mass. -/
theorem pullbackLocalGauge_univ (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K)
    (e : v.Completion ≃ₐ[K] F) (he : Isometry e)
    (μ : @Measure (W.baseChange F).toAffine.Point (nativePointAmbientBorel (W.baseChange F))) :
    pullbackLocalGauge W v e he μ univ = μ univ := by
  let V := W.baseChange F
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  let : BorelSpace V.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification V⟩
  exact (Measure.map_apply (completionPointHomeomorph W e he).symm.continuous.measurable
    MeasurableSet.univ).trans (congrArg μ (preimage_univ))

/-- Transport of the Haar property uses the additive map itself, not only
a bijection of the underlying affine charts. -/
theorem pullbackLocalGauge_isAddHaarMeasure (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K)
    (e : v.Completion ≃ₐ[K] F) (he : Isometry e)
    (μ : @Measure (W.baseChange F).toAffine.Point (nativePointAmbientBorel (W.baseChange F)))
    (hG : letI : TopologicalSpace (W.baseChange F).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange F)
      IsTopologicalAddGroup (W.baseChange F).toAffine.Point)
    (hμ : letI : TopologicalSpace (W.baseChange F).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange F)
      letI : MeasurableSpace (W.baseChange F).toAffine.Point :=
        nativePointAmbientBorel (W.baseChange F)
      μ.IsAddHaarMeasure) :
    (pullbackLocalGauge W v e he μ).IsAddHaarMeasure := by
  let V := W.baseChange F
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  let : BorelSpace V.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification V⟩
  let : IsTopologicalAddGroup V.toAffine.Point := hG
  let : CompactSpace V.toAffine.Point := nativePointAffineCompactification_compactSpace V
  let : μ.IsAddHaarMeasure := hμ
  let : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  let f := completionPointHomeomorph W e he
  have heq : (f : NativeCompletionPoint W v → V.toAffine.Point) =
      Affine.Point.map (W' := W.toAffine) e.toAlgHom :=
    funext (completionPointHomeomorph_apply W e he)
  let g : NativeCompletionPoint W v ≃+ V.toAffine.Point :=
    AddEquiv.ofBijective (Affine.Point.map (W' := W.toAffine) e.toAlgHom) (heq ▸ f.bijective)
  have hsymm : (f.symm : V.toAffine.Point → NativeCompletionPoint W v) = g.symm := by
    funext P
    apply f.injective
    calc
      f (f.symm P) = P := f.apply_symm_apply P
      _ = g (g.symm P) := (g.apply_symm_apply P).symm
      _ = f (g.symm P) := (completionPointHomeomorph_apply W e he (g.symm P)).symm
  change (Measure.map f.symm μ).IsAddHaarMeasure
  rw [hsymm]
  exact Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ g.symm.toAddMonoidHom
    (hsymm ▸ f.symm.continuous) g.symm.surjective

variable (W : WeierstrassCurve K) [W.IsElliptic] (v : InfinitePlace K)

/-- The real completion gauge, using the real representative of the place. -/
def realInfiniteGauge (h : v.IsReal) : Measure (NativeCompletionPoint W (Place.inf v)) := by
  let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal h).toAlgebra
  exact pullbackLocalGauge W (Place.inf v) (archCompletionReal v h)
    (Place.Infinity.isometry_equivReal h) (realGaugeMeasure (W.baseChange ℝ))

/-- The complex completion gauge in the |ω ∧ ω̄| convention. -/
def complexInfiniteGauge (h : v.IsComplex) : Measure (NativeCompletionPoint W (Place.inf v)) := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  exact pullbackLocalGauge W (Place.inf v) (archCompletionComplex v h)
    (Place.Infinity.isometry_equivComplex h) (complexGaugeMeasure (W.baseChange ℂ))

theorem realInfiniteGauge_univ (h : v.IsReal) :
    letI : Algebra K ℝ := (InfinitePlace.embedding_of_isReal h).toAlgebra
    realInfiniteGauge W v h univ = realGaugeMeasure (W.baseChange ℝ) univ := by
  let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal h).toAlgebra
  exact pullbackLocalGauge_univ W (Place.inf v) (archCompletionReal v h)
    (Place.Infinity.isometry_equivReal h) (realGaugeMeasure (W.baseChange ℝ))

theorem complexInfiniteGauge_univ (h : v.IsComplex) :
    letI : Algebra K ℂ := v.embedding.toAlgebra
    complexInfiniteGauge W v h univ = complexGaugeMeasure (W.baseChange ℂ) univ := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  exact pullbackLocalGauge_univ W (Place.inf v) (archCompletionComplex v h)
    (Place.Infinity.isometry_equivComplex h) (complexGaugeMeasure (W.baseChange ℂ))

/-- No Euler correction is made at an infinite place. -/
def infiniteLocalGauge : Measure (NativeCompletionPoint W (Place.inf v)) :=
  if h : v.IsReal then realInfiniteGauge W v h
  else complexInfiniteGauge W v (InfinitePlace.not_isReal_iff_isComplex.mp h)

theorem infiniteLocalGauge_isAddHaarMeasure : (infiniteLocalGauge W v).IsAddHaarMeasure := by
  unfold infiniteLocalGauge
  split
  · rename_i hr
    let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hr).toAlgebra
    exact pullbackLocalGauge_isAddHaarMeasure W (Place.inf v) (archCompletionReal v hr)
      (Place.Infinity.isometry_equivReal hr) (realGaugeMeasure (W.baseChange ℝ))
      (nativeRealPointTopologicalAddGroup _) (realGaugeMeasure_isAddHaarMeasure _)
  · rename_i hr
    let hc := InfinitePlace.not_isReal_iff_isComplex.mp hr
    let : Algebra K ℂ := v.embedding.toAlgebra
    exact pullbackLocalGauge_isAddHaarMeasure W (Place.inf v) (archCompletionComplex v hc)
      (Place.Infinity.isometry_equivComplex hc) (complexGaugeMeasure (W.baseChange ℂ))
      (complexPointTopologicalAddGroup _) (complexGaugeMeasure_isAddHaarMeasure _)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

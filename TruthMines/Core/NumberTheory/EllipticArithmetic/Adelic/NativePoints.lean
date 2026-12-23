module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.ComplexGaugeHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealPointHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FinitePlacePointCharts
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightCertified
public import TruthMines.Core.NumberTheory.Arith.Place.Approx

/-!
# Native local elliptic points at every place

The point group is the existing affine Weierstrass point type over the
completion. At finite places its ordinary compact topology is compared to
the intrinsic metric on a minimal equation; at infinite places it is
transported through the actual isometric completion equivalences. The
resulting adelic group is the topological product of these native compact
groups, with their ordinary Borel spaces.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open scoped Classical

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

def pointHomeomorphOfAffine {F L : Type*} [NormedField F] [NormedField L]
    (W : WeierstrassCurve F) [W.IsElliptic] (V : WeierstrassCurve L) [V.IsElliptic]
    (h : NativeAffineLocus W ≃ₜ NativeAffineLocus V) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    letI : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
    W.toAffine.Point ≃ₜ V.toAffine.Point := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  exact (nativePointAffineCompactificationHomeomorph W).trans
    (h.onePointCongr.trans (nativePointAffineCompactificationHomeomorph V).symm)

section Completion

variable {A F L : Type*} [Field A] [NormedField F] [NormedField L]
    [Algebra A F] [Algebra A L]

def baseChangeAffineHomeomorph (W : WeierstrassCurve A) (e : F ≃ₐ[A] L)
    (he : Isometry e) :
    NativeAffineLocus (W.baseChange F) ≃ₜ NativeAffineLocus (W.baseChange L) := by
  let f : NativeAffineLocus (W.baseChange F) → NativeAffineLocus (W.baseChange L) :=
    fun x ↦ ⟨(e x.val.1, e x.val.2),
      (W.toAffine.baseChange_equation e.toAlgHom.injective _ _).mpr x.property⟩
  let g : NativeAffineLocus (W.baseChange L) → NativeAffineLocus (W.baseChange F) :=
    fun x ↦ ⟨(e.symm x.val.1, e.symm x.val.2),
      (W.toAffine.baseChange_equation e.symm.toAlgHom.injective _ _).mpr x.property⟩
  have hi : Isometry e.symm := Isometry.of_dist_eq fun x y ↦ by
    simpa using (he.dist_eq (e.symm x) (e.symm y)).symm
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    exact Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  · intro x
    apply Subtype.ext
    exact Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
  · exact ((he.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (he.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · exact ((hi.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hi.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

def completionPointHomeomorph (W : WeierstrassCurve A) [W.IsElliptic] (e : F ≃ₐ[A] L)
    (he : Isometry e) :
    letI : TopologicalSpace (W.baseChange F).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange F)
    letI : TopologicalSpace (W.baseChange L).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange L)
    (W.baseChange F).toAffine.Point ≃ₜ (W.baseChange L).toAffine.Point :=
  pointHomeomorphOfAffine (W.baseChange F) (W.baseChange L) (baseChangeAffineHomeomorph W e he)

theorem completionPointHomeomorph_apply (W : WeierstrassCurve A) [W.IsElliptic]
    (e : F ≃ₐ[A] L) (he : Isometry e) (P : (W.baseChange F).toAffine.Point) :
    letI : TopologicalSpace (W.baseChange F).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange F)
    letI : TopologicalSpace (W.baseChange L).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange L)
    completionPointHomeomorph W e he P = Affine.Point.map (W' := W.toAffine) e.toAlgHom P := by
  cases P <;> rfl

end Completion

section FiniteOrArchimedean

variable {F : Type*} [NormedField F]

def changeAffineHomeomorph (C : VariableChange F) (W : WeierstrassCurve F) :
    NativeAffineLocus (C • W) ≃ₜ NativeAffineLocus W := by
  let f : NativeAffineLocus (C • W) → NativeAffineLocus W := fun x ↦
    ⟨(variableChangeX C x.val.1, variableChangeY C x.val.1 x.val.2),
      (variableChange_equation_iff C W _ _).mp x.property⟩
  let g : NativeAffineLocus W → NativeAffineLocus (C • W) := fun x ↦
    ⟨(variableChangeXInv C x.val.1, variableChangeYInv C x.val.1 x.val.2),
      (variableChange_equation_iff C W _ _).mpr (by
        rw [variableChangeX_right_inv, variableChangeY_right_inv]; exact x.property)⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    exact Subtype.ext (Prod.ext (variableChangeX_left_inv C _) (variableChangeY_left_inv C _ _))
  · intro x
    exact Subtype.ext (Prod.ext (variableChangeX_right_inv C _) (variableChangeY_right_inv C _ _))
  · change Continuous f
    unfold f
    apply Continuous.subtype_mk
    unfold variableChangeX variableChangeY
    fun_prop
  · change Continuous g
    unfold g
    apply Continuous.subtype_mk
    unfold variableChangeXInv variableChangeYInv
    fun_prop

def pointChangeHomeomorph (C : VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] :
    letI : TopologicalSpace (C • W).toAffine.Point :=
      nativePointAffineCompactificationTopology (C • W)
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    (C • W).toAffine.Point ≃ₜ W.toAffine.Point :=
  pointHomeomorphOfAffine (C • W) W (changeAffineHomeomorph C W)

theorem pointChangeHomeomorph_apply (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] (P : (C • W).toAffine.Point) :
    letI : TopologicalSpace (C • W).toAffine.Point :=
      nativePointAffineCompactificationTopology (C • W)
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    pointChangeHomeomorph C W P = variableChangePointEquiv C W P := by
  cases P <;> rfl

end FiniteOrArchimedean


open NumberField
open TopologicalSpace

private theorem onePointProperSecondCountable (X : Type*) [MetricSpace X] [ProperSpace X] :
    SecondCountableTopology (OnePoint X) := by
  classical
  by_cases hh : Nonempty X
  · let x₀ := hh.some
    let i : X → OnePoint X := (↑)
    let U (B : Set X) : Set (OnePoint X) := i '' B
    let V (n : ℕ) := (i '' Metric.closedBall x₀ (n : ℝ))ᶜ
    let B := U '' TopologicalSpace.countableBasis X ∪ range V
    have hc : B.Countable := ((TopologicalSpace.countable_countableBasis X).image _).union
      (Set.countable_range _)
    refine (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).secondCountableTopology hc
    · intro b hb
      rcases hb with ⟨s, hs, rfl⟩ | ⟨n,rfl⟩
      · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis X).isOpen hs)
      · exact OnePoint.isOpen_compl_image_coe.mpr
          ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    · intro P o hP ho
      cases P with
      | infty =>
        have hcomp := ((OnePoint.isOpen_iff_of_mem hP).mp ho).2
        obtain ⟨r, hr⟩ := hcomp.isBounded.subset_closedBall x₀
        obtain ⟨n, hn⟩ := exists_nat_gt r
        refine ⟨V n, Or.inr ⟨n,rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
        intro P hmem
        by_contra hno
        cases P with
        | infty => exact hno hP
        | coe x =>
          apply hmem
          exact ⟨x, Metric.closedBall_subset_closedBall hn.le (hr hno), rfl⟩
      | coe x =>
        have hp : x ∈ i ⁻¹' o := hP
        have huo := ho.preimage (OnePoint.continuous_coe : Continuous i)
        obtain ⟨u, hu, hxu, hsub⟩ :=
          ((isBasis_countableBasis X).mem_nhds_iff).mp (huo.mem_nhds hp)
        exact ⟨U u, Or.inl ⟨u,hu,rfl⟩, ⟨x,hxu,rfl⟩,
          fun _ ⟨_, hx, heq⟩ ↦ heq ▸ hsub hx⟩
  · let : IsEmpty X := not_nonempty_iff.mp hh
    let : Subsingleton (OnePoint X) := ⟨fun p q ↦ by
      cases p <;> cases q <;> first | rfl | exact isEmptyElim ‹X›⟩
    infer_instance

variable {K : Type*} [Field K] [NumberField K]

def archCompletionReal (v : InfinitePlace K) (h : v.IsReal) :
    letI : Algebra K ℝ := (InfinitePlace.embedding_of_isReal h).toAlgebra
    (Place.inf v).Completion ≃ₐ[K] ℝ := by
  let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal h).toAlgebra
  exact { __ := (Place.Infinity.equivReal h).toRingEquiv
          commutes' := Place.Infinity.equivReal_algebraMap h }

def archCompletionComplex (v : InfinitePlace K) (h : v.IsComplex) :
    letI : Algebra K ℂ := v.embedding.toAlgebra
    (Place.inf v).Completion ≃ₐ[K] ℂ := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  exact { __ := (Place.Infinity.equivComplex h).toRingEquiv
          commutes' := Place.Infinity.equivComplex_algebraMap h }

private theorem topologicalGroupOfHomeomorphicAddEquiv {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃+ H) (f : G ≃ₜ H) (hef : ∀ x, e x = f x) : IsTopologicalAddGroup G := by
  have hi : Topology.IsInducing e := by
    rw [show (e : G → H) = f from funext hef]
    exact f.isInducing
  exact hi.isTopologicalAddGroup e

abbrev NativeCompletionPoint (W : WeierstrassCurve K) (v : Place K) :=
  (W.baseChange v.Completion).toAffine.Point

scoped instance localPointTopology (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K) :
    TopologicalSpace (NativeCompletionPoint W v) :=
  nativePointAffineCompactificationTopology (W.baseChange v.Completion)

scoped instance localPointMeasure (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K) :
    MeasurableSpace (NativeCompletionPoint W v) :=
  nativePointAmbientBorel (W.baseChange v.Completion)

scoped instance localPointBorel (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K) :
    BorelSpace (NativeCompletionPoint W v) :=
  ⟨nativePointAmbientBorel_eq_borel_compactification (W.baseChange v.Completion)⟩

scoped instance localPointCompact (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K) :
    CompactSpace (NativeCompletionPoint W v) :=
  nativePointAffineCompactification_compactSpace (W.baseChange v.Completion)

scoped instance localPointT2 (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K) :
    T2Space (NativeCompletionPoint W v) :=
  nativePointAffineCompactification_t2Space (W.baseChange v.Completion)

scoped instance localPointSecondCountable (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K) :
    SecondCountableTopology (NativeCompletionPoint W v) := by
  let V := W.baseChange v.Completion
  let : ProperSpace (NativeAffineLocus V) := ⟨fun x r ↦
    (nativeAffineLocus_isClosed V).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
      (isCompact_closedBall x.val r)⟩
  let : SecondCountableTopology (OnePoint (NativeAffineLocus V)) :=
    onePointProperSecondCountable _
  exact (nativePointAffineCompactificationHomeomorph V).secondCountableTopology

private theorem localPointGroupArch (W : WeierstrassCurve K) [W.IsElliptic] (v : InfinitePlace K) :
    IsTopologicalAddGroup (NativeCompletionPoint W (Place.inf v)) := by
  rcases v.isReal_or_isComplex with hr | hc
  · let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hr).toAlgebra
    let : TopologicalSpace (W.baseChange ℝ).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange ℝ)
    let : IsTopologicalAddGroup (W.baseChange ℝ).toAffine.Point :=
      nativeRealPointTopologicalAddGroup (W.baseChange ℝ)
    let e := archCompletionReal v hr
    let f := completionPointHomeomorph W e (Place.Infinity.isometry_equivReal hr)
    have heq : (f : NativeCompletionPoint W (Place.inf v) →
        (W.baseChange ℝ).toAffine.Point) = Affine.Point.map (W' := W.toAffine) e.toAlgHom :=
      funext (completionPointHomeomorph_apply W e (Place.Infinity.isometry_equivReal hr))
    let eadd : NativeCompletionPoint W (Place.inf v) ≃+ (W.baseChange ℝ).toAffine.Point :=
      AddEquiv.ofBijective (Affine.Point.map (W' := W.toAffine) e.toAlgHom) (heq ▸ f.bijective)
    exact topologicalGroupOfHomeomorphicAddEquiv eadd f
      (fun P ↦ (completionPointHomeomorph_apply W e (Place.Infinity.isometry_equivReal hr) P).symm)
  · let : Algebra K ℂ := v.embedding.toAlgebra
    let : TopologicalSpace (W.baseChange ℂ).toAffine.Point :=
      nativePointAffineCompactificationTopology (W.baseChange ℂ)
    let : IsTopologicalAddGroup (W.baseChange ℂ).toAffine.Point :=
      complexPointTopologicalAddGroup (W.baseChange ℂ)
    let e := archCompletionComplex v hc
    let f := completionPointHomeomorph W e (Place.Infinity.isometry_equivComplex hc)
    have heq : (f : NativeCompletionPoint W (Place.inf v) →
        (W.baseChange ℂ).toAffine.Point) = Affine.Point.map (W' := W.toAffine) e.toAlgHom :=
      funext (completionPointHomeomorph_apply W e (Place.Infinity.isometry_equivComplex hc))
    let eadd : NativeCompletionPoint W (Place.inf v) ≃+ (W.baseChange ℂ).toAffine.Point :=
      AddEquiv.ofBijective (Affine.Point.map (W' := W.toAffine) e.toAlgHom) (heq ▸ f.bijective)
    exact topologicalGroupOfHomeomorphicAddEquiv eadd f
      (fun P ↦ (completionPointHomeomorph_apply W e (Place.Infinity.isometry_equivComplex hc) P).symm)

private theorem localPointGroupFin (W : WeierstrassCurve K) [W.IsElliptic] (v : FinPlace K) :
    IsTopologicalAddGroup (NativeCompletionPoint W (Place.fin v)) := by
  let : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  let w : PPlace K v.resPrime.val := ⟨v,rfl⟩
  let V := W.baseChange w.place.Completion
  let C : MinimalizingHeightChangeAtPPlace w W := chooseMinimalizingHeightChangeAtPPlace w W
  let : (C.val • V).IsMinimal (Local.integers w.place.Completion) := C.property
  let : TopologicalSpace (C.val • V).toAffine.Point :=
    nativePointAffineCompactificationTopology (C.val • V)
  let : IsTopologicalAddGroup (C.val • V).toAffine.Point := by
    change @IsTopologicalAddGroup (C.val • V).toAffine.Point
      (nativePointAffineCompactificationTopology (C.val • V)) _
    rw [← finitePlacePointTopology_eq_affineCompactification w (C.val • V)]
    exact finitePlacePointMetric_topologicalGroup w (C.val • V)
  let f := pointChangeHomeomorph C.val V
  let e := variableChangePointEquiv C.val V
  refine topologicalGroupOfHomeomorphicAddEquiv e.symm f.symm ?_
  intro P
  apply f.injective
  exact (pointChangeHomeomorph_apply C.val V (e.symm P)).trans
    ((e.apply_symm_apply P).trans (f.apply_symm_apply P).symm)

scoped instance localPointGroup (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K) :
    IsTopologicalAddGroup (NativeCompletionPoint W v) :=
  match v with
  | .inf z => localPointGroupArch W z
  | .fin z => localPointGroupFin W z

/-- The topological product of the true local point groups. -/
abbrev NativeAdelicPoint (W : WeierstrassCurve K) :=
  ∀ v : Place K, NativeCompletionPoint W v

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

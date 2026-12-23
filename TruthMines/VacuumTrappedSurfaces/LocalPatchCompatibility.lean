module

public import TruthMines.VacuumTrappedSurfaces.LocalInitialMarking
public import TruthMines.VacuumTrappedSurfaces.EmbeddedGeometricUniqueness
public import TruthMines.Core.Geometry.Lorentzian.OpenChartRestriction
public import TruthMines.Core.Geometry.Lorentzian.SmoothTensorPullback

/-!
# Native comparison of locally constructed Einstein developments

Two chart solutions, even when initialized in unrelated smooth spatial
charts, induce literally the same two tensors on a common open submanifold
of the given initial manifold. Genuine local geometric uniqueness can
therefore be applied, without postulating covariance of the gauge choice.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment (formCoordinates)
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ}
  {p : S}

def LocalDevelopment.spatialPatch (P : LocalDevelopment h k p) : TopologicalSpace.Opens S :=
  ⟨P.spatial.source ∩ P.spatial ⁻¹' ((P.domain : Set Vec3) ∩ initialSlice ⁻¹' (P.U : Set Vec4)),
    P.spatial.isOpen_inter_preimage (P.domain.isOpen.inter
      (P.U.isOpen.preimage initialSlice_smooth.continuous))⟩

theorem LocalDevelopment.mem_spatialPatch (P : LocalDevelopment h k p) : p ∈ P.spatialPatch :=
  ⟨P.center,P.belongs,P.contains⟩

/-- The actual restrictions of the same intrinsic tensor, on the
same initial patch, independent of the ambient spacetime solution. -/
abbrev restrictForm (O : TopologicalSpace.Opens S)
    (A : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (q : O) : TangentSpace I₃ q →L[ℝ] TangentSpace I₃ q →L[ℝ] ℝ :=
  AtlasChart.pullbackBilinear (E := Vec3) (F := Vec3) A (Subtype.val : O → S) q

theorem LocalDevelopment.markingOn (P : LocalDevelopment h k p) (data : SmoothVacuumData h k)
    (O : TopologicalSpace.Opens S) (q₀ : O) (sub : O ≤ P.spatialPatch) :
    ∃ m : EmbeddedDevelopment.SpacelikeMarking P.metric O,
      (∀ s, (m.map s).val = initialSlice (P.spatial s.val)) ∧
      (∀ s, m.normal s = basisVec4 0) ∧
      (∀ s (v w : TangentSpace I₃ s), P.metric.sliceFlat I₃ m.map s v w = restrictForm O h.form s v w) ∧
      m.HasSecondForm (restrictForm O k) := by
  let ne : Nonempty O := ⟨q₀⟩
  let e := P.spatial.subtypeRestr ne
  let inc := (Subtype.val : O → S)
  have cond (q : O) : q.val ∈ P.spatial.source ∧ P.spatial q.val ∈ P.domain ∧
      initialSlice (P.spatial q.val) ∈ P.U := sub q.prop
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ O :=
    AtlasChart.restrict_maximal ne P.spatial P.atlas
  have pe (q : O) : q ∈ e.source := by
    simpa only [e,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using (cond q).1
  have inclInj (q : O) : Function.Injective (mfderiv I₃ I₃ inc q) := by
    intro v w vw
    apply (AtlasChart.deriv_invertible e he (pe q)).injective
    have der := mfderiv_comp (g := (P.spatial : S → Vec3)) (f := inc) q
      ((contMDiffAt_of_mem_maximalAtlas P.atlas (cond q).1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := I₃) (U := O) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    change mfderiv I₃ I₃ ((P.spatial : S → Vec3) ∘ inc) q v =
      mfderiv I₃ I₃ ((P.spatial : S → Vec3) ∘ inc) q w
    rw [der]
    exact congrArg (mfderiv I₃ I₃ (P.spatial : S → Vec3) (inc q)) vw
  have coords (A : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ) (q : O) :
      formCoordinates e (restrictForm O A) (e q) = formCoordinates P.spatial A (P.spatial q.val) := by
    have back : e.symm (e q) = q := e.left_inv (pe q)
    have original : P.spatial.symm (P.spatial q.val) = q.val := P.spatial.left_inv (cond q).1
    ext i j
    unfold formCoordinates
    rw [back,original]
    change A q.val (mfderiv I₃ I₃ inc q (AtlasChart.field e (basisVec3 i) q))
      (mfderiv I₃ I₃ inc q (AtlasChart.field e (basisVec3 j) q)) = _
    rw [AtlasChart.restrict_field ne P.spatial P.atlas (cond q).1,
      AtlasChart.restrict_field ne P.spatial P.atlas (cond q).1]
  exact marking_of_local_forms P.U P.metric e he (eq_univ_iff_forall.mpr pe) q₀
    (fun q => (cond q).2.2) (restrictForm O h.form) (restrictForm O k)
    (fun q v hv => data.positive q.val _ (fun z => hv ((inclInj q) (z.trans (map_zero _).symm))))
    (by
      intro q
      rw [coords,coords]
      exact P.forms _ (cond q).2.1 (cond q).2.2)

/-- Two arbitrary coordinate realizations of the abstract data are related
by a genuine local isometry of their smooth Lorentzian manifolds, over every
point of their overlap. Its tangent map preserves the chosen unit normal. -/
theorem LocalDevelopment.compare_on_overlap {r : S} (P : LocalDevelopment h k p)
    (Q : LocalDevelopment h k r) (data : SmoothVacuumData h k) (s : S)
    (ps : s ∈ P.spatialPatch) (qs : s ∈ Q.spatialPatch) :
    let O := P.spatialPatch ⊓ Q.spatialPatch
    let z : O := ⟨s,ps,qs⟩
    ∃ (m : EmbeddedDevelopment.SpacelikeMarking P.metric O) (n : EmbeddedDevelopment.SpacelikeMarking Q.metric O)
      (F : OpenPartialHomeomorph P.U Q.U),
      (∀ q, (m.map q).val = initialSlice (P.spatial q.val) ∧ m.normal q = basisVec4 0) ∧
      (∀ q, (n.map q).val = initialSlice (Q.spatial q.val) ∧ n.normal q = basisVec4 0) ∧
      m.map z ∈ F.source ∧ P.metric.IsLocalIsometry Q.metric F ∧
      EmbeddedDevelopment.PreservesMarkingAt m n F z := by
  let O := P.spatialPatch ⊓ Q.spatialPatch
  let z : O := ⟨s,ps,qs⟩
  obtain ⟨m,mp,mn,mh,mk⟩ := P.markingOn data O z inf_le_left
  obtain ⟨n,np,nn,nh,nk⟩ := Q.markingOn data O z inf_le_right
  obtain ⟨F,pF,iso,mark,_⟩ := EmbeddedDevelopment.marked_vacuum_developments_locally_isometric m n
    P.vacuum Q.vacuum z (fun q v w => (mh q v w).trans (nh q v w).symm) (restrictForm O k) mk nk
  exact ⟨m,n,F,(fun q => ⟨mp q,mn q⟩),(fun q => ⟨np q,nn q⟩),pF,iso,mark⟩

end TruthMines.VacuumTrappedSurfaces.GlobalExistence

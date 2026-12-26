module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Metric and divergence on a genuine compact domain in a smooth slice

A codimension-zero smooth embedding from a manifold with boundary into a
boundaryless manifold pulls back both the metric and a genuine vector
field. The coordinate divergence of the actual pulled-back metric and
vector agrees at every interior point. The proof uses actual immersion
charts; after a linear coordinate change they have the same coordinates.
No independent local Jacobian or divergence identity is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle IsManifold ManifoldDivergence
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian
variable {m : ℕ} {B S : Type*}
local notation "Euc" => EuclideanSpace ℝ (Fin (m+1))
local notation "J" => 𝓡∂ (m+1)
local notation "I" => 𝓘(ℝ,Euc)
variable [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (m+1)) B] [IsManifold J ∞ B]
  [TopologicalSpace S] [ChartedSpace Euc S] [IsManifold I ∞ S]

namespace SpacelikeMarking

/-- A genuine smooth codimension-zero domain of a slice. Dimension equality
is in the actual underlying Euclidean model spaces; all boundary points
are genuine points of the half-space manifold, not a chosen boundary set. -/
structure SmoothSliceDomain (B S : Type*)
    [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (m+1)) B] [IsManifold J ∞ B]
    [TopologicalSpace S] [ChartedSpace Euc S] [IsManifold I ∞ S] where
  map : B → S
  embedded : Manifold.IsSmoothEmbedding J I ∞ map

namespace SmoothSliceDomain
variable (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric I S)

/-- In equal dimension a genuine smooth immersion has invertible derivative,
including its full tangent derivative at a boundary point. -/
theorem derivative_invertible (p : B) : (mfderiv J I A.map p).IsInvertible := by
  have hi := A.embedded.isImmersion.mfderiv_injective (by simp) p
  let L := (mfderiv J I A.map p).toLinearMap
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let e := (LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv
  exact ⟨e,by rfl⟩

/-- The actual covariant pullback of the metric along the domain map. -/
def inducedForm (p : B) : TangentSpace J p →L[ℝ] TangentSpace J p →L[ℝ] ℝ :=
  (h.form (A.map p)).bilinearComp (mfderiv J I A.map p) (mfderiv J I A.map p)

/-- Smoothness of the metric pullback follows from its actual coordinate
linear maps, which themselves depend smoothly on the genuine derivative. -/
theorem inducedForm_smooth : ContMDiff J (J.prod 𝓘(ℝ,Euc →L[ℝ] Euc →L[ℝ] ℝ)) ∞
    (fun p => TotalSpace.mk' (Euc →L[ℝ] Euc →L[ℝ] ℝ) p (A.inducedForm h p)) := by
  intro p
  rw [Bundle.contMDiffAt_section]
  let t := trivializationAt Euc (TangentSpace J) p
  let u := trivializationAt Euc (TangentSpace I) (A.map p)
  let C := fun q : B => ContinuousLinearMap.inCoordinates Euc (TangentSpace I)
    (Euc →L[ℝ] ℝ) (fun r : S => TangentSpace I r →L[ℝ] ℝ)
    (A.map p) (A.map q) (A.map p) (A.map q) (h.form (A.map q))
  let L := inTangentCoordinates J I id A.map (mfderiv J I A.map) p
  have hC : ContMDiffAt J 𝓘(ℝ,Euc →L[ℝ] Euc →L[ℝ] ℝ) ∞ C p := by
    have h₁ := (contMDiffAt_hom_bundle.mp (h.smooth_form (A.map p))).2
    exact h₁.comp p A.embedded.contMDiff.contMDiffAt
  have hL : ContMDiffAt J 𝓘(ℝ,Euc →L[ℝ] Euc) ∞ L p :=
    A.embedded.contMDiff.contMDiffAt.mfderiv_const (m := ∞) (by simp)
  have e : ContMDiffAt J 𝓘(ℝ,Euc →L[ℝ] Euc →L[ℝ] ℝ) ∞
      (fun q => (C q).bilinearComp (L q) (L q)) p := by
    unfold ContinuousLinearMap.bilinearComp
    have h₁ := hC.clm_comp hL
    have h₂ := ((ContinuousLinearMap.flipₗᵢ ℝ Euc Euc ℝ).toContinuousLinearEquiv.contDiff.contMDiffAt).comp p h₁
    have h₃ := h₂.clm_comp hL
    exact ((ContinuousLinearMap.flipₗᵢ ℝ Euc Euc ℝ).toContinuousLinearEquiv.contDiff.contMDiffAt).comp p h₃
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Euc (TangentSpace J) p),
    A.embedded.contMDiff.continuous.continuousAt.eventually
      (u.open_baseSet.mem_nhds (mem_baseSet_trivializationAt Euc (TangentSpace I) (A.map p)))] with q hq hu
  ext a b
  change (ContinuousLinearMap.inCoordinates Euc (TangentSpace J) (Euc →L[ℝ] ℝ)
    (fun r : B => TangentSpace J r →L[ℝ] ℝ) p q p q (A.inducedForm h q)) a b = _
  rw [inCoordinates_apply_eq₂ hq hq (show q ∈ (trivializationAt ℝ (fun _ : B => ℝ) p).baseSet from trivial)]
  simp only [C,ContinuousLinearMap.bilinearComp_apply]
  rw [inCoordinates_apply_eq₂ hu hu (show A.map q ∈ (trivializationAt ℝ (fun _ : S => ℝ) (A.map p)).baseSet from trivial)]
  let eJ := t.continuousLinearEquivAt ℝ q hq
  let eI := u.continuousLinearEquivAt ℝ (A.map q) hu
  have hl (v : Euc) : L q v = eI (mfderiv J I A.map q (eJ.symm v)) := by
    unfold L inTangentCoordinates
    rw [inCoordinates_eq hq hu]
    rfl
  rw [hl a,hl b]
  simp [t,u,eJ,eI,Trivialization.symm_continuousLinearEquivAt_eq',Trivialization.symmL_apply,
    A.inducedForm]

/-- The induced metric is the true pullback; positivity, nondegeneracy and
smoothness are inherited, not included in the domain data. -/
def inducedMetric : PseudoRiemannianMetric J B where
  form := A.inducedForm h
  smooth_form := A.inducedForm_smooth h
  symmetric p u v := h.symmetric _ _ _
  nondegenerate p := by
    intro u v e
    apply (A.derivative_invertible p).injective
    apply h.eq_of_form_eq
    intro w
    obtain ⟨z,hz⟩ := (A.derivative_invertible p).surjective w
    rw [← hz]
    exact congrArg (fun K : TangentSpace J p →L[ℝ] ℝ => K z) e

theorem inducedMetric_riemannian (hh : ∀ p : S, ∀ v : TangentSpace I p, v ≠ 0 → 0 < h.form p v v) :
    IsRiemannian (A.inducedMetric h) := by
  intro p v hv
  exact hh (A.map p) _ (fun hz => hv ((A.derivative_invertible p).injective (by simpa using hz)))

/-- The native pullback vector field uses the actual inverse derivative. -/
def pullbackVector (Y : PseudoRiemannianMetric.TangentField I S) :
    PseudoRiemannianMetric.TangentField J B := VectorField.mpullback J I A.map Y

theorem pullbackVector_smooth (Y : PseudoRiemannianMetric.TangentField I S)
    (hY : ContMDiff I I.tangent ∞ (T% Y)) : ContMDiff J J.tangent ∞ (T% (A.pullbackVector Y)) :=
  ContMDiff.mpullback_vectorField hY A.embedded.contMDiff A.derivative_invertible (by simp)

theorem push_pullbackVector (Y : PseudoRiemannianMetric.TangentField I S) (p : B) :
    mfderiv J I A.map p (A.pullbackVector Y p) = Y (A.map p) :=
  (A.derivative_invertible p).self_apply_inverse _

/-- Actual metric pairing commutes with the domain embedding and vector
pullback, for every tangent direction including the boundary unit normal. -/
theorem inducedMetric_pair_pullback (Y : PseudoRiemannianMetric.TangentField I S)
    (p : B) (v : TangentSpace J p) :
    (A.inducedMetric h).form p (A.pullbackVector Y p) v = h.form (A.map p) (Y (A.map p)) (mfderiv J I A.map p v) := by
  change h.form (A.map p) (mfderiv J I A.map p (A.pullbackVector Y p)) (mfderiv J I A.map p v) = _
  rw [A.push_pullbackVector Y p]



/-- Equal-dimensional immersion charts can be chosen with literally the
same extended coordinates on the domain and the smooth ambient slice. -/
private theorem exists_identity_charts (p : B) :
    ∃ c : OpenPartialHomeomorph B (EuclideanHalfSpace (m+1)), c ∈ IsManifold.maximalAtlas J ∞ B ∧ p ∈ c.source ∧
      ∃ d : OpenPartialHomeomorph S Euc, d ∈ IsManifold.maximalAtlas I ∞ S ∧
        (∀ q ∈ c.source, A.map q ∈ d.source ∧ d (A.map q) = (c.extend J) q) := by
  let e := A.embedded.isImmersion p
  let c := e.domChart
  let d₀ := e.codChart
  let P : Euc →L[ℝ] Euc := e.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc e.complement)
  have hinj : Function.Injective P := e.equiv.injective.comp (by intro x y e; exact congrArg Prod.fst e)
  have hsurj : Function.Surjective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  let L := (LinearEquiv.ofBijective P.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv
  let d := d₀.trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨c,e.domChart_mem_maximalAtlas,e.mem_domChart_source,d,?_,?_⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      exact (L.symm.contDiff.contDiffAt.contMDiffAt.comp q
        (contMDiffAt_of_mem_maximalAtlas e.codChart_mem_maximalAtlas hq.1)).contMDiffWithinAt
    · intro z hz
      have hz' : L z ∈ d₀.target := hz.2
      exact ((contMDiffAt_symm_of_mem_maximalAtlas e.codChart_mem_maximalAtlas hz').comp z
        L.contDiff.contDiffAt.contMDiffAt).contMDiffWithinAt
  · intro q hq
    refine ⟨⟨e.source_subset_preimage_source hq,trivial⟩,?_⟩
    have hq' : q ∈ (c.extend J).source := by simpa
    have e' := e.writtenInCharts ((c.extend J).map_source hq')
    change (d₀.extend I) (A.map ((c.extend J).symm ((c.extend J) q))) = _ at e'
    rw [(c.extend J).left_inv hq'] at e'
    change d₀ (A.map q) = L ((c.extend J) q) at e'
    change L.symm (d₀ (A.map q)) = _
    rw [e',L.symm_apply_apply]

/-- Intrinsic divergence is preserved under the actual domain pullback at
every interior point. Because the immersion has equal dimensions, maximal
atlas charts can be arranged to have identical coordinates, so the genuine
volume density and vector coordinate fields agree in a neighborhood. -/
theorem metricDivergence_pullback [T2Space B] [T2Space S]
    (Y : PseudoRiemannianMetric.TangentField I S) (hY : ContMDiff I I.tangent ∞ (T% Y))
    (p : B) (hp : J.IsInteriorPoint p) :
    metricDivergence (A.inducedMetric h) (A.pullbackVector Y) p = metricDivergence h Y (A.map p) := by
  obtain ⟨c,hc,hpc,d,hd,hmatch⟩ := A.exists_identity_charts p
  have hdq := (hmatch p hpc).1
  let y := (c.extend J) p
  have hy : y ∈ (c.extend J).target := (c.extend J).map_source (by simpa)
  have hrange : range J ∈ 𝓝 y := range_mem_nhds_isInteriorPoint hp
  have htgt : (c.extend J).target ∈ 𝓝 y :=
    (extend_target_eventuallyEq_range (I := J) c hy).mem_iff.mpr hrange
  have hint : y ∈ interior (range J) := mem_interior_iff_mem_nhds.mpr hrange
  let V := (c.extend J).target ∩ interior (range J)
  have hyV : y ∈ V := ⟨hy,hint⟩
  have hnear : V ∈ 𝓝 y := inter_mem htgt (isOpen_interior.mem_nhds hint)
  have hV (z : Euc) (hz : z ∈ V) : V ∈ 𝓝 z := by
    have hr := mem_interior_iff_mem_nhds.mp hz.2
    exact inter_mem ((extend_target_eventuallyEq_range (I := J) c hz.1).mem_iff.mpr hr)
      (isOpen_interior.mem_nhds hz.2)
  have coord_source (z : Euc) (hz : z ∈ V) : (c.extend J).symm z ∈ c.source := by
    rw [← c.extend_source (I := J)]
    exact (c.extend J).map_target hz.1
  have inv_eq (z : Euc) (hz : z ∈ V) : A.map ((c.extend J).symm z) = d.symm z := by
    have h := hmatch ((c.extend J).symm z) (coord_source z hz)
    rw [(c.extend J).right_inv hz.1] at h
    exact (d.left_inv h.1).symm.trans (congrArg d.symm h.2)
  have hdtarget (z : Euc) (hz : z ∈ V) : z ∈ d.target := by
    have e := hmatch ((c.extend J).symm z) (coord_source z hz)
    rw [(c.extend J).right_inv hz.1] at e
    rw [← e.2]
    exact d.map_source e.1
  have eqinvDeriv (z : Euc) (hz : z ∈ V) :
      (mfderiv J I A.map ((c.extend J).symm z)).comp
        (mfderivWithin I J (c.extend J).symm (range J) z) =
      mfderiv I I (d.symm : Euc → S) z := by
    have hsym := (contMDiffWithinAt_extend_symm_range hc hz.1).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hz.2)
    have e := mfderiv_comp z (A.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (hsym.mdifferentiableAt (by simp))
    have he : A.map ∘ (c.extend J).symm =ᶠ[𝓝 z] (d.symm : Euc → S) := by
      filter_upwards [hV z hz] with r hr
      exact inv_eq r hr
    rwa [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2),← e,he.mfderiv_eq]
  have eqgram (z : Euc) (hz : z ∈ V) : chartGram (A.inducedMetric h) c z = chartGram h d z := by
    ext i j
    change h.form (A.map ((c.extend J).symm z))
      (mfderiv J I A.map ((c.extend J).symm z) (mfderivWithin I J (c.extend J).symm (range J) z (EuclideanSpace.single i 1)))
      (mfderiv J I A.map ((c.extend J).symm z) (mfderivWithin I J (c.extend J).symm (range J) z (EuclideanSpace.single j 1))) = _
    have ei := congrArg (fun T : Euc →L[ℝ] Euc => T (EuclideanSpace.single i 1)) (eqinvDeriv z hz)
    have ej := congrArg (fun T : Euc →L[ℝ] Euc => T (EuclideanSpace.single j 1)) (eqinvDeriv z hz)
    change _ = h.form (d.symm z) (mfderivWithin I I d.symm (range I) z (EuclideanSpace.single i 1))
      (mfderivWithin I I d.symm (range I) z (EuclideanSpace.single j 1))
    simp only [ContinuousLinearMap.comp_apply] at ei ej
    rw [inv_eq z hz,ei,ej,show range I = univ by simp,mfderivWithin_univ]
  have eqvec (z : Euc) (hz : z ∈ V) : chartVecCoord c (A.pullbackVector Y) z = chartVecCoord d Y z := by
    let q := (c.extend J).symm z
    have hq := coord_source z hz
    have he : (d ∘ A.map) =ᶠ[𝓝 q] (c.extend J : B → Euc) := by
      filter_upwards [c.open_source.mem_nhds hq] with r hr
      exact (hmatch r hr).2
    have ch := mfderiv_comp q
      ((contMDiffAt_of_mem_maximalAtlas hd (hmatch q hq).1).mdifferentiableAt (by simp))
      (A.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    rw [he.mfderiv_eq] at ch
    have e := congrArg (fun T : TangentSpace J q →L[ℝ] Euc => T (A.pullbackVector Y q)) ch
    simp only [ContinuousLinearMap.comp_apply,A.push_pullbackVector] at e
    change mfderiv J I (c.extend J) q (A.pullbackVector Y q) =
      mfderiv I I (d : S → Euc) (d.symm z) (Y (d.symm z))
    rwa [inv_eq z hz] at e
  have hdensity : chartVolumeDensity (A.inducedMetric h) c =ᶠ[𝓝 y] chartVolumeDensity h d := by
    filter_upwards [hnear] with z hz
    unfold chartVolumeDensity
    rw [eqgram z hz]
  have hvec : chartVecCoord c (A.pullbackVector Y) =ᶠ[𝓝 y] chartVecCoord d Y := by
    filter_upwards [hnear] with z hz
    exact eqvec z hz
  have hcoord : (d.extend I) (A.map p) = y := (hmatch p hpc).2
  rw [metricDivergence_eq_chartDivergence admissibleModel_halfSpace (A.inducedMetric h) hc
    ((A.pullbackVector_smooth Y hY).of_le (by simp)) hpc,
    metricDivergence_eq_chartDivergence admissibleModel_boundaryless h hd (hY.of_le (by simp)) hdq]
  unfold chartDivergence
  rw [hcoord,show (c.extend J) p = y from rfl,hdensity.eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderivWithin_of_mem_nhds hrange,show range I = univ by simp,fderivWithin_univ]
  have he : (fun z => chartVolumeDensity (A.inducedMetric h) c z * chartVecCoord c (A.pullbackVector Y) z i)
      =ᶠ[𝓝 y] fun z => chartVolumeDensity h d z * chartVecCoord d Y z i := by
    filter_upwards [hdensity,hvec] with z hz hv
    rw [hz,hv]
  rw [he.fderiv_eq]

end SmoothSliceDomain
end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

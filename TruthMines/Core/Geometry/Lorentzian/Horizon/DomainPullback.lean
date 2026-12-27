module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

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
open Set Filter Bundle FiberBundle IsManifold
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian
open ManifoldDivergence
variable {m : ℕ} {B S : Type*}
variable [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (m+1)) B] [IsManifold (𝓡∂ (m+1)) ∞ B]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) S] [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) ∞ S]

namespace SpacelikeMarking

/-- A genuine smooth codimension-zero domain of a slice. Dimension equality
is in the actual underlying Euclidean model spaces; all boundary points
are genuine points of the half-space manifold, not a chosen boundary set. -/
structure SmoothSliceDomain (B S : Type*)
    [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (m+1)) B] [IsManifold (𝓡∂ (m+1)) ∞ B]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) S] [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) ∞ S] where
  map : B → S
  embedded : Manifold.IsSmoothEmbedding (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) ∞ map

namespace SmoothSliceDomain
variable (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S)

/-- In equal dimension a genuine smooth immersion has invertible derivative,
including its full tangent derivative at a boundary point. -/
theorem derivative_invertible (A : SmoothSliceDomain (m := m) B S) (p : B) : (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p).IsInvertible := by
  have hi := (SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).isImmersion.mfderiv_injective (by simp) p
  let L := (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p).toLinearMap
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let e := (LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv
  exact ⟨e,by rfl⟩

/-- The actual covariant pullback of the metric along the domain map. -/
def inducedForm (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) (p : B) : TangentSpace (𝓡∂ (m+1)) p →L[ℝ] TangentSpace (𝓡∂ (m+1)) p →L[ℝ] ℝ :=
  (h.form ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p)).bilinearComp (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p)

/-- Smooth families of continuous bilinear forms may be composed with a smooth family of linear maps. -/
private theorem smooth_bilinearComp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : B → V →L[ℝ] V →L[ℝ] ℝ) (L : B → V →L[ℝ] V) (p : B)
    (hC : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ) ∞ C p)
    (hL : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V →L[ℝ] V) ∞ L p) :
    ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ) ∞
      (fun q => (C q).bilinearComp (L q) (L q)) p := by
  let flip : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf (x : V →L[ℝ] V →L[ℝ] ℝ) : ContMDiffAt 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ)
      𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ) ∞ flip x := by
    have hd : ContDiff ℝ ∞ (fun y : V →L[ℝ] V →L[ℝ] ℝ => flip y) := by
      fun_prop
    exact hd.contDiffAt.contMDiffAt
  have h₁ : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ) ∞
      (fun q => (C q).comp (L q)) p := hC.clm_comp hL
  have h₂ : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ) ∞
      (fun q => ((C q).comp (L q)).flip) p := (hf _).comp p h₁
  have h₃ : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ) ∞
      (fun q => (((C q).comp (L q)).flip).comp (L q)) p := h₂.clm_comp hL
  exact (hf _).comp p h₃

/-- Smoothness of the metric pullback follows from its actual coordinate
linear maps, which themselves depend smoothly on the genuine derivative. -/
theorem inducedForm_smooth (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) : ContMDiff (𝓡∂ (m+1)) ((𝓡∂ (m+1)).prod 𝓘(ℝ,(EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] ℝ)) ∞
    (fun p => TotalSpace.mk' ((EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] ℝ) p (A.inducedForm h p)) := by
  intro p
  rw [Bundle.contMDiffAt_section]
  let t := trivializationAt (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓡∂ (m+1))) p
  let u := trivializationAt (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p)
  let C := fun q : B => ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))))
    ((EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] ℝ) (fun r : S => TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) r →L[ℝ] ℝ)
    ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) (h.form ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q))
  let L := inTangentCoordinates (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) id (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A)) p
  have hC : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,(EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] ℝ) ∞ C p := by
    have h₁ := ((contMDiffAt_hom_bundle _).mp (h.smooth_form ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p))).2
    exact h₁.comp p (SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).contMDiff.contMDiffAt
  have hL : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,(EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m+1)))) ∞ L p :=
    (SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).contMDiff.contMDiffAt.mfderiv_const (m := ∞) (by simp)
  have e := smooth_bilinearComp C L p hC hL
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓡∂ (m+1))) p),
    (SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).contMDiff.continuous.continuousAt.eventually
      (u.open_baseSet.mem_nhds (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p)))] with q hq hu
  ext a b
  change (ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓡∂ (m+1))) ((EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] ℝ)
    (fun r : B => TangentSpace (𝓡∂ (m+1)) r →L[ℝ] ℝ) p q p q (A.inducedForm h q)) a b = _
  rw [inCoordinates_apply_eq₂ hq hq (show q ∈ (trivializationAt ℝ (fun _ : B => ℝ) p).baseSet from trivial)]
  simp only [C,ContinuousLinearMap.bilinearComp_apply]
  rw [inCoordinates_apply_eq₂ hu hu (show (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q ∈ (trivializationAt ℝ (fun _ : S => ℝ) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p)).baseSet from trivial)]
  let eJ := t.continuousLinearEquivAt ℝ q hq
  let eI := u.continuousLinearEquivAt ℝ ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) hu
  have hl (v : (EuclideanSpace ℝ (Fin (m+1)))) : L q v = eI (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q (eJ.symm v)) := by
    unfold L inTangentCoordinates
    change (ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓡∂ (m+1))) (EuclideanSpace ℝ (Fin (m+1)))
      (TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) p q ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q)
      (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q)) v = _
    have hq' : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓡∂ (m+1))) p).baseSet := hq
    have hu' : (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q ∈ (trivializationAt (EuclideanSpace ℝ (Fin (m+1))) (TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p)).baseSet := hu
    rw [ContinuousLinearMap.inCoordinates_eq hq' hu']
    rfl
  rw [hl a,hl b]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,LinearMap.id_coe,id_eq]
  have tj (v : (EuclideanSpace ℝ (Fin (m+1)))) : t.symm q v = eJ.symm v := by
    rw [← Trivialization.symmL_apply (R := ℝ) t hq,
      ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t hq]
    rfl
  have ti (v : (EuclideanSpace ℝ (Fin (m+1)))) : u.symm ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) v = eI.symm v := by
    rw [← Trivialization.symmL_apply (R := ℝ) u hu,
      ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) u hu]
    rfl
  change A.inducedForm h q (t.symm q a) (t.symm q b) =
    h.form ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) (u.symm ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) (eI (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q (eJ.symm a))))
      (u.symm ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) (eI (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q (eJ.symm b))))
  rw [tj,tj,ti,ti]
  rw [eI.symm_apply_apply,eI.symm_apply_apply]
  rfl

/-- The induced metric is the true pullback; positivity, nondegeneracy and
smoothness are inherited, not included in the domain data. -/
def inducedMetric (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) : PseudoRiemannianMetric (𝓡∂ (m+1)) B where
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
    exact congrArg (fun K : TangentSpace (𝓡∂ (m+1)) p →L[ℝ] ℝ => K z) e

theorem inducedMetric_riemannian (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) (hh : ∀ p : S, ∀ v : TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) p, v ≠ 0 → 0 < h.form p v v) :
    IsRiemannian (A.inducedMetric h) := by
  intro p v hv
  exact hh ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) _ (fun hz => hv ((A.derivative_invertible p).injective (by simpa using hz)))

/-- The native pullback vector field uses the actual inverse derivative. -/
def pullbackVector (A : SmoothSliceDomain (m := m) B S) (Y : PseudoRiemannianMetric.TangentField (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) :
    PseudoRiemannianMetric.TangentField (𝓡∂ (m+1)) B := VectorField.mpullback (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) Y

theorem pullbackVector_smooth (A : SmoothSliceDomain (m := m) B S) (Y : PseudoRiemannianMetric.TangentField (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S)
    (hY : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) ((𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))).tangent ∞ (T% Y)) : ContMDiff (𝓡∂ (m+1)) ((𝓡∂ (m+1))).tangent ∞ (T% (A.pullbackVector Y)) :=
  ContMDiff.mpullback_vectorField hY (SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).contMDiff A.derivative_invertible (by simp)

theorem push_pullbackVector (A : SmoothSliceDomain (m := m) B S) (Y : PseudoRiemannianMetric.TangentField (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) (p : B) :
    mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p (A.pullbackVector Y p) = Y ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) :=
  (A.derivative_invertible p).self_apply_inverse _

/-- Actual metric pairing commutes with the domain embedding and vector
pullback, for every tangent direction including the boundary unit normal. -/
theorem inducedMetric_pair_pullback (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) (Y : PseudoRiemannianMetric.TangentField (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S)
    (p : B) (v : TangentSpace (𝓡∂ (m+1)) p) :
    (A.inducedMetric h).form p (A.pullbackVector Y p) v = h.form ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) (Y ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p)) (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p v) := by
  change h.form ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p (A.pullbackVector Y p)) (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p v) = _
  rw [A.push_pullbackVector Y p]



/-- Equal-dimensional immersion charts can be chosen with literally the
same extended coordinates on the domain and the smooth ambient slice. -/
private theorem exists_identity_charts (A : SmoothSliceDomain (m := m) B S) (p : B) :
    ∃ c : OpenPartialHomeomorph B (EuclideanHalfSpace (m+1)), c ∈ IsManifold.maximalAtlas (𝓡∂ (m+1)) ∞ B ∧ p ∈ c.source ∧
      ∃ d : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (m+1))), d ∈ IsManifold.maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) ∞ S ∧
        (∀ q ∈ c.source, (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q ∈ d.source ∧ d ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) = (c.extend (𝓡∂ (m+1))) q) := by
  let e := (SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).isImmersion.isImmersionAt p
  let c := e.domChart
  let d₀ := e.codChart
  let P : (EuclideanSpace ℝ (Fin (m+1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m+1))) := e.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (m+1))) e.complement)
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
    have hq' : q ∈ (c.extend (𝓡∂ (m+1))).source := by simpa
    have e' := e.writtenInCharts ((c.extend (𝓡∂ (m+1))).map_source hq')
    change (d₀.extend (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ((c.extend (𝓡∂ (m+1))).symm ((c.extend (𝓡∂ (m+1))) q))) = _ at e'
    rw [(c.extend (𝓡∂ (m+1))).left_inv hq'] at e'
    change d₀ ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q) = L ((c.extend (𝓡∂ (m+1))) q) at e'
    change L.symm (d₀ ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q)) = _
    rw [e',L.symm_apply_apply]

/-- Intrinsic divergence is preserved under the actual domain pullback at
every interior point. Because the immersion has equal dimensions, maximal
atlas charts can be arranged to have identical coordinates, so the genuine
volume density and vector coordinate fields agree in a neighborhood. -/
theorem metricDivergence_pullback (A : SmoothSliceDomain (m := m) B S) (h : PseudoRiemannianMetric (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) [T2Space B] [T2Space S]
    (Y : PseudoRiemannianMetric.TangentField (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) S) (hY : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) ((𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))).tangent ∞ (T% Y))
    (p : B) (hp : (𝓡∂ (m+1)).IsInteriorPoint p) :
    metricDivergence (A.inducedMetric h) (A.pullbackVector Y) p = metricDivergence h Y ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) := by
  obtain ⟨c,hc,hpc,d,hd,hmatch⟩ := A.exists_identity_charts p
  have hdq := (hmatch p hpc).1
  let y := (c.extend (𝓡∂ (m+1))) p
  have hy : y ∈ (c.extend (𝓡∂ (m+1))).target := (c.extend (𝓡∂ (m+1))).map_source (by simpa)
  have hcd : c.MDifferentiable (𝓡∂ (m+1)) (𝓡∂ (m+1)) := ⟨
    fun q hq => ((contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun q hq => ((contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have hint0 := ((contMDiffAt_of_mem_maximalAtlas hc hpc).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (hcd.mfderiv_surjective hpc) hp
  have hint : y ∈ interior (range (𝓡∂ (m+1))) := by
    change (𝓡∂ (m+1)) (c p) ∈ interior (range (𝓡∂ (m+1)))
    simpa only [ModelWithCorners.IsInteriorPoint,extChartAt_self_apply] using hint0
  have hrange : range (𝓡∂ (m+1)) ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hint
  have htgt : (c.extend (𝓡∂ (m+1))).target ∈ 𝓝 y := by
    filter_upwards [hrange,(extend_target_eventuallyEq_range (I := (𝓡∂ (m+1))) c hy).mem_iff] with z hz he
    exact he.mpr hz
  let V := (c.extend (𝓡∂ (m+1))).target ∩ interior (range (𝓡∂ (m+1)))
  have hnear : V ∈ 𝓝 y := inter_mem htgt (isOpen_interior.mem_nhds hint)
  have hV (z : (EuclideanSpace ℝ (Fin (m+1)))) (hz : z ∈ V) : V ∈ 𝓝 z := by
    have hr := mem_interior_iff_mem_nhds.mp hz.2
    have ht : (c.extend (𝓡∂ (m+1))).target ∈ 𝓝 z := by
      filter_upwards [hr,(extend_target_eventuallyEq_range (I := (𝓡∂ (m+1))) c hz.1).mem_iff] with r hr he
      exact he.mpr hr
    exact inter_mem ht (isOpen_interior.mem_nhds hz.2)
  have coord_source (z : (EuclideanSpace ℝ (Fin (m+1)))) (hz : z ∈ V) : (c.extend (𝓡∂ (m+1))).symm z ∈ c.source := by
    rw [← c.extend_source (I := (𝓡∂ (m+1)))]
    exact (c.extend (𝓡∂ (m+1))).map_target hz.1
  have inv_eq (z : (EuclideanSpace ℝ (Fin (m+1)))) (hz : z ∈ V) : (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ((c.extend (𝓡∂ (m+1))).symm z) = d.symm z := by
    have h := hmatch ((c.extend (𝓡∂ (m+1))).symm z) (coord_source z hz)
    rw [(c.extend (𝓡∂ (m+1))).right_inv hz.1] at h
    exact (d.left_inv h.1).symm.trans (congrArg d.symm h.2)
  have hdtarget (z : (EuclideanSpace ℝ (Fin (m+1)))) (hz : z ∈ V) : z ∈ d.target := by
    have e := hmatch ((c.extend (𝓡∂ (m+1))).symm z) (coord_source z hz)
    rw [(c.extend (𝓡∂ (m+1))).right_inv hz.1] at e
    rw [← e.2]
    exact d.map_source e.1
  have eqinvDeriv (z : (EuclideanSpace ℝ (Fin (m+1)))) (hz : z ∈ V) :
      (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ((c.extend (𝓡∂ (m+1))).symm z)).comp
        (mfderivWithin (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓡∂ (m+1)) (c.extend (𝓡∂ (m+1))).symm (range (𝓡∂ (m+1))) z) =
      mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (d.symm : (EuclideanSpace ℝ (Fin (m+1))) → S) z := by
    have hsym := (contMDiffWithinAt_extend_symm_range hc hz.1).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hz.2)
    have e := mfderiv_comp z ((SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (hsym.mdifferentiableAt (by simp))
    have he : (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ∘ (c.extend (𝓡∂ (m+1))).symm =ᶠ[𝓝 z] (d.symm : (EuclideanSpace ℝ (Fin (m+1))) → S) := by
      filter_upwards [hV z hz] with r hr
      exact inv_eq r hr
    rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2),← e,he.mfderiv_eq]
    rfl
  have eqgram (z : (EuclideanSpace ℝ (Fin (m+1)))) (hz : z ∈ V) : chartGram (A.inducedMetric h) c z = chartGram h d z := by
    ext i j
    change h.form ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ((c.extend (𝓡∂ (m+1))).symm z))
      (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ((c.extend (𝓡∂ (m+1))).symm z) (mfderivWithin (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓡∂ (m+1)) (c.extend (𝓡∂ (m+1))).symm (range (𝓡∂ (m+1))) z (EuclideanSpace.single i 1)))
      (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ((c.extend (𝓡∂ (m+1))).symm z) (mfderivWithin (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓡∂ (m+1)) (c.extend (𝓡∂ (m+1))).symm (range (𝓡∂ (m+1))) z (EuclideanSpace.single j 1))) = _
    have ev (v : TangentSpace (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) z) :
        mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) ((c.extend (𝓡∂ (m+1))).symm z)
          (mfderivWithin (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓡∂ (m+1)) (c.extend (𝓡∂ (m+1))).symm (range (𝓡∂ (m+1))) z v) =
        mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (d.symm : (EuclideanSpace ℝ (Fin (m+1))) → S) z v :=
      DFunLike.congr_fun (eqinvDeriv z hz) v
    have ei := ev (EuclideanSpace.single i 1)
    have ej := ev (EuclideanSpace.single j 1)
    change _ = h.form (d.symm z) (mfderivWithin (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) d.symm (range (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) z (EuclideanSpace.single i 1))
      (mfderivWithin (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) d.symm (range (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) z (EuclideanSpace.single j 1))
    rw [ei,ej,inv_eq z hz,show range (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) = univ by simp,mfderivWithin_univ]
  have eqvec (z : (EuclideanSpace ℝ (Fin (m+1)))) (hz : z ∈ V) : chartVecCoord c (A.pullbackVector Y) z = chartVecCoord d Y z := by
    let q := (c.extend (𝓡∂ (m+1))).symm z
    have hq := coord_source z hz
    have he : (d ∘ (SmoothSliceDomain.map (m := m) (B := B) (S := S) A)) =ᶠ[𝓝 q] (c.extend (𝓡∂ (m+1)) : B → (EuclideanSpace ℝ (Fin (m+1)))) := by
      filter_upwards [c.open_source.mem_nhds hq] with r hr
      exact (hmatch r hr).2
    have ch := mvfderiv_comp_apply q
      ((contMDiffAt_of_mem_maximalAtlas hd (hmatch q hq).1).mdifferentiableAt (by simp))
      ((SmoothSliceDomain.embedded (m := m) (B := B) (S := S) A).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (A.pullbackVector Y q)
    have e : mvfderiv (𝓡∂ (m+1)) (c.extend (𝓡∂ (m+1))) q (A.pullbackVector Y q) =
        mvfderiv (𝓡∂ (m+1)) (d ∘ (SmoothSliceDomain.map (m := m) (B := B) (S := S) A)) q (A.pullbackVector Y q) :=
      DFunLike.congr_fun (he.mfderiv_eq (I := (𝓡∂ (m+1))) (I' := (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))))).symm _
    have er := e.trans ch
    change mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (c.extend (𝓡∂ (m+1))) q (A.pullbackVector Y q) =
      mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (d : S → (EuclideanSpace ℝ (Fin (m+1)))) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q)
        (mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q (A.pullbackVector Y q)) at er
    rw [A.push_pullbackVector Y q] at er
    change mfderiv (𝓡∂ (m+1)) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (c.extend (𝓡∂ (m+1))) q (A.pullbackVector Y q) =
      mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) (d : S → (EuclideanSpace ℝ (Fin (m+1)))) (d.symm z) (Y (d.symm z))
    have hi : (SmoothSliceDomain.map (m := m) (B := B) (S := S) A) q = d.symm z := inv_eq z hz
    rwa [hi] at er
  have hdensity : chartVolumeDensity (A.inducedMetric h) c =ᶠ[𝓝 y] chartVolumeDensity h d := by
    filter_upwards [hnear] with z hz
    unfold chartVolumeDensity
    rw [eqgram z hz]
  have hvec : chartVecCoord c (A.pullbackVector Y) =ᶠ[𝓝 y] chartVecCoord d Y := by
    filter_upwards [hnear] with z hz
    exact eqvec z hz
  have hcoord : (d.extend (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))))) ((SmoothSliceDomain.map (m := m) (B := B) (S := S) A) p) = y := (hmatch p hpc).2
  rw [metricDivergence_eq_chartDivergence admissibleModel_halfSpace (A.inducedMetric h) hc
    ((A.pullbackVector_smooth Y hY).of_le (by simp)) hpc,
    metricDivergence_eq_chartDivergence admissibleModel_boundaryless h hd (hY.of_le (by simp)) hdq]
  unfold chartDivergence
  rw [hcoord,show (c.extend (𝓡∂ (m+1))) p = y from rfl,hdensity.eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderivWithin_of_mem_nhds hrange,show range (𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1)))) = univ by simp,fderivWithin_univ]
  have he : (fun z => chartVolumeDensity (A.inducedMetric h) c z * chartVecCoord c (A.pullbackVector Y) z i)
      =ᶠ[𝓝 y] fun z => chartVolumeDensity h d z * chartVecCoord d Y z i := by
    filter_upwards [hdensity,hvec] with z hz hv
    rw [hz,hv]
  rw [he.fderiv_eq]

end SmoothSliceDomain
end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Induced metric of a genuine spacelike embedding

The pullback is a smooth positive definite bilinear section on the
native tangent bundle. Smoothness is checked in actual moving chart
frames, rather than in a parallel coordinate metric.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)

namespace AtlasChart

/-- Smoothness of a bilinear tangent section follows from smoothness of its
pairings in the genuine coordinate frames. This is the converse to reading
a smooth metric in a chart. -/
theorem bilinearSection_smooth_of_fields
    (B : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (h : ∀ (c : OpenPartialHomeomorph S X), c ∈ IsManifold.maximalAtlas Iₛ ∞ S →
      ∀ s ∈ c.source, ∀ u v : X,
        ContMDiffAt Iₛ 𝓘(ℝ,ℝ) ∞ (fun q => B q (field c u q) (field c v q)) s) :
    ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (B s)) := by
  intro s
  rw [Bundle.contMDiffAt_section]
  let c := chartAt X s
  have hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S := IsManifold.chart_mem_maximalAtlas _
  have sc : s ∈ c.source := mem_chart_source X s
  let C : S → Bilin := fun q =>
    (trivializationAt Bilin (fun s : S => TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
      s ⟨q,B q⟩).2
  have eqC (q : S) (hq : q ∈ c.source) (u v : X) :
      C q u v = B q (field c u q) (field c v q) := by
    have hbase : q ∈ (trivializationAt X (TangentSpace Iₛ) s).baseSet :=
      TangentBundle.trivializationAt_baseSet (I := Iₛ) s ▸ hq
    have coord (w : X) : (trivializationAt X (TangentSpace Iₛ) s).symm q w = field c w q := by
      rw [← Trivialization.symmL_apply (R := ℝ) _ hbase,TangentBundle.symmL_trivializationAt hq]
      change mfderivWithin Iₛ Iₛ c.symm (range Iₛ) (c q) w = _
      rw [show range Iₛ = univ by simp,mfderivWithin_univ,
        ← field_eq_inverse_derivative c hc (c.map_source hq) w,c.left_inv hq]
    change ContinuousLinearMap.inCoordinates X (TangentSpace Iₛ) (X →L[ℝ] ℝ)
      (fun p => TangentSpace Iₛ p →L[ℝ] ℝ) s q s q (B q) u v = _
    rw [inCoordinates_apply_eq₂ hbase hbase
      (show q ∈ (trivializationAt ℝ (fun _ : S => ℝ) s).baseSet from trivial),
      coord u,coord v]
    simp
  have cs : ContDiffOn ℝ ∞ (fun y => C (c.symm y)) c.target := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v y hy
    have hh : ContDiffAt ℝ ∞ (fun z => B (c.symm z)
        (field c u (c.symm z)) (field c v (c.symm z))) y :=
      ((h c hc _ (c.map_target hy) u v).comp y
        (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt
    exact (hh.congr_of_eventuallyEq (by
      filter_upwards [c.open_target.mem_nhds hy] with z hz
      exact eqC (c.symm z) (c.map_target hz) u v)).contDiffWithinAt
  have cd : ContMDiffAt Iₛ 𝓘(ℝ,Bilin) ∞ (fun q => C (c.symm (c q))) s :=
    ((cs.contDiffAt (c.open_target.mem_nhds (c.map_source sc))).contMDiffAt).comp s
      (contMDiffAt_of_mem_maximalAtlas hc sc)
  exact cd.congr_of_eventuallyEq (by
    filter_upwards [c.open_source.mem_nhds sc] with q hq
    exact congrArg C (c.left_inv hq).symm)

end AtlasChart

namespace SpacelikeMarking
variable (m : SpacelikeMarking G X S)

/-- The actual two-covariant pullback of the ambient metric to the
hypersurface's native tangent spaces. -/
def inducedForm (s : S) : TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ :=
  (G.form (m.map s)).bilinearComp (mfderiv Iₛ Iₘ m.map s) (mfderiv Iₛ Iₘ m.map s)

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem inducedForm_apply (s : S) (v w : TangentSpace Iₛ s) :
    m.inducedForm s v w = G.sliceFlat Iₛ m.map s v w := rfl

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem inducedForm_positive (s : S) (v : TangentSpace Iₛ s) (hv : v ≠ 0) :
    0 < m.inducedForm s v v := by rw [m.inducedForm_apply]; exact m.spacelike s v hv

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem inducedForm_smooth :
    ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞ (fun s => TotalSpace.mk' Bilin s (m.inducedForm s)) := by
  apply AtlasChart.bilinearSection_smooth_of_fields
  intro c hc s hs u v
  have hsmap := m.embedded.contMDiff.contMDiffAt (x := s)
  have pushed (w : X) : ContMDiffAt Iₛ (𝓘(ℝ,V)).tangent ∞
      (fun q => TotalSpace.mk' V (m.map q) (mfderiv Iₛ Iₘ m.map q (AtlasChart.field c w q))) s := by
    have hm : ContMDiffAt (𝓘(ℝ,X)).tangent (𝓘(ℝ,V)).tangent ∞ (tangentMap Iₛ Iₘ m.map)
        ⟨s,AtlasChart.field c w s⟩ := hsmap.contMDiffAt_tangentMap (by simp)
    exact hm.comp s (AtlasChart.field_smooth c hc w hs)
  have hf : ContMDiffAt Iₛ (ModelWithCorners.prod Iₘ 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) (E := fun x : M => TangentSpace Iₘ x →L[ℝ] TangentSpace Iₘ x →L[ℝ] ℝ) (m.map q) (G.form (m.map q))) s :=
    (G.smooth_form (m.map s)).comp s hsmap
  have hp : ContMDiffAt Iₛ (ModelWithCorners.prod Iₘ 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (m.map q)
        (m.inducedForm q (AtlasChart.field c u q) (AtlasChart.field c v q))) s :=
    hf.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (pushed u) (pushed v)
  have hcoord := (Bundle.contMDiffAt_totalSpace.mp hp).2
  simpa only [Trivial.fiberBundle_trivializationAt',Trivial.trivialization_apply] using hcoord

/-- The induced metric is genuinely positive definite and nondegenerate
on the actual hypersurface, and shares the smooth pseudo-Riemannian
metric type (with its existing Levi-Civita construction). -/
def inducedMetric : PseudoRiemannianMetric Iₛ S where
  form := m.inducedForm
  smooth_form := m.inducedForm_smooth
  symmetric s u v := G.symmetric (m.map s) _ _
  nondegenerate s := by
    intro u v e
    by_contra h
    have hh := m.inducedForm_positive s (u-v) (sub_ne_zero.mpr h)
    have hz : m.inducedForm s (u-v) = 0 := by rw [map_sub,e,sub_self]
    rw [hz,zero_apply] at hh
    exact (lt_irrefl 0) hh

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

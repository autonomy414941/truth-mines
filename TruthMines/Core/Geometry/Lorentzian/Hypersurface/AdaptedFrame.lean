module

public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.LocalPatch
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart

/-! # Genuine adapted Gaussian frames

The product chart is transported to the native ambient model by a
continuous linear equivalence. Its time and spatial coordinate fields
coincide along the marking with the actual prescribed normal and the
pushforward of the spatial coordinate fields.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking

/-- Select actual local Gaussian patches for one compatible torsion-free
connection on the ambient manifold. -/
theorem exists_gaussianPatch (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (D : Conn) (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (s : S) : ∃ A : GaussianPatch m D, s ∈ A.domain := by
  let u := chartAt X s
  have hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S := IsManifold.chart_mem_maximalAtlas _
  have su : s ∈ u.source := mem_chart_source X _
  obtain ⟨e,δ,W,hδ,qp,et,H,hgeo,hG⟩ :=
    m.gaussianCoordinatesOn_of_compatible_torsionFree dim u hu su D hmet htor
  exact ⟨⟨u,hu,e,δ,W,hδ,et,H,hgeo,hG⟩,⟨su,qp⟩⟩

namespace GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D)
  (L : (ℝ × X) ≃L[ℝ] V)

/-- The Gaussian product coordinates as a native ambient atlas member. -/
def ambientChart : OpenPartialHomeomorph M V := A.e.trans L.toHomeomorph.toOpenPartialHomeomorph

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem ambientChart_source : (A.ambientChart L).source = A.e.source := by
  ext p
  exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem ambientChart_atlas : A.ambientChart L ∈ IsManifold.maximalAtlas Iₘ ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro p hp
    exact (L.contDiff.contDiffAt.contMDiffAt.comp p
      ((A.adapted.smooth p hp.1).contMDiffAt (A.e.open_source.mem_nhds hp.1))).contMDiffWithinAt
  · intro y hy
    have hh : L.symm y ∈ A.e.target := hy.2
    exact (((A.adapted.inverse _ hh).contMDiffAt (A.e.open_target.mem_nhds hh)).comp y
      L.symm.contDiff.contDiffAt.contMDiffAt).contMDiffWithinAt

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem ambientChart_point (s : S) (hs : s ∈ A.domain) :
    m.map s ∈ (A.ambientChart L).source := by
  rw [A.ambientChart_source L]
  rw [← A.slice s hs]
  exact A.e.map_target ((A.adapted.slice _ hs.2).2.1)

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem ambientChart_slice (s : S) (hs : s ∈ A.domain) :
    A.ambientChart L (m.map s) = L (0,A.u s) := by
  change L (A.e (m.map s)) = _
  rw [← A.slice s hs]
  change L (A.e (A.e.symm (0,A.u s))) = _
  rw [A.e.right_inv ((A.adapted.slice _ hs.2).2.1)]

/-- The actual ambient frame with direction given in product coordinates. -/
def adaptedField (v : ℝ × X) : (q : M) → TangentSpace Iₘ q :=
  AtlasChart.field (A.ambientChart L) (L v)

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem adapted_inverse (z : ℝ × X) (hz : z ∈ A.e.target) (v : ℝ × X) :
    A.adaptedField L v (A.e.symm z) = mfderiv Iₚ Iₘ A.e.symm z v := by
  let c := A.ambientChart L
  have hp : A.e.symm z ∈ c.source := ⟨A.e.map_target hz,trivial⟩
  have ct : L z ∈ c.target := ⟨trivial,show L.symm (L z) ∈ A.e.target from (L.symm_apply_apply z).symm ▸ hz⟩
  have eq : c.symm (L z) = A.e.symm z := by
    change A.e.symm (L.symm (L z)) = _
    rw [L.symm_apply_apply]
  rw [← eq,adaptedField,AtlasChart.field_eq_inverse_derivative c (A.ambientChart_atlas L) ct]
  change mfderiv Iₘ Iₘ ((A.e.symm : ℝ × X → M) ∘ (L.symm : V → ℝ × X)) (L z) (L v) =
    mfderiv Iₚ Iₘ A.e.symm z v
  have hd : MDifferentiableAt Iₚ Iₘ A.e.symm (L.symm (L z)) := by
    rw [L.symm_apply_apply]
    exact ((A.adapted.inverse z hz).contMDiffAt (A.e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have chain := mfderiv_comp_apply
    (g := (A.e.symm : ℝ × X → M)) (f := (L.symm : V → ℝ × X)) (L z) hd
    L.symm.toContinuousLinearMap.differentiableAt.mdifferentiableAt (L v)
  -- The two arguments of the inverse coordinate map agree after the
  -- linear inverse derivative is evaluated.
  rw [L.symm_apply_apply] at chain
  have hder : mfderiv Iₘ Iₚ (L.symm : V → ℝ × X) (L z) (L v) = v := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (L.symm.toContinuousLinearMap : V → ℝ × X) (L z) (L v) = _
    rw [L.symm.toContinuousLinearMap.fderiv]
    exact L.symm_apply_apply v
  exact chain.trans (congrArg (mfderiv Iₚ Iₘ A.e.symm z) hder)

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem normal_field_slice (s : S) (hs : s ∈ A.domain) :
    A.adaptedField L (1,0) (m.map s) = m.normal s := by
  rw [← A.slice s hs]
  change A.adaptedField L (1,0) (A.e.symm (0,A.u s)) = _
  rw [A.adapted_inverse L _ ((A.adapted.slice _ hs.2).2.1)]
  exact (A.adapted.normal_axis hs.2).1.trans (congrArg m.normal (A.u.left_inv hs.1))

theorem spatial_field_slice (s : S) (hs : s ∈ A.domain) (v : X) :
    A.adaptedField L (0,v) (m.map s) = mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u v s) := by
  rw [← A.slice s hs]
  change A.adaptedField L (0,v) (A.e.symm (0,A.u s)) = _
  rw [A.adapted_inverse L _ ((A.adapted.slice _ hs.2).2.1)]
  rw [(A.adapted.slice _ hs.2).2.2.2,zero_smul,add_zero]
  have eq := AtlasChart.field_eq_inverse_derivative A.u A.u_atlas (A.u.map_source hs.1) v
  rw [A.u.left_inv hs.1] at eq ⊢
  rw [eq]
  rfl

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem adapted_pair (z : ℝ × X) (hz : z ∈ A.e.target) (v w : ℝ × X) :
    G.form (A.e.symm z) (A.adaptedField L v (A.e.symm z)) (A.adaptedField L w (A.e.symm z)) =
      -(v.1*w.1) + G.productSliceMetric A.e z v.2 w.2 := by
  rw [A.adapted_inverse L z hz,A.adapted_inverse L z hz]
  exact (A.gaussian.2 z hz).1 v w

end GaussianPatch
end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

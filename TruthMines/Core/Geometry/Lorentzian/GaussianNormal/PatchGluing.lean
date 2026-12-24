module

public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.LocalPatch
public import TruthMines.Core.Geometry.Lorentzian.NeighborhoodGluing
import Mathlib.Tactic.Linarith

/-! # Compatibility and gluing of normal geodesic patches

Uniqueness of the actual geodesic equation supplies the compatible
germs along the entire zero section. The whole-marking gluing theorem
constructs a single open partial homeomorphism and its inverse.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle Metric
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking.GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}

/-- Two Gaussian patches for one smooth tangent connection agree as germs
at every common point of the marked initial slice. This is ODE uniqueness,
not a compatibility assumption on separately selected coordinate charts. -/
theorem agree (A B : GaussianPatch m D)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (s : S) (hsA : s ∈ A.domain) (hsB : s ∈ B.domain) :
    (A.φ : ℝ × S → M) =ᶠ[𝓝 (0,s)] (B.φ : ℝ × S → M) := by
  let c := chartAt V (m.map s)
  have hc : c ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have cs : m.map s ∈ c.source := mem_chart_source V _
  have localA : A.φ.source ∩ A.φ ⁻¹' c.source ∈ 𝓝 ((0:ℝ),s) :=
    (A.φ.isOpen_inter_preimage c.open_source).mem_nhds
      ⟨A.slice_mem s hsA,show A.φ (0,s) ∈ c.source from A.slice s hsA ▸ cs⟩
  have localB : B.φ.source ∩ B.φ ⁻¹' c.source ∈ 𝓝 ((0:ℝ),s) :=
    (B.φ.isOpen_inter_preimage c.open_source).mem_nhds
      ⟨B.slice_mem s hsB,show B.φ (0,s) ∈ c.source from B.slice s hsB ▸ cs⟩
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp (inter_mem localA localB)
  obtain ⟨r,hr,hUr⟩ := Metric.mem_nhds_iff.mp hU
  let J := Ioo (-r) r
  have j0 : (0:ℝ) ∈ J := ⟨neg_lt_zero.mpr hr,hr⟩
  have pair (t : ℝ) (ht : t ∈ J) (q : S) (hq : q ∈ W) :
      (t,q) ∈ (A.φ.source ∩ A.φ ⁻¹' c.source) ∩ (B.φ.source ∩ B.φ ⁻¹' c.source) := by
    apply hUW
    exact ⟨hUr (by simpa [Real.dist_eq] using abs_lt.mpr (show -r < t ∧ t < r from ht)),hq⟩
  have all (t : ℝ) (ht : t ∈ J) (q : S) (hq : q ∈ W) : A.φ (t,q) = B.φ (t,q) := by
    let pA := A.φ_source ▸ (pair 0 j0 q hq).1.1
    let pB := B.φ_source ▸ (pair 0 j0 q hq).2.1
    have dA : q ∈ A.domain := pA.2
    have dB : q ∈ B.domain := pB.2
    have inA : J ⊆ Ioo (-A.δ) A.δ := fun a ha =>
      (show (a,q) ∈ Ioo (-A.δ) A.δ ×ˢ A.domain from A.φ_source ▸ (pair a ha q hq).1.1).1
    have inB : J ⊆ Ioo (-B.δ) B.δ := fun a ha =>
      (show (a,q) ∈ Ioo (-B.δ) B.δ ×ˢ B.domain from B.φ_source ▸ (pair a ha q hq).2.1).1
    have gA : IsGeodesicOn D (fun t => A.φ (t,q)) J :=
      ⟨(A.geodesic q dA).1.mono inA,fun c hc t ht h => (A.geodesic q dA).2 c hc t (inA ht) h⟩
    have gB : IsGeodesicOn D (fun t => B.φ (t,q)) J :=
      ⟨(B.geodesic q dB).1.mono inB,fun c hc t ht h => (B.geodesic q dB).2 c hc t (inB ht) h⟩
    have hv : chartVelocity c (fun t => A.φ (t,q)) 0 =
        chartVelocity c (fun t => B.φ (t,q)) 0 := by
      unfold chartVelocity
      rw [A.initial_velocity q dA,B.initial_velocity q dB]
      change mvfderiv Iₘ c (A.φ (0,q)) (m.normal q) = mvfderiv Iₘ c (B.φ (0,q)) (m.normal q)
      rw [A.slice q dA,B.slice q dB]
    exact chart_geodesic_eqOn D hreg c hc j0 gA gB
      (fun a ha => (pair a ha q hq).1.2) (fun a ha => (pair a ha q hq).2.2)
      ((A.slice q dA).trans (B.slice q dB).symm) hv ht
  apply Filter.mem_of_superset (mem_nhds_prod_iff.mpr ⟨J,isOpen_Ioo.mem_nhds j0,W,hW,subset_rfl⟩)
  intro z hz
  exact all z.1 hz.1 z.2 hz.2

end SpacelikeMarking.GaussianPatch

namespace SpacelikeMarking
variable [FiniteDimensional ℝ X] [CompleteSpace X]
  [SecondCountableTopology S] [SecondCountableTopology M] [T2Space S] [T2Space M] [Nonempty S]

/-- The local Gaussian patches cover and fit together over the whole
hypersurface, rather than just over one spatial-coordinate domain. -/
theorem exists_gluedGaussianPatches (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (D : Conn) (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0) :
    ∃ (A : S → GaussianPatch m D) (E : OpenPartialHomeomorph (ℝ × S) M),
      (∀ s, s ∈ (A s).domain) ∧
      (∀ s, (0,s) ∈ E.source) ∧ (∀ s, m.map s ∈ E.target) ∧
      (∀ z ∈ E.source, ∃ i, z ∈ (A i).φ.source ∧ (E : ℝ × S → M) =ᶠ[𝓝 z] (A i).φ) ∧
      (∀ p ∈ E.target, ∃ i, p ∈ (A i).φ.target ∧ (E.symm : M → ℝ × S) =ᶠ[𝓝 p] (A i).φ.symm) ∧
      (∀ s, (E : ℝ × S → M) =ᶠ[𝓝 ((0:ℝ),s)] (A s).φ) := by
  classical
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace X S
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  let : Nonempty M := ⟨m.map (Classical.choice ‹Nonempty S›)⟩
  let a (s : S) : ℝ × S := (0,s)
  have cp : IsLocallyClosed (range a) := by
    have eq : range a = Prod.fst ⁻¹' ({0} : Set ℝ) := by
      ext z
      constructor
      · rintro ⟨s,rfl⟩
        rfl
      · intro h
        exact ⟨z.2,Prod.ext (Eq.symm (show z.1 = 0 from h)) rfl⟩
    rw [eq]
    exact (isClosed_singleton.preimage continuous_fst).isLocallyClosed
  have cm := NeighborhoodGluing.locallyClosed_range_of_locallyCompact m.embedded.isEmbedding.toIsInducing
  have localPatch (s : S) : ∃ A : GaussianPatch m D, s ∈ A.domain := by
    let u := chartAt X s
    have hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S := IsManifold.chart_mem_maximalAtlas _
    have su : s ∈ u.source := mem_chart_source X _
    obtain ⟨e,δ,W,hδ,qp,et,H,hgeo,hG⟩ :=
      m.gaussianCoordinatesOn_of_compatible_torsionFree dim u hu su D hmet htor
    exact ⟨⟨u,hu,e,δ,W,hδ,et,H,hgeo,hG⟩,⟨su,qp⟩⟩
  choose A hA using localPatch
  choose Q oQ hQ using fun i : S =>
    m.embedded.isEmbedding.toIsInducing.isOpen_iff.1 (A i).open_domain
  let u (i : S) := (A i).φ.source
  let v (i : S) := (A i).φ.target ∩ Q i
  have pairing (i s : S) : a s ∈ u i ↔ m.map s ∈ v i := by
    constructor
    · intro hs
      have sd : s ∈ (A i).domain :=
        (show (0,s) ∈ Ioo (-(A i).δ) (A i).δ ×ˢ (A i).domain from (A i).φ_source ▸ hs).2
      exact ⟨(A i).slice s sd ▸ (A i).φ.map_source hs,
        show s ∈ m.map ⁻¹' Q i from (hQ i).symm ▸ sd⟩
    · intro hs
      exact (A i).slice_mem s (hQ i ▸ hs.2)
  have mark (i s : S) (h : a s ∈ u i) : (A i).φ (a s) = m.map s :=
    (A i).slice s (show (0,s) ∈ Ioo (-(A i).δ) (A i).δ ×ˢ (A i).domain from (A i).φ_source ▸ h).2
  have agree (s i : S) (hi : a s ∈ u i) (j : S) (hj : a s ∈ u j) :
      ((A i).φ : ℝ × S → M) =ᶠ[𝓝 (a s)] (A j).φ :=
    (A i).agree (A j) (G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hmet htor) s
      (show (0,s) ∈ Ioo (-(A i).δ) (A i).δ ×ˢ (A i).domain from (A i).φ_source ▸ hi).2
      (show (0,s) ∈ Ioo (-(A j).δ) (A j).δ ×ˢ (A j).domain from (A j).φ_source ▸ hj).2
  obtain ⟨E,es,em,locE,locInv,allE,_⟩ :=
    NeighborhoodGluing.glue_partial_homeomorphs_along_markings a m.map cp cm
      (fun i => (A i).φ) u v (fun i => (A i).φ.open_source)
      (fun i => (A i).φ.open_target.inter (oQ i)) (fun _ => subset_rfl)
      (fun _ => inter_subset_left) (fun s => ⟨s,(A s).slice_mem s (hA s)⟩) pairing mark agree
  exact ⟨A,E,hA,fun s => es (mem_range_self s),fun s => em (mem_range_self s),
    locE,fun p hp => let ⟨i,hi,he⟩ := locInv p hp; ⟨i,hi.1,he⟩,
    fun s => allE s s ((A s).slice_mem s (hA s))⟩

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

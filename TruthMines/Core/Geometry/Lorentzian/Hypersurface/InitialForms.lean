module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.SecondForm

/-! # Smooth intrinsic initial forms of the entire marking

The local normal derivative expressions agree wherever their adapted charts
meet. The resulting second fundamental form is a smooth symmetric bilinear
section of the genuine hypersurface, and satisfies the existing marked
geometric second-form condition for every compatible torsion-free ambient
connection, including every allowed extension of the spatial fields.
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
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking
variable {m : SpacelikeMarking G X S}

namespace GaussianPatch
variable {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D) (L : (ℝ × X) ≃L[ℝ] V)

theorem normalDerivativeForm_pair_smooth
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (s : S) (hs : s ∈ A.domain) (c : OpenPartialHomeomorph S X)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S) (cs : s ∈ c.source) (u v : X) :
    ContMDiffAt Iₛ 𝓘(ℝ,ℝ) ∞
      (fun q => m.normalDerivativeForm D (A.adaptedField L (1,0)) q
        (AtlasChart.field c u q) (AtlasChart.field c v q)) s := by
  let N := A.adaptedField L (1,0)
  let U := (A.ambientChart L).source
  have oU : IsOpen U := (A.ambientChart L).open_source
  have ap : m.map s ∈ U := A.ambientChart_point L s hs
  have Nsm : ContMDiffOn Iₘ (𝓘(ℝ,V)).tangent ∞ (fun q => TotalSpace.mk' V q (N q)) U :=
    fun q hq => (A.adapted_smooth L q hq (1,0)).contMDiffWithinAt
  have sm := m.embedded.contMDiff.contMDiffAt (x := s)
  have pushed (w : X) : ContMDiffAt Iₛ (𝓘(ℝ,V)).tangent ∞
      (fun q => TotalSpace.mk' V (m.map q) (mfderiv Iₛ Iₘ m.map q (AtlasChart.field c w q))) s := by
    have hm : ContMDiffAt (𝓘(ℝ,X)).tangent (𝓘(ℝ,V)).tangent ∞ (tangentMap Iₛ Iₘ m.map)
        ⟨s,AtlasChart.field c w s⟩ := sm.contMDiffAt_tangentMap (by simp)
    exact hm.comp s (AtlasChart.field_smooth c hc w cs)
  have dN : ContMDiffAt Iₛ (ModelWithCorners.prod Iₘ 𝓘(ℝ,V →L[ℝ] V)) ∞
      (fun q => TotalSpace.mk' (V →L[ℝ] V) (E := fun x : M => TangentSpace Iₘ x →L[ℝ] TangentSpace Iₘ x) (m.map q) (D N (m.map q))) s :=
    (((hreg U oU).contMDiff (σ := N) Nsm (m.map s) ap).contMDiffAt (oU.mem_nhds ap)).comp s sm
  have dNu : ContMDiffAt Iₛ (𝓘(ℝ,V)).tangent ∞
      (fun q => TotalSpace.mk' V (m.map q)
        (D N (m.map q) (mfderiv Iₛ Iₘ m.map q (AtlasChart.field c u q)))) s :=
    dN.clm_bundle_apply (pushed u)
  have hf : ContMDiffAt Iₛ (ModelWithCorners.prod Iₘ 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) (E := fun x : M => TangentSpace Iₘ x →L[ℝ] TangentSpace Iₘ x →L[ℝ] ℝ) (m.map q) (G.form (m.map q))) s :=
    (G.smooth_form (m.map s)).comp s sm
  have hp : ContMDiffAt Iₛ (ModelWithCorners.prod Iₘ 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (m.map q)
        (G.form (m.map q) (D N (m.map q) (mfderiv Iₛ Iₘ m.map q (AtlasChart.field c u q)))
          (mfderiv Iₛ Iₘ m.map q (AtlasChart.field c v q)))) s :=
    hf.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) dNu (pushed v)
  have hcoord := (Bundle.contMDiffAt_totalSpace.mp hp).2
  have hc' : ContMDiffAt Iₛ 𝓘(ℝ,ℝ) ∞ (fun q =>
      G.form (m.map q) (D N (m.map q) (mfderiv Iₛ Iₘ m.map q (AtlasChart.field c u q)))
        (mfderiv Iₛ Iₘ m.map q (AtlasChart.field c v q))) s := by
    simpa only [Trivial.fiberBundle_trivializationAt',Trivial.trivialization_apply] using hcoord
  have hn : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => -t) := contDiff_neg.contMDiff
  exact hn.contMDiffAt.comp s hc'

end GaussianPatch

/-- Construct the smooth and symmetric second fundamental form of the
whole marked hypersurface, with its genuine geometric characterization.
The local adapted-field formula is valid in every Gaussian patch for the
given connection, not merely in the chosen patches. -/
theorem exists_nativeSecondForm (m : SpacelikeMarking G X S)
    (L : (ℝ × X) ≃L[ℝ] V) (D : Conn)
    (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0) :
    ∃ K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ,
      ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞ (fun s => TotalSpace.mk' Bilin s (K s)) ∧
      (∀ s u v, K s u v = K s v u) ∧ m.HasSecondForm K ∧
      ∀ (B : GaussianPatch m D) (s : S), s ∈ B.domain →
        K s = m.normalDerivativeForm D (B.adaptedField L (1,0)) s := by
  classical
  choose A ha using m.exists_gaussianPatch L.toLinearEquiv.finrank_eq D hmet htor
  let K := fun s : S => m.normalDerivativeForm D ((A s).adaptedField L (1,0)) s
  have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hmet htor
  have eqAt (B : GaussianPatch m D) (s : S) (hs : s ∈ B.domain) :
      K s = m.normalDerivativeForm D (B.adaptedField L (1,0)) s :=
    (A s).normalDerivativeForm_eq L B hmet s (ha s) hs
  refine ⟨K,?_,fun s => (A s).normalDerivativeForm_symmetric L hmet htor s (ha s),?_,eqAt⟩
  · apply AtlasChart.bilinearSection_smooth_of_fields
    intro c hc s cs u v
    exact ((A s).normalDerivativeForm_pair_smooth L hreg s (ha s) c hc cs u v).congr_of_eventuallyEq (by
      filter_upwards [(A s).open_domain.mem_nhds (ha s)] with q hq
      rw [eqAt (A s) q hq])
  · intro E eh et s u W Y hw hy eq
    have ydiff := hy.mdifferentiableAt (by simp)
    have hs := (A s).ambientChart_point L s (ha s)
    have normal := ((A s).adapted_smooth L _ hs (1,0)).mdifferentiableAt (by simp)
    have hh := m.normalDerivativeForm_spec D hmet s u W ((A s).adaptedField L (1,0)) Y
      normal ydiff ((A s).normal_germ L s (ha s)) eq
    rw [G.toPseudoRiemannianMetric.compatible_torsionFree_unique D E hmet eh htor et _ Y ydiff _] at hh
    exact hh.symm

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

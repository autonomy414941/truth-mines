module

public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.PatchGluing
public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.TubeWidth

/-! # Whole-hypersurface Gaussian normal tubular neighborhood

For an arbitrary embedded spacelike hypersurface with its smooth unit
normal, construct a single smooth normal-coordinate diffeomorphism onto
an ambient neighborhood of its whole image. The time width is a smooth
positive function on the hypersurface, not a compactness or uniform
injectivity-radius assumption. This is the semi-Riemannian normal
tubular neighborhood theorem (O'Neill, *Semi-Riemannian Geometry*,
Prop. 7.26), with the Gaussian metric and the true affinely parametrized
normal geodesics of the same smooth Levi-Civita connection.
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
local notation "Iₜ" => 𝓘(ℝ,ℝ)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)
local notation "Iₛₜ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,X))
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking

/-- Intrinsic Gaussian coordinates on the full variable-width product with
the hypersurface. The spatial metric is given by the pullback of the true
ambient metric, with smooth coefficients in genuine product charts. -/
structure GlobalGaussianCollar (m : SpacelikeMarking G X S) (D : Conn)
    (F : OpenPartialHomeomorph (ℝ × S) M) (δ : S → ℝ) : Prop where
  width_smooth : ContMDiff Iₛ Iₜ ∞ δ
  width_pos : ∀ s, 0 < δ s
  source : F.source = {z | |z.1| < δ z.2}
  smooth : ContMDiffOn Iₛₜ Iₘ ∞ F F.source
  inverse : ContMDiffOn Iₘ Iₛₜ ∞ F.symm F.target
  marking : ∀ s, F (0,s) = m.map s
  initial_jet : ∀ (s : S) (v : ℝ × X), mfderiv Iₛₜ Iₘ F (0,s) v =
    mfderiv Iₛ Iₘ m.map s v.2 + v.1 • m.normal s
  geodesics : ∀ s : S, IsGeodesicOn D (fun t => F (t,s)) (Ioo (-δ s) (δ s))
  metric : ∀ z ∈ F.source, ∀ (v w : ℝ × X),
    G.form (F z) (mfderiv Iₛₜ Iₘ F z v) (mfderiv Iₛₜ Iₘ F z w) =
      -(v.1*w.1) + G.form (F z) (mfderiv Iₛₜ Iₘ F z (0,v.2)) (mfderiv Iₛₜ Iₘ F z (0,w.2))
  positive : ∀ z ∈ F.source, ∀ v : X, v ≠ 0 →
    0 < G.form (F z) (mfderiv Iₛₜ Iₘ F z (0,v)) (mfderiv Iₛₜ Iₘ F z (0,v))
  spatial_smooth : ∀ z ∈ F.source, ∃ u : OpenPartialHomeomorph S X,
    u ∈ IsManifold.maximalAtlas Iₛ ∞ S ∧ z.2 ∈ u.source ∧
    ContDiffAt ℝ ∞ (G.productSliceMetric (F.symm.trans ((OpenPartialHomeomorph.refl ℝ).prod u)))
      (z.1,u z.2)

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ M] in
private theorem velocity_germ {γ η : ℝ → M} {t : ℝ} (eq : γ =ᶠ[𝓝 t] η)
    (c : OpenPartialHomeomorph M V) : chartVelocity c γ =ᶠ[𝓝 t] chartVelocity c η := by
  filter_upwards [eq.eventually_nhds] with x hx
  have hh : γ =ᶠ[𝓝 x] η := hx
  unfold chartVelocity mvfderiv curveVelocity
  have dx : @Eq (ℝ →L[ℝ] V) (mfderiv Iₜ Iₘ γ x) (mfderiv Iₜ Iₘ η x) := by
    rw [hh.mfderiv_eq (I := Iₜ) (I' := Iₘ)]
    rfl
  rw [hh.self_of_nhds,dx]

variable [SecondCountableTopology S] [SecondCountableTopology M] [T2Space S] [T2Space M] [Nonempty S]

/-- The whole marked hypersurface admits one Gaussian normal tube, contained
in any given open ambient neighborhood. The fiberwise time lines satisfy
the actual geodesic equation throughout the tube. Neither global
geodesic completeness, spatial compactness, nor a Cauchy hypothesis is
required. -/
theorem exists_globalGaussianCollar (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {P : Set M} (oP : IsOpen P) (hP : ∀ s, m.map s ∈ P) :
    ∃ (D : Conn) (F : OpenPartialHomeomorph (ℝ × S) M) (δ : S → ℝ),
      G.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
      (∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U) ∧
      F.target ⊆ P ∧ m.GlobalGaussianCollar D F δ := by
  let g := G.toPseudoRiemannianMetric
  obtain ⟨D,hmet,htor⟩ := AtlasConnection.existsCompatibleTorsionFree g
  have hreg := g.compatible_torsionFree_smooth D hmet htor
  obtain ⟨A,E,hA,es,em,loc,inv,alls⟩ := m.exists_gluedGaussianPatches dim D hmet htor
  have mark (s : S) : E (0,s) = m.map s := (alls s).self_of_nhds.trans ((A s).slice s (hA s))
  let U₀ := E.source ∩ E ⁻¹' P
  have oU₀ : IsOpen U₀ := E.isOpen_inter_preimage oP
  have zeroU₀ (s : S) : ((0:ℝ),s) ∈ U₀ := ⟨es s,show E (0,s) ∈ P from (mark s).symm ▸ hP s⟩
  obtain ⟨δ,hδs,hδ,subU⟩ := exists_smoothTubeWidth (X := X) oU₀ zeroU₀
  let U : Set (ℝ × S) := {z | |z.1| < δ z.2}
  have oU : IsOpen U := isOpen_lt (continuous_abs.comp continuous_fst) (hδs.continuous.comp continuous_snd)
  let F := E.restrOpen U oU
  have fs : F.source = U := inter_eq_right.mpr (subU.trans inter_subset_left)
  have fst (z : ℝ × S) (hz : z ∈ F.source) : z ∈ E.source := hz.1
  have ft (p : M) (hp : p ∈ F.target) : p ∈ E.target := hp.1
  have targetP : F.target ⊆ P := by
    intro p hp
    have hz : F.symm p ∈ U := fs ▸ F.map_target hp
    have hz' : E (E.symm p) ∈ P := (subU hz).2
    rw [E.right_inv (ft p hp)] at hz'
    exact hz'
  have sf (z : ℝ × S) (hz : z ∈ F.source) : ContMDiffAt Iₛₜ Iₘ ∞ F z := by
    obtain ⟨i,hi,eq⟩ := loc z (fst z hz)
    exact ((A i).smooth z hi).congr_of_eventuallyEq eq
  have si (p : M) (hp : p ∈ F.target) : ContMDiffAt Iₘ Iₛₜ ∞ F.symm p := by
    obtain ⟨i,hi,eq⟩ := inv p (ft p hp)
    exact ((A i).inverse_smooth p hi).congr_of_eventuallyEq eq
  refine ⟨D,F,δ,hmet,htor,hreg,targetP,⟨hδs,hδ,fs,fun z hz => (sf z hz).contMDiffWithinAt,
    fun p hp => (si p hp).contMDiffWithinAt,mark,?_,?_,?_,?_,?_⟩⟩
  · intro s v
    have eq := (alls s).mfderiv_eq (I := Iₛₜ) (I' := Iₘ)
    change mfderiv Iₛₜ Iₘ E (0,s) v = _
    calc
      _ = mfderiv Iₛₜ Iₘ (A s).φ (0,s) v := by rw [eq]; rfl
      _ = _ := (A s).initial_jet s (hA s) v
  · intro s
    let γ : ℝ → M := fun t => F (t,s)
    let J := Ioo (-δ s) (δ s)
    have hz (t : ℝ) (ht : t ∈ J) : (t,s) ∈ F.source := fs.symm ▸ abs_lt.mpr ht
    have timeSmooth (t : ℝ) : ContMDiffAt Iₜ Iₛₜ ∞ (fun t : ℝ => (t,s)) t :=
      contMDiffAt_id.prodMk contMDiffAt_const
    refine ⟨fun t ht => ((sf (t,s) (hz t ht)).comp t (timeSmooth t)).contMDiffWithinAt,?_⟩
    intro c hc t ht htc
    obtain ⟨i,hi,eq⟩ := loc (t,s) (fst (t,s) (hz t ht))
    have pp : (t,s) ∈ Ioo (-(A i).δ) (A i).δ ×ˢ (A i).domain := (A i).φ_source ▸ hi
    let η : ℝ → M := fun t => (A i).φ (t,s)
    have ev : γ =ᶠ[𝓝 t] η := eq.comp_tendsto (timeSmooth t).continuousAt.tendsto
    have vel := velocity_germ ev c
    have hηc : η t ∈ c.source := ev.self_of_nhds ▸ (show γ t ∈ c.source from htc)
    have rate : HasDerivAt (chartVelocity c η)
        (-mvfderiv Iₘ c (η t) (D (AtlasChart.field c (chartVelocity c η t)) (η t)
          (AtlasChart.field c (chartVelocity c η t) (η t)))) t :=
      ((A i).geodesic s pp.2).2 c hc t pp.1 hηc
    have rate' := rate.congr_of_eventuallyEq vel
    rw [← ev.self_of_nhds,← vel.self_of_nhds] at rate'
    exact rate'
  · intro z hz v w
    obtain ⟨i,hi,eq⟩ := loc z (fst z hz)
    have he : F z = (A i).φ z := eq.self_of_nhds
    have de : @Eq ((ℝ × X) →L[ℝ] V) (mfderiv Iₛₜ Iₘ F z) (mfderiv Iₛₜ Iₘ (A i).φ z) := by
      change mfderiv Iₛₜ Iₘ E z = _
      rw [eq.mfderiv_eq (I := Iₛₜ) (I' := Iₘ)]; rfl
    rw [he,de]
    exact (A i).metric z hi v w
  · intro z hz v hv
    obtain ⟨i,hi,eq⟩ := loc z (fst z hz)
    have he : F z = (A i).φ z := eq.self_of_nhds
    have de : @Eq ((ℝ × X) →L[ℝ] V) (mfderiv Iₛₜ Iₘ F z) (mfderiv Iₛₜ Iₘ (A i).φ z) := by
      change mfderiv Iₛₜ Iₘ E z = _
      rw [eq.mfderiv_eq (I := Iₛₜ) (I' := Iₘ)]; rfl
    rw [he,de]
    exact (A i).positive z hi v hv
  · intro z hz
    obtain ⟨i,hi,eq⟩ := loc z (fst z hz)
    let B := A i
    let e := F.symm.trans B.q
    let y := B.q z
    have yt : y ∈ B.q.target := B.q.map_source hi.1
    have ye : y ∈ B.e.target := hi.2
    have uz : z.2 ∈ B.u.source := hi.1.2
    refine ⟨B.u,B.u_atlas,uz,?_⟩
    have eEq : (e.symm : ℝ × X → M) =ᶠ[𝓝 y] (B.e.symm : ℝ × X → M) := by
      have tt : Tendsto (B.q.symm : ℝ × X → ℝ × S) (𝓝 y) (𝓝 z) := by
        have hh := (B.q.continuousOn_symm.continuousAt (B.q.open_target.mem_nhds yt)).tendsto
        change Tendsto (B.q.symm : ℝ × X → ℝ × S) (𝓝 y) (𝓝 (B.q.symm (B.q z))) at hh
        rw [B.q.left_inv hi.1] at hh
        exact hh
      filter_upwards [eq.comp_tendsto tt,B.q.open_target.mem_nhds yt] with x hx hxt
      change E (B.q.symm x) = B.e.symm x
      exact hx.trans (congrArg B.e.symm (B.q.right_inv hxt))
    have ms : G.productSliceMetric e =ᶠ[𝓝 y] G.productSliceMetric B.e := by
      filter_upwards [eEq.eventually_nhds] with x hx
      have hh : (e.symm : ℝ × X → M) =ᶠ[𝓝 x] (B.e.symm : ℝ × X → M) := hx
      have dd : @Eq ((ℝ × X) →L[ℝ] V) (mfderiv Iₚ Iₘ e.symm x) (mfderiv Iₚ Iₘ B.e.symm x) := by
        rw [hh.mfderiv_eq (I := Iₚ) (I' := Iₘ)]; rfl
      unfold LorentzianMetric.productSliceMetric
      rw [hh.self_of_nhds,dd]
    exact ((B.gaussian.1.contDiffAt (B.e.open_target.mem_nhds ye)).congr_of_eventuallyEq ms)

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian

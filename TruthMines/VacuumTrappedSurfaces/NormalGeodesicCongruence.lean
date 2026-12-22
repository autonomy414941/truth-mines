module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.LocalODEFamily
public import TruthMines.VacuumTrappedSurfaces.IsometryGermRigidity
public import TruthMines.VacuumTrappedSurfaces.SpacelikeEmbedding

/-! Smooth geodesic congruences over a three-dimensional initial hypersurface.
The three parameters label the initial points. No complete geodesic flow or
derivative of an ODE flow with respect to initial data is assumed. The
normalized collar is the Gaussian normal-coordinate construction near a
spacelike slice, not a geodesically complete tube.  Its functoriality is
used to compare local developments in one fixed product gauge. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
local notation "Spatial" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => ℝ × Spatial
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open scoped Manifold
namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
open IsometryGerm
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ,Vec4) ∞ M]

/-- First-order form of the true Levi--Civita geodesic equation in a chart. -/
def chartSpray (G : PseudoRiemannianMetric 𝓘(ℝ,Vec4) M) (c : OpenPartialHomeomorph M Vec4)
    (z : Vec4 × Vec4) : Vec4 × Vec4 := (z.2,-symbol G c z.1 z.2 z.2)

/-- Local lines are actual affinely parametrized geodesics and depend
jointly smoothly on all three initial spatial parameters. This applies to any
prescribed local smooth position and velocity field in the native chart. -/
theorem exists_chart_geodesic_family (G : PseudoRiemannianMetric 𝓘(ℝ,Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Vec4) ∞ M)
    {Ω : Set Spatial} (oΩ : IsOpen Ω) {p : Spatial} (hp : p ∈ Ω)
    (initial velocity : Spatial → Vec4) (si : ContDiffOn ℝ ∞ initial Ω)
    (sv : ContDiffOn ℝ ∞ velocity Ω) (src : initial p ∈ c.target) :
    ∃ (O : Set ST) (u : ST → Vec4 × Vec4), IsOpen O ∧ ((0:ℝ),p) ∈ O ∧ ContDiffOn ℝ ∞ u O ∧
      (∀ q ∈ O, (u q).1 ∈ c.target ∧ HasDerivAt (fun t => u (t,q.2)) (chartSpray G c (u q)) q.1) ∧
      (∀ y, ((0:ℝ),y) ∈ O → y ∈ Ω ∧ u (0,y) = (initial y,velocity y)) ∧
      ∀ (V : Set ST) (v : ST → Vec4 × Vec4), IsOpen V → ((0:ℝ),p) ∈ V → ContDiffOn ℝ ∞ v V →
        (∀ᶠ y in 𝓝 p, v (0,y) = (initial y,velocity y)) →
        (∀ q ∈ V, HasDerivAt (fun t => v (t,q.2)) (chartSpray G c (v q)) q.1) →
        u =ᶠ[𝓝 ((0:ℝ),p)] v := by
  let U : Set (Vec4 × Vec4) := Prod.fst ⁻¹' c.target
  have smooth : ContDiffOn ℝ ∞ (chartSpray G c) U := by
    intro z hz
    have sym := (symbol_smooth G c hc (show z.1 ∈ c.target from hz)).comp z contDiffAt_fst
    exact (contDiffAt_snd.prodMk ((sym.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg).contDiffWithinAt
  exact smooth_parameterized_ode_family (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 4) (κ := Fin 4))
    (c.open_target.preimage continuous_fst) (chartSpray G c) smooth oΩ hp
    (fun y => (initial y,velocity y)) (si.prodMk sv) src
end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

open TruthMines.VacuumTrappedSurfaces.IsometryGerm
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ,Vec4) ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold 𝓘(ℝ,Vec4) ∞ N]

/-- The actual tangent lift of a coordinate change. -/
def tangentLift (φ : Vec4 → Vec4) (z : Vec4 × Vec4) : Vec4 × Vec4 :=
  (φ z.1,fderiv ℝ φ z.1 z.2)

/-- An isometry of genuine chart metrics takes real affinely parametrized
geodesics, with their velocities, to affinely parametrized geodesics. -/
theorem transported_geodesic (G : LorentzianMetric 𝓘(ℝ,Vec4) M)
    (H : LorentzianMetric 𝓘(ℝ,Vec4) N)
    (c : OpenPartialHomeomorph M Vec4) (d : OpenPartialHomeomorph N Vec4)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Vec4) ∞ N)
    {φ : Vec4 → Vec4} {U V : Set Vec4} (uc : U ⊆ c.target) (vd : V ⊆ d.target)
    (iso : IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) U V φ)
    {γ : ℝ → Vec4 × Vec4} {t : ℝ} (ht : (γ t).1 ∈ U)
    (sol : HasDerivAt γ (chartSpray G.toPseudoRiemannianMetric c (γ t)) t) :
    HasDerivAt (tangentLift φ ∘ γ) (chartSpray H.toPseudoRiemannianMetric d (tangentLift φ (γ t))) t := by
  let p := (γ t).1
  let v := (γ t).2
  let A := symbol G.toPseudoRiemannianMetric c
  let B := symbol H.toPseudoRiemannianMetric d
  let J := fderiv ℝ φ
  have sφ : ContDiffAt ℝ ∞ φ p := iso.contDiff.contDiffAt (iso.isOpen_src.mem_nhds ht)
  have dp : HasDerivAt (fun s => (γ s).1) v t :=
    (ContinuousLinearMap.fst ℝ Vec4 Vec4).hasFDerivAt.comp_hasDerivAt t sol
  have dv : HasDerivAt (fun s => (γ s).2) (-(A p v v)) t :=
    (ContinuousLinearMap.snd ℝ Vec4 Vec4).hasFDerivAt.comp_hasDerivAt t sol
  have dφ : HasDerivAt (fun s => φ (γ s).1) (J p v) t :=
    (sφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dp
  have dJ : HasDerivAt (fun s => J (γ s).1) (fderiv ℝ J p v) t :=
    ((sφ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dp
  have vel := dJ.clm_apply dv
  have identity : fderiv ℝ J p v v = J p (A p v v) - B (φ p) (J p v) (J p v) :=
    local_isometry_affine G H c d hd uc vd iso ht v v
  have acc : fderiv ℝ J p v v + J p (-(A p v v)) = -(B (φ p) (J p v) (J p v)) := by
    rw [identity,map_neg]
    abel
  change HasDerivAt (fun s => J (γ s).1 (γ s).2) (fderiv ℝ J p v v + J p (-(A p v v))) t at vel
  rw [acc] at vel
  exact dφ.prodMk vel

end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ,Vec4) ∞ M]

private theorem normalized_slice_jet {f : ST → Vec4} {p : Spatial}
    (df : DifferentiableAt ℝ f (0,p))
    (time : HasDerivAt (fun t : ℝ => f (t,p)) (splitChart.symm (1,0)) 0)
    (slice : (fun y : Spatial => f (0,y)) =ᶠ[𝓝 p] (fun y => splitChart.symm (0,y))) :
    HasFDerivAt f (splitChart.symm : ST →L[ℝ] Vec4) (0,p) := by
  let D := fderiv ℝ f (0,p)
  have hD : HasFDerivAt f D (0,p) := df.hasFDerivAt
  have dt : D (1,0) = splitChart.symm (1,0) :=
    (hD.comp_hasDerivAt 0 (hasFDerivAt_prodMk_left (0:ℝ) p).hasDerivAt).unique time
  have inc := hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) p
  have ds : D.comp (ContinuousLinearMap.inr ℝ ℝ Spatial) =
      splitChart.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Spatial) :=
    (hD.comp p inc).unique ((splitChart.symm.hasFDerivAt.comp p inc).congr_of_eventuallyEq slice)
  have dx (v : Spatial) : D (0,v) = splitChart.symm (0,v) :=
    congrArg (fun A : Spatial →L[ℝ] Vec4 => A v) ds
  have all : D = splitChart.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    have decomp : ((0:ℝ),v.2) + v.1 • ((1:ℝ),(0:Spatial)) = v := by ext <;> simp
    calc D v = D (((0:ℝ),v.2) + v.1 • ((1:ℝ),(0:Spatial))) := congrArg D decomp.symm
      _ = splitChart.symm (((0:ℝ),v.2) + v.1 • ((1:ℝ),(0:Spatial))) := by
        rw [map_add, map_smul, map_add, map_smul,dt,dx]
      _ = _ := congrArg splitChart.symm decomp
  exact all ▸ hD

/-- Local exponential chart launched in the coordinate time direction, with
its true geodesic velocity. Its directions are normal only in a chart
adapted to a specified marked hypersurface, as in `normal_exponential_chart`. -/
structure CoordinateGeodesicChart (G : LorentzianMetric 𝓘(ℝ,Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (p : Spatial) where
  chart : OpenPartialHomeomorph ST Vec4
  velocity : ST → Vec4
  center : ((0:ℝ),p) ∈ chart.source
  target_subset : chart.target ⊆ c.target
  smooth : ContDiffOn ℝ ∞ (chart : ST → Vec4) chart.source
  smooth_inverse : ContDiffOn ℝ ∞ (chart.symm : Vec4 → ST) chart.target
  smooth_velocity : ContDiffOn ℝ ∞ velocity chart.source
  initial : ∀ y, ((0:ℝ),y) ∈ chart.source →
    chart (0,y) = initialSlice y ∧ velocity (0,y) = basisVec4 0
  geodesic : ∀ q ∈ chart.source, HasDerivAt (fun t => (chart (t,q.2),velocity (t,q.2)))
    (chartSpray G.toPseudoRiemannianMetric c (chart q,velocity q)) q.1

/-- The geodesics starting at the initial coordinate plane with coordinate
time velocity give a local diffeomorphism. An arbitrary chart in this
theorem need not have a timelike coordinate axis. -/
theorem coordinate_time_exponential_chart (G : LorentzianMetric 𝓘(ℝ,Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Vec4) ∞ M)
    {p : Spatial} (hp : initialSlice p ∈ c.target) :
    Nonempty (CoordinateGeodesicChart G c p) := by
  obtain ⟨N,u,onN,pN,su,flow,init,_⟩ := exists_chart_geodesic_family G.toPseudoRiemannianMetric c hc
    (Ω := univ) isOpen_univ (mem_univ p) initialSlice (fun _ => basisVec4 0)
    initialSlice_smooth.contDiffOn contDiffOn_const hp
  let f (q : ST) := (u q).1
  let v (q : ST) := (u q).2
  have sf : ContDiffOn ℝ ∞ f N := contDiff_fst.comp_contDiffOn su
  have sv : ContDiffOn ℝ ∞ v N := contDiff_snd.comp_contDiffOn su
  have initial (y : Spatial) (hy : ((0:ℝ),y) ∈ N) : f (0,y) = initialSlice y ∧ v (0,y) = basisVec4 0 :=
    ⟨congrArg Prod.fst (init y hy).2,congrArg Prod.snd (init y hy).2⟩
  have dt : HasDerivAt (fun t => f (t,p)) (v (0,p)) 0 :=
    (ContinuousLinearMap.fst ℝ Vec4 Vec4).hasFDerivAt.comp_hasDerivAt 0 (flow _ pN).2
  have axis : splitChart.symm ((1:ℝ),(0:Spatial)) = basisVec4 0 := by
    rw [← split_time_axis,splitChart.symm_apply_apply]
    rfl
  rw [(initial p pN).2,←axis] at dt
  have space : (fun y : Spatial => f (0,y)) =ᶠ[𝓝 p] (fun y => splitChart.symm (0,y)) := by
    have near : ∀ᶠ y : Spatial in 𝓝 p, ((0:ℝ),y) ∈ N :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto (onN.mem_nhds pN)
    filter_upwards [near] with y hy
    rw [(initial y hy).1,←split_initial y,splitChart.symm_apply_apply]
  have jet := normalized_slice_jet ((sf.contDiffAt (onN.mem_nhds pN)).differentiableAt (by simp)) dt space
  obtain ⟨e,ef,pe,sub,se,si⟩ := SpacelikeCollar.smoothInverseOn onN sf pN splitChart.symm jet
  refine ⟨⟨e,v,pe,?_,se,si,sv.mono sub,?_,?_⟩⟩
  · intro y hy
    have atp := (flow _ (sub (e.map_target hy))).1
    change f (e.symm y) ∈ c.target at atp
    rwa [←ef,e.right_inv hy] at atp
  · intro y hy
    exact ⟨(congrFun ef (0,y)).trans (initial y (sub hy)).1,(initial y (sub hy)).2⟩
  · intro q hq
    rw [ef]
    exact (flow q (sub hq)).2

end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ,Vec4) ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold 𝓘(ℝ,Vec4) ∞ N]

/-- Gauge rigidity of normal congruences: agreement of the initial positions
and velocities under the true tangent lift of a spacetime isometry forces
agreement on a spacetime neighborhood, not just on each individual geodesic.
The second family may be expressed in any smooth spatial parametrization. -/
theorem geodesic_families_intertwine (G : LorentzianMetric 𝓘(ℝ,Vec4) M)
    (H : LorentzianMetric 𝓘(ℝ,Vec4) N)
    (c : OpenPartialHomeomorph M Vec4) (d : OpenPartialHomeomorph N Vec4)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Vec4) ∞ N)
    {φ : Vec4 → Vec4} {U V : Set Vec4} (uc : U ⊆ c.target) (vd : V ⊆ d.target)
    (iso : IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) U V φ)
    {p : Spatial} {O Q : Set ST} (oO : IsOpen O) (oQ : IsOpen Q)
    (pO : ((0:ℝ),p) ∈ O) (pQ : ((0:ℝ),p) ∈ Q) (u v : ST → Vec4 × Vec4)
    (su : ContDiffOn ℝ ∞ u O) (sv : ContDiffOn ℝ ∞ v Q) (pU : (u (0,p)).1 ∈ U)
    (fu : ∀ q ∈ O, HasDerivAt (fun t => u (t,q.2)) (chartSpray G.toPseudoRiemannianMetric c (u q)) q.1)
    (fv : ∀ q ∈ Q, HasDerivAt (fun t => v (t,q.2)) (chartSpray H.toPseudoRiemannianMetric d (v q)) q.1)
    (agreement : ∀ᶠ y in 𝓝 p, tangentLift φ (u (0,y)) = v (0,y)) :
    tangentLift φ ∘ u =ᶠ[𝓝 ((0:ℝ),p)] v := by
  let Ω : Set Spatial := Prod.mk (0:ℝ) ⁻¹' Q
  have oΩ : IsOpen Ω := oQ.preimage (continuous_const.prodMk continuous_id)
  have s0 : ContDiffOn ℝ ∞ (fun y : Spatial => v (0,y)) Ω :=
    sv.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun _ h => h
  have pD : (v (0,p)).1 ∈ d.target := by
    have atp := congrArg Prod.fst agreement.self_of_nhds
    exact atp ▸ vd (iso.mapsTo pU)
  obtain ⟨_,g,_,_,_,_,_,unique⟩ := exists_chart_geodesic_family H.toPseudoRiemannianMetric d hd oΩ pQ
    (fun y => (v (0,y)).1) (fun y => (v (0,y)).2) (contDiff_fst.comp_contDiffOn s0)
    (contDiff_snd.comp_contDiffOn s0) pD
  let C := O ∩ (fun q => (u q).1) ⁻¹' U
  have cu : ContDiffOn ℝ ∞ (fun q => (u q).1) O := contDiff_fst.comp_contDiffOn su
  have oc : IsOpen C := cu.continuousOn.isOpen_inter_preimage oO iso.isOpen_src
  have cp : ((0:ℝ),p) ∈ C := ⟨pO,pU⟩
  have xu : MapsTo (fun q => (u q).1) C U := fun _ h => h.2
  have dx := cu.mono (show C ⊆ O from inter_subset_left)
  have sj : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := iso.contDiff.fderiv_of_isOpen iso.isOpen_src (by simp)
  have st : ContDiffOn ℝ ∞ (tangentLift φ ∘ u) C :=
    (iso.contDiff.comp dx xu).prodMk ((sj.comp dx xu).clm_apply
      (contDiff_snd.comp_contDiffOn (su.mono inter_subset_left)))
  refine (unique C (tangentLift φ ∘ u) oc cp st agreement (fun q hq => ?_)).symm.trans
    (unique Q v oQ pQ sv (.of_forall fun _ => rfl) fv)
  exact transported_geodesic G H c d hd uc vd iso hq.2 (fu q hq.1)
end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ,Vec4) ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold 𝓘(ℝ,Vec4) ∞ N]
  {G : LorentzianMetric 𝓘(ℝ,Vec4) M} {H : LorentzianMetric 𝓘(ℝ,Vec4) N}
  {c : OpenPartialHomeomorph M Vec4} {d : OpenPartialHomeomorph N Vec4} {p : Spatial}

/-- The change between product charts induced by a change of spatial labels.
The scalar normal geodesic parameter is intrinsic and is not reparametrized. -/
def spatialChange (κ : Spatial → Spatial) (q : ST) : ST := (q.1,κ q.2)

/-- The native chart metric pulled back by a local normal geodesic exponential,
evaluated on arbitrary tangent vectors of product coordinates. -/
def CoordinateGeodesicChart.pairing (A : CoordinateGeodesicChart G c p) (q a b : ST) : ℝ :=
  bilinForm4 (metricInChart4 G.toPseudoRiemannianMetric c (A.chart q))
    (fderiv ℝ (A.chart : ST → Vec4) q a) (fderiv ℝ (A.chart : ST → Vec4) q b)

/-- Two normalized developments related by a genuine spacetime comparison
have exactly the spatial change of labels, with unchanged time, as their
transition. This is an identity of germs on spacetime, with all velocities. -/
theorem CoordinateGeodesicChart.intertwines (A : CoordinateGeodesicChart G c p)
    (κ : OpenPartialHomeomorph Spatial Spatial) (pk : p ∈ κ.source)
    (sk : ContDiffOn ℝ ∞ (κ : Spatial → Spatial) κ.source)
    (B : CoordinateGeodesicChart H d (κ p)) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Vec4) ∞ N)
    {φ : Vec4 → Vec4} {U V : Set Vec4} (uc : U ⊆ c.target) (vd : V ⊆ d.target)
    (iso : IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) U V φ)
    (pU : initialSlice p ∈ U) (mark : ∀ᶠ y in 𝓝 p,
      φ (initialSlice y) = initialSlice (κ y) ∧ fderiv ℝ φ (initialSlice y) (basisVec4 0) = basisVec4 0) :
    (fun q : ST => tangentLift φ (A.chart q,A.velocity q)) =ᶠ[𝓝 ((0:ℝ),p)]
      fun q => (B.chart (spatialChange κ q),B.velocity (spatialChange κ q)) := by
  let D : Set ST := Prod.snd ⁻¹' κ.source
  let K := spatialChange (κ : Spatial → Spatial)
  have oD : IsOpen D := κ.open_source.preimage continuous_snd
  have sK : ContDiffOn ℝ ∞ K D := contDiff_fst.contDiffOn.prodMk
    (sk.comp contDiff_snd.contDiffOn fun _ h => h)
  let Q := D ∩ K ⁻¹' B.chart.source
  have oQ : IsOpen Q := sK.continuousOn.isOpen_inter_preimage oD B.chart.open_source
  have pq : ((0:ℝ),p) ∈ Q := ⟨pk,B.center⟩
  have aq : A.chart (0,p) ∈ U := (A.initial p A.center).1 ▸ pU
  have sb := ((B.smooth.prodMk B.smooth_velocity).comp (sK.mono inter_subset_left)
    (show MapsTo K Q B.chart.source from fun _ h => h.2))
  apply geodesic_families_intertwine G H c d hd uc vd iso A.chart.open_source oQ
    A.center pq (fun q => (A.chart q,A.velocity q)) (fun q => (B.chart (K q),B.velocity (K q)))
    (A.smooth.prodMk A.smooth_velocity) sb aq A.geodesic
  · intro q hq
    exact B.geodesic (K q) hq.2
  · have az : ∀ᶠ y : Spatial in 𝓝 p, ((0:ℝ),y) ∈ A.chart.source :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto (A.chart.open_source.mem_nhds A.center)
    have bz : ∀ᶠ y : Spatial in 𝓝 p, ((0:ℝ),y) ∈ Q :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto (oQ.mem_nhds pq)
    filter_upwards [mark,az,bz] with y hm ha hb
    obtain ⟨ai,av⟩ := A.initial y ha
    obtain ⟨bi,bv⟩ := B.initial (κ y) hb.2
    change (φ (A.chart (0,y)),fderiv ℝ φ (A.chart (0,y)) (A.velocity (0,y))) =
      (B.chart (0,κ y),B.velocity (0,κ y))
    rw [ai,av,bi,bv,hm.1,hm.2]

/-- The resulting product-gauge metrics agree as tensor germs under the
ordinary spatial transition. Both the differential of the transition and
the original metric pullback are proved on arbitrary tangent vectors. -/
theorem CoordinateGeodesicChart.pairing_overlap (A : CoordinateGeodesicChart G c p)
    (κ : OpenPartialHomeomorph Spatial Spatial) (pk : p ∈ κ.source)
    (sk : ContDiffOn ℝ ∞ (κ : Spatial → Spatial) κ.source)
    (B : CoordinateGeodesicChart H d (κ p)) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Vec4) ∞ N)
    {φ : Vec4 → Vec4} {U V : Set Vec4} (uc : U ⊆ c.target) (vd : V ⊆ d.target)
    (iso : IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) U V φ)
    (pU : initialSlice p ∈ U) (mark : ∀ᶠ y in 𝓝 p,
      φ (initialSlice y) = initialSlice (κ y) ∧ fderiv ℝ φ (initialSlice y) (basisVec4 0) = basisVec4 0) :
    ∀ᶠ q in 𝓝 ((0:ℝ),p), ∀ a b : ST,
      B.pairing (spatialChange κ q) (fderiv ℝ (spatialChange κ) q a) (fderiv ℝ (spatialChange κ) q b)
        = A.pairing q a b := by
  let K := spatialChange (κ : Spatial → Spatial)
  let D : Set ST := Prod.snd ⁻¹' κ.source
  have oD : IsOpen D := κ.open_source.preimage continuous_snd
  have sK : ContDiffOn ℝ ∞ K D := contDiff_fst.contDiffOn.prodMk
    (sk.comp contDiff_snd.contDiffOn fun _ h => h)
  have kp : ContDiffAt ℝ ∞ K (0,p) := sK.contDiffAt (oD.mem_nhds pk)
  have germ : φ ∘ (A.chart : ST → Vec4) =ᶠ[𝓝 ((0:ℝ),p)] (B.chart : ST → Vec4) ∘ K := by
    filter_upwards [A.intertwines κ pk sk B hd uc vd iso pU mark] with q eq
    exact congrArg Prod.fst eq
  have ap : A.chart (0,p) ∈ U := (A.initial p A.center).1 ▸ pU
  have inU := (A.smooth.contDiffAt (A.chart.open_source.mem_nhds A.center)).continuousAt.tendsto
    (iso.isOpen_src.mem_nhds ap)
  have inB := kp.continuousAt.tendsto (B.chart.open_source.mem_nhds B.center)
  filter_upwards [germ.eventually_nhds, A.chart.open_source.mem_nhds A.center, oD.mem_nhds pk, inU, inB]
    with q eq ha hk hu hb
  intro a b
  have dA := (A.smooth.contDiffAt (A.chart.open_source.mem_nhds ha)).differentiableAt (by simp)
  have dB := (B.smooth.contDiffAt (B.chart.open_source.mem_nhds hb)).differentiableAt (by simp)
  have dK := (sK.contDiffAt (oD.mem_nhds hk)).differentiableAt (by simp)
  have dφ := (iso.contDiff.contDiffAt (iso.isOpen_src.mem_nhds hu)).differentiableAt (by simp)
  have atq : φ ∘ (A.chart : ST → Vec4) =ᶠ[𝓝 q] (B.chart : ST → Vec4) ∘ K := eq
  have deriv := atq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q dφ dA, fderiv_comp q dB dK] at deriv
  have jet (r : ST) : fderiv ℝ φ (A.chart q) (fderiv ℝ (A.chart : ST → Vec4) q r) =
      fderiv ℝ (B.chart : ST → Vec4) (K q) (fderiv ℝ K q r) :=
    congrArg (fun D : ST →L[ℝ] Vec4 => D r) deriv
  obtain hp : φ (A.chart q) = B.chart (K q) := atq.self_of_nhds
  change bilinForm4 (metricInChart4 H.toPseudoRiemannianMetric d (B.chart (K q)))
      (fderiv ℝ (B.chart : ST → Vec4) (K q) (fderiv ℝ K q a))
      (fderiv ℝ (B.chart : ST → Vec4) (K q) (fderiv ℝ K q b)) = _
  rw [←hp,←jet a,←jet b]
  exact pullbackSym2_4_to_bilinForm4 dφ (iso.pullback_metric _ hu) _ _

end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
variable {S M : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ,Vec3) ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ,Vec4) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,Vec4) M}

/-- Along a genuine spacelike marking in an adapted chart, the previously
constructed geodesics start at that marking with its actual future-choice
unit normal. The open spacetime neighborhood is restricted to the spatial
domain on which adaptation holds; no statement outside that patch is made. -/
theorem normal_exponential_chart (m : EmbeddedDevelopment.SpacelikeMarking G S)
    {u : OpenPartialHomeomorph S Vec3} {c : OpenPartialHomeomorph M Vec4} {D : Set Vec3}
    (adapted : EmbeddedDevelopment.SpacelikeMarking.Adapted m u c D) {p : Vec3} (pD : p ∈ D) :
    ∃ (A : CoordinateGeodesicChart G c p) (O : Set ST), IsOpen O ∧ ((0:ℝ),p) ∈ O ∧
      O ⊆ A.chart.source ∧ (∀ q ∈ O, q.2 ∈ D) ∧
      ∀ y, ((0:ℝ),y) ∈ O → let s := u.symm y
        c (m.map s) = A.chart (0,y) ∧
          mvfderiv 𝓘(ℝ,Vec4) c (m.map s) (m.normal s) = A.velocity (0,y) := by
  have init := adapted.ident p pD
  have inside : initialSlice p ∈ c.target := init.2.2.1 ▸ c.map_source init.2.1
  obtain ⟨A⟩ := coordinate_time_exponential_chart G c adapted.atlas inside
  let O : Set ST := A.chart.source ∩ Prod.snd ⁻¹' D
  refine ⟨A,O,A.chart.open_source.inter (adapted.spatial.preimage continuous_snd),
    ⟨A.center,pD⟩,inter_subset_left,fun _ h => h.2,?_⟩
  intro y hy
  obtain ⟨_,_,place,normal⟩ := adapted.ident y hy.2
  obtain ⟨pos,vel⟩ := A.initial y hy.1
  exact ⟨place.trans pos.symm,normal.trans vel.symm⟩

end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

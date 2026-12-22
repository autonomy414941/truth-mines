module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.LocalTransportGerm
public import TruthMines.VacuumTrappedSurfaces.IsometryGermRigidity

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
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
set_option autoImplicit false
local notation "Spatial" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => ℝ × Spatial

/-- Jointly smooth three-parameter families of local solutions of smooth finite
dimensional ODEs (the zero spatial flux specialization of the native local
symmetric Cauchy theorem). Uniqueness holds as a joint germ for all smooth
competing families solving the original equation. -/
private theorem local_family_ode {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ ι ≃L[ℝ] E) {U : Set E} (oU : IsOpen U)
    (F : E → E) (sF : ContDiffOn ℝ ∞ F U) {Ω : Set Spatial} (oΩ : IsOpen Ω)
    {a : Spatial} (aΩ : a ∈ Ω) (initial : Spatial → E) (si : ContDiffOn ℝ ∞ initial Ω)
    (aU : initial a ∈ U) :
    ∃ (N : Set ST) (u : ST → E), IsOpen N ∧ ((0:ℝ),a) ∈ N ∧ ContDiffOn ℝ ∞ u N ∧
      (∀ q ∈ N, u q ∈ U ∧ HasDerivAt (fun t => u (t,q.2)) (F (u q)) q.1) ∧
      (∀ y, ((0:ℝ),y) ∈ N → y ∈ Ω ∧ u (0,y) = initial y) ∧
      ∀ (O : Set ST) (v : ST → E), IsOpen O → ((0:ℝ),a) ∈ O → ContDiffOn ℝ ∞ v O →
        (∀ᶠ y in 𝓝 a, v (0,y) = initial y) →
        (∀ q ∈ O, HasDerivAt (fun t => v (t,q.2)) (F (v q)) q.1) → u =ᶠ[𝓝 ((0:ℝ),a)] v := by
  classical
  let V := EuclideanSpace ℝ ι
  let W : Set (ST × V) := (fun q => L q.2) ⁻¹' U
  let g : ST × V → V := fun q => L.symm (F (L q.2))
  let A : Fin 3 → (ST × V) → V →L[ℝ] V := fun _ _ => 0
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have ow : IsOpen W := oU.preimage (L.continuous.comp continuous_snd)
  have sg : ContDiffOn ℝ ∞ g W := L.symm.contDiff.comp_contDiffOn
    (sF.comp ((L.contDiff.comp contDiff_snd).contDiffOn) (fun _ h => h))
  have hi : (((0:ℝ),a), L.symm (initial a)) ∈ W := by
    change L (L.symm (initial a)) ∈ U
    simpa using aU
  obtain ⟨N,u,onN,an,su,eqn,init,unique⟩ := LocalCone.smooth_local_symmetric_cauchy b A g W ow
    (fun _ => contDiffOn_const) sg (fun _ _ _ => by simp [A,LinearMap.IsSymmetric])
    a Ω oΩ aΩ (fun y => L.symm (initial y)) (L.symm.contDiff.comp_contDiffOn si) hi
  refine ⟨N,L ∘ u,onN,an,L.contDiff.comp_contDiffOn su,?_,?_,?_⟩
  · intro q hq
    obtain ⟨inside,h⟩ := eqn q hq
    have ev : HasDerivAt (fun t => u (t,q.2)) (L.symm (F (L (u q)))) q.1 := by
      simpa [physicalTransport,coefficientPhase,A,g] using h
    have h' := L.hasFDerivAt.comp_hasDerivAt q.1 ev
    change HasDerivAt (fun t : ℝ => L (u (t,q.2))) (L (L.symm (F (L (u q))))) q.1 at h'
    rw [L.apply_symm_apply] at h'
    exact ⟨inside,h'⟩
  · intro y hy
    obtain ⟨yy,mark⟩ := init y hy
    exact ⟨yy,by simp [Function.comp_apply,mark]⟩
  · intro O v oO ao sv starting flow
    have data : ∀ᶠ y in 𝓝 a, L.symm (v (0,y)) = L.symm (initial y) :=
      starting.mono fun _ h => congrArg L.symm h
    have sol (q : ST) (hq : q ∈ O) :
        HasDerivAt (fun t => L.symm (v (t,q.2)))
          (physicalTransport b A g q.1 (fun y => L.symm (v (q.1,y))) q.2) q.1 := by
      have rhs : physicalTransport b A g q.1 (fun y => L.symm (v (q.1,y))) q.2 = L.symm (F (v q)) := by
        simp [physicalTransport,coefficientPhase,A,g]
      rw [rhs]
      exact L.symm.hasFDerivAt.comp_hasDerivAt q.1 (flow q hq)
    have eq := unique O (L.symm ∘ v) oO ao (L.symm.contDiff.comp_contDiffOn sv) data sol
    filter_upwards [eq] with q h
    change L (u q) = v q
    exact (congrArg L h).trans (L.apply_symm_apply _)

end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open scoped Manifold
namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
open IsometryGerm
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ,Vec4) ∞ M]

/-- First-order form of the true Levi--Civita geodesic equation in a chart. -/
def chartSpray (G : PseudoRiemannianMetric 𝓘(ℝ,Vec4) M) (c : OpenPartialHomeomorph M Vec4)
    (z : Vec4 × Vec4) : Vec4 × Vec4 := (z.2,-symbol G c z.1 z.2 z.2)

/-- Local normal lines are actual affinely parametrized geodesics and depend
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
  exact local_family_ode (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 4) (κ := Fin 4))
    (c.open_target.preimage continuous_fst) (chartSpray G c) smooth oΩ hp
    (fun y => (initial y,velocity y)) (si.prodMk sv) src
end TruthMines.VacuumTrappedSurfaces.NormalDevelopment

open TruthMines.VacuumTrappedSurfaces.IsometryGerm
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.VacuumTrappedSurfaces.NormalDevelopment
local notation "Spatial" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => ℝ × Spatial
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
local notation "Spatial" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => ℝ × Spatial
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

/-- In a spacetime chart aligned with the marking's normal and initial
three coordinates, start the true connection geodesic at each marked point
in that direction. The resulting normal exponential is a smooth local
diffeomorphism; its parameter need not be a pre-existing geodesic coordinate. -/
theorem normal_exponential_chart (G : LorentzianMetric 𝓘(ℝ,Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Vec4) ∞ M)
    {p : Spatial} (hp : initialSlice p ∈ c.target) :
    ∃ (e : OpenPartialHomeomorph ST Vec4) (v : ST → Vec4),
      ((0:ℝ),p) ∈ e.source ∧ e.target ⊆ c.target ∧
      ContDiffOn ℝ ∞ (e : ST → Vec4) e.source ∧ ContDiffOn ℝ ∞ (e.symm : Vec4 → ST) e.target ∧
      ContDiffOn ℝ ∞ v e.source ∧
      (∀ y, ((0:ℝ),y) ∈ e.source → e (0,y) = initialSlice y ∧ v (0,y) = basisVec4 0) ∧
      ∀ q ∈ e.source, HasDerivAt (fun t => (e (t,q.2),v (t,q.2)))
        (chartSpray G.toPseudoRiemannianMetric c (e q,v q)) q.1 := by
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
  refine ⟨e,v,pe,?_,se,si,sv.mono sub,?_,?_⟩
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
local notation "Spatial" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => ℝ × Spatial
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

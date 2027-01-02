/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingRegularShell
public import TruthMines.Results.MyersPerryRigidity.HorizonSeed
public import TruthMines.Results.MyersPerryRigidity.NullTransverse
public import TruthMines.Results.MyersPerryRigidity.HorizonConstraint
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Surface-gravity normalization and connection one-form on the toroidal
null cylinder `{RingOptics.level ν = 1}` without assuming horizon symmetry. -/

@[expose] public noncomputable section
open Set Matrix Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity
  (coords translate stationaryOn TimeInvariant)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov shape symm_Hess)
open TruthMines.Results.MyersPerryRigidity.Radial
  (zeroTime zero_tr time_zero undo tr_time)
open TruthMines.Results.MyersPerryRigidity.Flow (Conserved Solves System run)
open TruthMines.Results.MyersPerryRigidity.LC
  (nabla smooth_vector vector_action hessian smooth_map apply_deriv fixed_deriv
   curvature curvatureMap trace_zero perpendicular scale along deformation)
open TruthMines.Results.MyersPerryRigidity.Surface
  (omega omega_apply curl trace_restriction dual transverse)


namespace TruthMines.Results.BlackRingRigidity.RingHorizonSurface
open RingModel RingComparison Toroidal RingRegularShell

section ToroidalCylinder
variable {ν : ℝ} {g : MetricField} {U : Set E} {m : Sym2Field5} {V : VecField5} {x : Vec5}

def tHorizon (ν : ℝ) : Set Vec5 := {x | RingOptics.level ν x = 1}
def tNormal (ν : ℝ) (m : Sym2Field5) : VecField5 := vector m (RingOptics.level ν)
def tProj1 (ν : ℝ) (x : Vec5) : Vec5 := RingOptics.project ν 1 x
def tProj0 (ν : ℝ) (x : Vec5) : Vec5 := zeroTime (tProj1 ν x)
def tJoint (ν : ℝ) (q : ℝ × Vec5) : Vec5 := RingOptics.project ν q.1 q.2

theorem valid_one (_hν : 0 < ν) (hν1 : ν < 1) : validLevel ν 1 :=
  ⟨zero_lt_one, by simpa using hν1⟩

theorem tHorizon_mem (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    x ∈ RingOptics.domain ν :=
  RingOptics.horizon_mem hν hν1 hx

theorem translate_tHorizon (t : ℝ) : MapsTo (translate t) (tHorizon ν) (tHorizon ν) := by
  intro y hy
  change RingOptics.level ν (translate t y) = 1
  rw [RingOptics.level_translate]
  exact hy

theorem domain_stable (hν : 0 < ν) (t : ℝ) :
    MapsTo (translate t) (RingOptics.domain ν) (RingOptics.domain ν) := by
  intro y hy
  apply (levelDomain_iff hν (coords (translate t y))).mpr
  change validLevel ν (RingOptics.level ν (translate t y))
  rw [RingOptics.level_translate]
  exact (levelDomain_iff hν (coords y)).mp hy

theorem connected_tLevel1 (hν : 0 < ν) (hν1 : ν < 1) : IsPreconnected (tLevel ν 1) := by
  have hp := (Toroidal.section_pathConnected hν zero_lt_one (by simpa using hν1)).isConnected.isPreconnected
  have he : tLevel ν 1 = coords.symm '' {z : E | z 0 = 0 ∧ rho ν z = 1} := by
    ext y
    constructor
    · intro hy
      exact ⟨coords y, hy, coords.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      change coords.symm z 0 = 0 ∧ rho ν (coords (coords.symm z)) = 1
      rw [coords.apply_symm_apply]
      exact hz
  rw [he]
  exact hp.image _ coords.symm.continuous.continuousOn

theorem connected_tHorizon (hν : 0 < ν) (hν1 : ν < 1) : IsPreconnected (tHorizon ν) := by
  let f := fun z : ℝ × Vec5 => translate z.1 z.2
  have hc : Continuous f := by unfold f translate; fun_prop
  have he : tHorizon ν = f '' (univ ×ˢ tLevel ν 1) := by
    ext y
    constructor
    · intro hy
      refine ⟨(y 0, zeroTime y), ⟨mem_univ _, time_zero y, (zero_tLevel ν y).trans hy⟩, undo y⟩
    · rintro ⟨⟨t, z⟩, ⟨_, hz⟩, rfl⟩
      change RingOptics.level ν (translate t z) = 1
      rw [RingOptics.level_translate]
      exact hz.2
  rw [he]
  exact (isPreconnected_univ.prod (connected_tLevel1 hν hν1)).image _ hc.continuousOn

theorem tProj1_time (ν : ℝ) (x : Vec5) : tProj1 ν x 0 = x 0 := rfl

theorem tProj0_eq_sub (ν : ℝ) (x : Vec5) :
    tProj0 ν x = tProj1 ν x - x 0 • basisVec5 0 := by
  simp [tProj0, zeroTime, translate, tProj1_time, sub_eq_add_neg, neg_smul]

theorem tProj0_time (ν : ℝ) (x : Vec5) : tProj0 ν x 0 = 0 := time_zero _

theorem tProj0_translate (ν t : ℝ) (x : Vec5) :
    tProj0 ν (translate t x) = tProj0 ν x := by
  unfold tProj0 tProj1
  rw [project_translate, zero_tr]

theorem tProj1_mem (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) :
    tProj1 ν x ∈ tHorizon ν :=
  RingOptics.project_level hν (valid_one hν hν1) hx

theorem tProj0_level (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) :
    tProj0 ν x ∈ tLevel ν 1 :=
  ⟨tProj0_time ν x, (zero_tLevel ν _).trans (tProj1_mem hν hν1 hx)⟩

theorem tProj0_horizon (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) :
    tProj0 ν x ∈ tHorizon ν :=
  (tProj0_level hν hν1 hx).2

theorem tProj0_cd (hν : 0 < ν) (hν1 : ν < 1) :
    ContDiffOn ℝ ∞ (tProj0 ν) (RingOptics.domain ν) :=
  TruthMines.Results.MyersPerryRigidity.Radial.smooth_zero.comp_contDiffOn
    (project_cdOn hν (valid_one hν hν1))

theorem tProj0_diff (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) :
    DifferentiableAt ℝ (tProj0 ν) x :=
  ((tProj0_cd hν hν1).contDiffAt ((RingOptics.domain_open ν).mem_nhds hx)).differentiableAt (by simp)

theorem level_diff (hν : 0 < ν) (hx : x ∈ RingOptics.domain ν) :
    DifferentiableAt ℝ (RingOptics.level ν) x :=
  (((RingOptics.level_cd hν).contDiffAt ((RingOptics.domain_open ν).mem_nhds hx)).differentiableAt
    (by simp))

theorem dr_translate (hν : 0 < ν) (hx : x ∈ RingOptics.domain ν) (t : ℝ) :
    fderiv ℝ (RingOptics.level ν) (translate t x) = fderiv ℝ (RingOptics.level ν) x := by
  have he : RingOptics.level ν ∘ translate t = RingOptics.level ν :=
    funext (RingOptics.level_translate ν t)
  have ht : HasFDerivAt (translate t) (ContinuousLinearMap.id ℝ Vec5) x :=
    (hasFDerivAt_id x).add_const _
  have hd := (level_diff hν (domain_stable hν t hx)).hasFDerivAt.comp x ht
  rw [ContinuousLinearMap.comp_id, he] at hd
  exact hd.fderiv.symm

theorem tProj0_time_slot (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) (v : Vec5) :
    fderiv ℝ (tProj0 ν) x v 0 = 0 := by
  have hh := (proj5CLM 0).hasFDerivAt.comp x (tProj0_diff hν hν1 hx).hasFDerivAt
  have he : proj5CLM 0 ∘ tProj0 ν = fun _ => (0 : ℝ) := funext (tProj0_time ν)
  rw [he] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_const _ _)) v

theorem tProj0_tangent (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) (v : Vec5) :
    fderiv ℝ (RingOptics.level ν) (tProj0 ν x) (fderiv ℝ (tProj0 ν) x v) = 0 := by
  have hd := (level_diff hν (tHorizon_mem hν hν1 (tProj0_horizon hν hν1 hx))).hasFDerivAt.comp x
    (tProj0_diff hν hν1 hx).hasFDerivAt
  have he : RingOptics.level ν ∘ tProj0 ν =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(RingOptics.domain_open ν).mem_nhds hx] with y hy
    exact tProj0_horizon hν hν1 hy
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq he)) v

theorem tSplit_point (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) :
    translate (x 0) (RingOptics.project ν (RingOptics.level ν x) (tProj0 ν x)) = x := by
  rw [← project_translate]
  have hu : translate (x 0) (tProj0 ν x) = tProj1 ν x := by
    have ht : (tProj1 ν x) 0 = x 0 := rfl
    simpa [tProj0, ht] using undo (tProj1 ν x)
  rw [hu]
  unfold tProj1 RingOptics.project
  rw [coords.apply_symm_apply,
    bandTransport_compose hν (valid_one hν hν1) _ ((levelDomain_iff hν _).mp hx)]
  exact RingOptics.project_identity hν hx

theorem tSplit_zero (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) {v : Vec5}
    (ht : v 0 = 0) (hl : fderiv ℝ (RingOptics.level ν) x v = 0)
    (hp : fderiv ℝ (tProj0 ν) x v = 0) : v = 0 := by
  let Φ : ℝ × ℝ × Vec5 → Vec5 := fun q => translate q.1 (RingOptics.project ν q.2.1 q.2.2)
  let G : Vec5 → ℝ × ℝ × Vec5 := fun y => (y 0, RingOptics.level ν y, tProj0 ν y)
  have hvx : validLevel ν (RingOptics.level ν x) := (levelDomain_iff hν (coords x)).mp hx
  have hp0 : tProj0 ν x ∈ RingOptics.domain ν := tHorizon_mem hν hν1 (tProj0_horizon hν hν1 hx)
  have hJ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × Vec5 => RingOptics.project ν q.2.1 q.2.2) (G x) := by
    change ContDiffAt ℝ ∞ ((fun z : ℝ × Vec5 => RingOptics.project ν z.1 z.2) ∘ Prod.snd) (G x)
    exact (RingOptics.joint_cd hν hvx hp0).comp (G x) contDiff_snd.contDiffAt
  have hΦ : DifferentiableAt ℝ Φ (G x) := by
    have hc : ContDiffAt ℝ ∞ Φ (G x) :=
      hJ.add (contDiff_fst.contDiffAt.smul contDiffAt_const)
    exact hc.differentiableAt (by simp)
  have hG : HasFDerivAt G
      ((proj5CLM 0).prod ((fderiv ℝ (RingOptics.level ν) x).prod (fderiv ℝ (tProj0 ν) x))) x :=
    (proj5CLM 0).hasFDerivAt.prodMk
      ((level_diff hν hx).hasFDerivAt.prodMk (tProj0_diff hν hν1 hx).hasFDerivAt)
  have he : Φ ∘ G =ᶠ[𝓝 x] id := by
    filter_upwards [(RingOptics.domain_open ν).mem_nhds hx] with y hy
    exact tSplit_point hν hν1 hy
  have hcomp := (hΦ.hasFDerivAt.comp x hG).unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  have hv := DFunLike.congr_fun hcomp.symm v
  have ht' : (proj5CLM 0) v = 0 := ht
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ht', hl, hp,
    show ((0 : ℝ), (0 : ℝ), (0 : Vec5)) = 0 from rfl, map_zero] at hv
  exact hv

theorem congr_tTangent {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F H : Vec5 → B} (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν)
    (hf : DifferentiableAt ℝ F x) (hh : DifferentiableAt ℝ H x)
    (he : EqOn F H (tHorizon ν)) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    fderiv ℝ F x u = fderiv ℝ H x u := by
  have hdom := tHorizon_mem hν hν1 hx
  have hp1 : tProj1 ν x = x := by
    simpa [tProj1, show RingOptics.level ν x = 1 from hx] using RingOptics.project_identity hν hdom
  have h : F ∘ tProj1 ν =ᶠ[𝓝 x] H ∘ tProj1 ν := by
    filter_upwards [(RingOptics.domain_open ν).mem_nhds hdom] with y hy
    exact he (tProj1_mem hν hν1 hy)
  have hp_diff : DifferentiableAt ℝ (tProj1 ν) x :=
    ((RingOptics.project_cd hν (valid_one hν hν1) hdom).differentiableAt (by simp))
  have hd := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ F (tProj1 ν x) by rwa [hp1]) hp_diff,
    fderiv_comp _ (show DifferentiableAt ℝ H (tProj1 ν x) by rwa [hp1]) hp_diff] at hd
  have ht' : fderiv ℝ (tProj1 ν) x u = u := by
    have hp := RingOptics.project_tangent hν hdom hu
    rw [show RingOptics.level ν x = 1 from hx] at hp
    exact hp
  simpa only [ContinuousLinearMap.comp_apply, ht', hp1] using DFunLike.congr_fun hd u

theorem tNabla_congr {Y Z : VecField5} (m : Sym2Field5) (hν : 0 < ν) (hν1 : ν < 1)
    (hx : x ∈ tHorizon ν) (hy : DifferentiableAt ℝ Y x) (hz : DifferentiableAt ℝ Z x)
    (he : EqOn Y Z (tHorizon ν)) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    nabla m Y x u = nabla m Z x u := by
  rw [MyersPerryRigidity.LC.value, MyersPerryRigidity.LC.value,
    congr_tTangent hν hν1 hx hy hz he hu, he hx]

theorem tJoint_open (_hν : 0 < ν) :
    IsOpen (Ioo (0 : ℝ) (ν⁻¹) ×ˢ RingOptics.domain ν) :=
  isOpen_Ioo.prod (RingOptics.domain_open ν)

theorem tJoint_cdOn (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (tJoint ν) (Ioo (0 : ℝ) (ν⁻¹) ×ˢ RingOptics.domain ν) := by
  intro q hq
  exact (RingOptics.joint_cd hν ((validLevel_iff hν).mpr hq.1) hq.2).contDiffWithinAt

structure tField (ν : ℝ) (V : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ V (tHorizon ν)
  stationary : stationaryOn V (tHorizon ν)
  tangent : ∀ p ∈ tHorizon ν, fderiv ℝ (RingOptics.level ν) p (V p) = 0

def tLift (ν : ℝ) (V : VecField5) (x : Vec5) : Vec5 :=
  fderiv ℝ (tJoint ν) (RingOptics.level ν x, tProj1 ν x) (0, V (tProj1 ν x))

def tAction (ν : ℝ) (V : VecField5) : ℝ → Vec5 → Vec5 :=
  run (tLift ν V) (RingOptics.domain ν)

theorem tLift_eq_project (hν : 0 < ν) (hν1 : ν < 1) (V : VecField5)
    (hx : x ∈ RingOptics.domain ν) :
    tLift ν V x =
      fderiv ℝ (RingOptics.project ν (RingOptics.level ν x)) (tProj1 ν x) (V (tProj1 ν x)) := by
  have hv : validLevel ν (RingOptics.level ν x) := (levelDomain_iff hν (coords x)).mp hx
  have hp1 : tProj1 ν x ∈ RingOptics.domain ν := tHorizon_mem hν hν1 (tProj1_mem hν hν1 hx)
  have hJ := ((RingOptics.joint_cd hν hv hp1).differentiableAt (by simp)).hasFDerivAt
  have harg : HasFDerivAt (fun y : Vec5 => (RingOptics.level ν x, y))
      ((0 : Vec5 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec5)) (tProj1 ν x) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hcomp := (hJ.comp (tProj1 ν x) harg).fderiv
  exact (DFunLike.congr_fun hcomp (V (tProj1 ν x))).symm

namespace tField
variable (d : tField ν V)
include d

theorem smooth_lift (hν : 0 < ν) (hν1 : ν < 1) :
    ContDiffOn ℝ ∞ (tLift ν V) (RingOptics.domain ν) := by
  have hJ := (tJoint_cdOn hν).fderiv_of_isOpen (m := ∞) (tJoint_open hν) (by simp)
  have harg : ContDiffOn ℝ ∞ (fun y : Vec5 => (RingOptics.level ν y, tProj1 ν y))
      (RingOptics.domain ν) :=
    (RingOptics.level_cd hν).prodMk (project_cdOn hν (valid_one hν hν1))
  have hm : MapsTo (fun y : Vec5 => (RingOptics.level ν y, tProj1 ν y))
      (RingOptics.domain ν) (Ioo (0 : ℝ) (ν⁻¹) ×ˢ RingOptics.domain ν) := by
    intro y hy
    exact ⟨(validLevel_iff hν).mp ((levelDomain_iff hν (coords y)).mp hy),
      tHorizon_mem hν hν1 (tProj1_mem hν hν1 hy)⟩
  have hV : ContDiffOn ℝ ∞ (fun y : Vec5 => ((0 : ℝ), V (tProj1 ν y))) (RingOptics.domain ν) :=
    contDiffOn_const.prodMk (d.smooth.comp (project_cdOn hν (valid_one hν hν1))
      (fun _ hy => tProj1_mem hν hν1 hy))
  exact (hJ.comp harg hm).clm_apply hV

theorem lift_stationary (hν : 0 < ν) (hν1 : ν < 1) :
    stationaryOn (tLift ν V) (RingOptics.domain ν) := by
  intro y hy t
  have hyt := domain_stable hν t hy
  rw [tLift_eq_project hν hν1 V hyt, tLift_eq_project hν hν1 V hy]
  rw [RingOptics.level_translate]
  have hp1_tr : tProj1 ν (translate t y) = translate t (tProj1 ν y) := project_translate ν 1 t y
  rw [hp1_tr, d.stationary _ (tProj1_mem hν hν1 hy) t]
  let P := RingOptics.project ν (RingOptics.level ν y)
  have hv : validLevel ν (RingOptics.level ν y) := (levelDomain_iff hν (coords y)).mp hy
  have hz := tHorizon_mem hν hν1 (tProj1_mem hν hν1 hy)
  have hzt := domain_stable hν t hz
  have hP1 := ((RingOptics.project_cd hν hv hz).differentiableAt (by simp)).hasFDerivAt
  have hP2 := ((RingOptics.project_cd hν hv hzt).differentiableAt (by simp)).hasFDerivAt
  have htr : HasFDerivAt (translate t) (ContinuousLinearMap.id ℝ Vec5) (tProj1 ν y) :=
    (hasFDerivAt_id _).add_const _
  have he : P ∘ translate t = translate t ∘ P := funext (project_translate ν (RingOptics.level ν y) t)
  have hlhs := hP2.comp (tProj1 ν y) htr
  have hrhs := ((hasFDerivAt_id (P (tProj1 ν y))).add_const (t • basisVec5 0)).comp (tProj1 ν y) hP1
  rw [he] at hlhs
  have hfeq := hlhs.unique hrhs
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at hfeq
  exact DFunLike.congr_fun hfeq _

theorem agrees (hν : 0 < ν) (hν1 : ν < 1) : EqOn (tLift ν V) V (tHorizon ν) := by
  intro y hy
  have hdom := tHorizon_mem hν hν1 hy
  rw [tLift_eq_project hν hν1 V hdom]
  have hp1 : tProj1 ν y = y := by
    simpa [tProj1, show RingOptics.level ν y = 1 from hy] using RingOptics.project_identity hν hdom
  rw [hp1]
  exact RingOptics.project_tangent hν hdom (d.tangent y hy)

omit d in
theorem conserved (hν : 0 < ν) (hν1 : ν < 1) :
    Conserved (RingOptics.domain ν) (tLift ν V) (RingOptics.level ν) := by
  refine ⟨fun _ hy => level_diff hν hy, fun y hy => ?_⟩
  rw [tLift_eq_project hν hν1 V hy]
  let b := RingOptics.level ν y
  have hvb : validLevel ν b := (levelDomain_iff hν (coords y)).mp hy
  have hz := tHorizon_mem hν hν1 (tProj1_mem hν hν1 hy)
  have hPx : RingOptics.project ν b (tProj1 ν y) = y := by
    unfold tProj1 RingOptics.project
    rw [coords.apply_symm_apply,
      bandTransport_compose hν (valid_one hν hν1) _ ((levelDomain_iff hν _).mp hy)]
    exact RingOptics.project_identity hν hy
  have hP := ((RingOptics.project_cd hν hvb hz).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (RingOptics.level ν) (fderiv ℝ (RingOptics.level ν) y)
      (RingOptics.project ν b (tProj1 ν y)) := by
    rw [hPx]; exact (level_diff hν hy).hasFDerivAt
  have he : RingOptics.level ν ∘ RingOptics.project ν b =ᶠ[𝓝 (tProj1 ν y)] fun _ => b := by
    filter_upwards [(RingOptics.domain_open ν).mem_nhds hz] with w hw
    exact RingOptics.project_level hν hvb hw
  have hcomp := (hL.comp (tProj1 ν y) hP).unique ((hasFDerivAt_const b _).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hcomp (V (tProj1 ν y))

theorem complete (hν : 0 < ν) (hν1 : ν < 1) :
    Solves (tLift ν V) (RingOptics.domain ν) (tAction ν V) := by
  apply (tField.conserved hν hν1).complete ⟨RingOptics.domain_open ν, d.smooth_lift hν hν1⟩
    (domain_stable hν) (d.lift_stationary hν hν1)
  intro y hy
  have hvy := (validLevel_iff hν).mp ((levelDomain_iff hν (coords y)).mp hy)
  refine ⟨tLevel ν (RingOptics.level ν y), compact_tLevel hν hvy.1 hvy.2, ?_, ?_⟩
  · intro z hz
    apply (levelDomain_iff hν (coords z)).mpr
    change validLevel ν (RingOptics.level ν z)
    rw [hz.2]
    exact (levelDomain_iff hν (coords y)).mp hy
  · exact fun z _ he => ⟨time_zero _, (zero_tLevel ν z).trans he⟩

theorem level_orbit (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ RingOptics.domain ν) (t : ℝ) :
    RingOptics.level ν (tAction ν V t x) = RingOptics.level ν x :=
  (tField.conserved hν hν1).on_orbit (d.complete hν hν1) hx t

theorem horizon_mem (hν : 0 < ν) (hν1 : ν < 1) (t : ℝ) :
    MapsTo (tAction ν V t) (tHorizon ν) (tHorizon ν) :=
  fun _ hx => (d.level_orbit hν hν1 (tHorizon_mem hν hν1 hx) t).trans hx

theorem commutes (hν : 0 < ν) (hν1 : ν < 1) (t u : ℝ) (hx : x ∈ RingOptics.domain ν) :
    tAction ν V t (translate u x) = translate u (tAction ν V t x) := by
  apply (d.complete hν hν1).agree (f := fun s => translate u (tAction ν V s x))
    (domain_stable hν u hx) _ (by rw [(d.complete hν hν1).initial x hx])
  intro s _
  have ha := (d.complete hν hν1).maps s hx
  have he := ((d.complete hν hν1).ode _ hx s).add_const (u • basisVec5 0)
  exact ⟨he.congr_deriv (d.lift_stationary hν hν1 _ ha u).symm, domain_stable hν u ha⟩

omit d in
theorem lift_time (hν : 0 < ν) (hν1 : ν < 1) (ht : ∀ p ∈ tHorizon ν, V p 0 = 0)
    (hx : x ∈ RingOptics.domain ν) : tLift ν V x 0 = 0 := by
  rw [tLift_eq_project hν hν1 V hx]
  let b := RingOptics.level ν x
  have hvb : validLevel ν b := (levelDomain_iff hν (coords x)).mp hx
  have hz := tHorizon_mem hν hν1 (tProj1_mem hν hν1 hx)
  have hP := ((RingOptics.project_cd hν hvb hz).differentiableAt (by simp)).hasFDerivAt
  have he : proj5CLM 0 ∘ RingOptics.project ν b = proj5CLM 0 := funext fun _ => rfl
  have hcomp := (proj5CLM 0).hasFDerivAt.comp (tProj1 ν x) hP
  rw [he] at hcomp
  have hfeq := hcomp.unique (proj5CLM 0).hasFDerivAt
  exact (DFunLike.congr_fun hfeq (V (tProj1 ν x))).trans (ht _ (tProj1_mem hν hν1 hx))

theorem space_time (hν : 0 < ν) (hν1 : ν < 1) (ht : ∀ p ∈ tHorizon ν, V p 0 = 0)
    (hx : x ∈ RingOptics.domain ν) (t : ℝ) :
    tAction ν V t x 0 = x 0 := by
  have he : Conserved (RingOptics.domain ν) (tLift ν V) (proj5CLM 0) := by
    refine ⟨fun _ _ => (proj5CLM 0).differentiableAt, fun y hy => ?_⟩
    rw [ContinuousLinearMap.fderiv]
    exact tField.lift_time hν hν1 ht hy
  exact he.on_orbit (d.complete hν hν1) hx t

theorem proj0_velocity (hν : 0 < ν) (hν1 : ν < 1) (ht : ∀ p ∈ tHorizon ν, V p 0 = 0)
    (hx : x ∈ RingOptics.domain ν) :
    fderiv ℝ (tProj0 ν) x (tLift ν V x) = tLift ν V (tProj0 ν x) := by
  have hvb : validLevel ν (RingOptics.level ν x) := (levelDomain_iff hν (coords x)).mp hx
  have hz := tHorizon_mem hν hν1 (tProj1_mem hν hν1 hx)
  have hPx : RingOptics.project ν (RingOptics.level ν x) (tProj1 ν x) = x := by
    unfold tProj1 RingOptics.project
    rw [coords.apply_symm_apply,
      bandTransport_compose hν (valid_one hν hν1) _ ((levelDomain_iff hν _).mp hx)]
    exact RingOptics.project_identity hν hx
  have hP := ((RingOptics.project_cd hν hvb hz).differentiableAt (by simp)).hasFDerivAt
  have hP0 : HasFDerivAt (tProj0 ν) (fderiv ℝ (tProj0 ν) x)
      (RingOptics.project ν (RingOptics.level ν x) (tProj1 ν x)) := by
    rw [hPx]; exact (tProj0_diff hν hν1 hx).hasFDerivAt
  have he : tProj0 ν ∘ RingOptics.project ν (RingOptics.level ν x) =ᶠ[𝓝 (tProj1 ν x)] tProj0 ν := by
    filter_upwards [(RingOptics.domain_open ν).mem_nhds hz] with w hw
    dsimp only [Function.comp_apply, tProj0, tProj1, RingOptics.project]
    rw [coords.apply_symm_apply,
      bandTransport_compose hν hvb _ ((levelDomain_iff hν _).mp hw)]
  have hcomp := (hP0.comp (tProj1 ν x) hP).unique
    ((tProj0_diff hν hν1 hz).hasFDerivAt.congr_of_eventuallyEq he)
  rw [tLift_eq_project hν hν1 V hx]
  have hv := DFunLike.congr_fun hcomp (V (tProj1 ν x))
  change fderiv ℝ (tProj0 ν) x
      (fderiv ℝ (RingOptics.project ν (RingOptics.level ν x)) (tProj1 ν x) (V (tProj1 ν x))) =
    fderiv ℝ (tProj0 ν) (tProj1 ν x) (V (tProj1 ν x)) at hv
  rw [hv, d.agrees hν hν1 (tProj0_horizon hν hν1 hx)]
  have hp1_diff : DifferentiableAt ℝ (tProj1 ν) (tProj1 ν x) :=
    ((RingOptics.project_cd hν (valid_one hν hν1) hz).differentiableAt (by simp))
  have hsub : HasFDerivAt (tProj0 ν)
      (fderiv ℝ (tProj1 ν) (tProj1 ν x) - (proj5CLM 0).smulRight (basisVec5 0)) (tProj1 ν x) := by
    have h1 := hp1_diff.hasFDerivAt.sub ((proj5CLM 0).hasFDerivAt.smul_const (basisVec5 0))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact tProj0_eq_sub ν w
  rw [hsub.fderiv]
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply]
  change fderiv ℝ (tProj1 ν) (tProj1 ν x) (V (tProj1 ν x)) -
    (V (tProj1 ν x) 0) • basisVec5 0 = V (tProj0 ν x)
  have htan1 : fderiv ℝ (tProj1 ν) (tProj1 ν x) (V (tProj1 ν x)) = V (tProj1 ν x) := by
    have hl1 : RingOptics.level ν (tProj1 ν x) = 1 := tProj1_mem hν hν1 hx
    have hp := RingOptics.project_tangent hν hz (d.tangent _ hl1)
    rw [hl1] at hp
    exact hp
  rw [htan1, ht _ (tProj1_mem hν hν1 hx), zero_smul, sub_zero]
  simpa [tProj0, zeroTime] using (d.stationary _ (tProj1_mem hν hν1 hx) (-(tProj1 ν x 0))).symm

theorem proj0_commute (hν : 0 < ν) (hν1 : ν < 1) (ht : ∀ p ∈ tHorizon ν, V p 0 = 0)
    (hx : x ∈ RingOptics.domain ν) (t : ℝ) :
    tAction ν V t (tProj0 ν x) = tProj0 ν (tAction ν V t x) := by
  have hp0 := tHorizon_mem hν hν1 (tProj0_horizon hν hν1 hx)
  apply (d.complete hν hν1).agree (f := fun s => tProj0 ν (tAction ν V s x)) hp0 _
    (by rw [(d.complete hν hν1).initial x hx])
  intro s _
  have hs := (d.complete hν hν1).maps s hx
  have he := (tProj0_diff hν hν1 hs).hasFDerivAt.comp_hasDerivAt s ((d.complete hν hν1).ode x hx s)
  exact ⟨he.congr_deriv (d.proj0_velocity hν hν1 ht hs),
    tHorizon_mem hν hν1 (tProj0_horizon hν hν1 hs)⟩

theorem invariant_compact (hν : 0 < ν) (hν1 : ν < 1) (ht : ∀ p ∈ tHorizon ν, V p 0 = 0)
    (hx : x ∈ RingOptics.domain ν) :
    ∃ K, IsCompact K ∧ x ∈ interior K ∧ K ⊆ RingOptics.domain ν ∧
      ∀ s, MapsTo (tAction ν V s) K K := by
  have hvx := (validLevel_iff hν).mp ((levelDomain_iff hν (coords x)).mp hx)
  let a := min (RingOptics.level ν x / 2) ((ν⁻¹ - RingOptics.level ν x) / 2)
  have ha : 0 < a := lt_min (half_pos hvx.1) (half_pos (sub_pos.mpr hvx.2))
  have hau : RingOptics.level ν x + a < ν⁻¹ := by
    have : a ≤ (ν⁻¹ - RingOptics.level ν x) / 2 := min_le_right _ _
    linarith
  have hal : 0 < RingOptics.level ν x - a := by
    have : a ≤ RingOptics.level ν x / 2 := min_le_left _ _
    linarith
  let b := |x 0| + 1
  let H := fun z : ℝ × Vec5 => translate z.1 z.2
  let K := H '' (Icc (-b) b ×ˢ tWindow ν (RingOptics.level ν x) a)
  have hh : Continuous H := by unfold H translate; fun_prop
  have he (y : Vec5) : y ∈ K ↔ |y 0| ≤ b ∧ |RingOptics.level ν y - RingOptics.level ν x| ≤ a := by
    constructor
    · rintro ⟨⟨t, z⟩, ⟨ht', hz⟩, rfl⟩
      change |translate t z 0| ≤ b ∧ |RingOptics.level ν (translate t z) - RingOptics.level ν x| ≤ a
      rw [tr_time, hz.1, zero_add, RingOptics.level_translate]
      exact ⟨abs_le.mpr ht', hz.2⟩
    · intro hy
      exact ⟨(y 0, zeroTime y), ⟨abs_le.mp hy.1, time_zero _, by rw [zero_tLevel]; exact hy.2⟩,
        undo y⟩
  have hi : K ⊆ RingOptics.domain ν := by
    intro y hy
    have habs := abs_le.mp ((he y).mp hy).2
    exact (levelDomain_iff hν (coords y)).mpr ((validLevel_iff hν).mpr
      ⟨by change 0 < RingOptics.level ν y; linarith,
       by change RingOptics.level ν y < ν⁻¹; linarith⟩)
  refine ⟨K, (isCompact_Icc.prod (compact_tWindow hν (by linarith) hau)).image hh, ?_, hi, ?_⟩
  · have hc : Continuous (fun y : Vec5 => |y 0|) := (proj5CLM 0).continuous.abs
    have hc' : Continuous (fun y => |RingOptics.level ν y - RingOptics.level ν x|) :=
      ((ToroidalSweep.level_continuous hν).sub continuous_const).abs
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hc.continuousAt (gt_mem_nhds (show |x 0| < b from
      lt_add_of_pos_right _ one_pos)), hc'.continuousAt (gt_mem_nhds
        (show |RingOptics.level ν x - RingOptics.level ν x| < a by simpa using ha))] with y h₁ h₂
    exact (he y).mpr ⟨le_of_lt h₁, le_of_lt h₂⟩
  · intro s y hy
    rw [he, d.space_time hν hν1 ht (hi hy), d.level_orbit hν hν1 (hi hy)]
    exact (he y).mp hy

theorem slice (hν : 0 < ν) (hν1 : ν < 1) (s : ℝ) :
    ContDiffOn ℝ ∞ (tAction ν V s) (RingOptics.domain ν) :=
  (d.complete hν hν1).joint.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨mem_univ s, hx⟩)

theorem diff_action (hν : 0 < ν) (hν1 : ν < 1) (s : ℝ) (hx : x ∈ RingOptics.domain ν) :
    DifferentiableAt ℝ (tAction ν V s) x :=
  (((d.slice hν hν1 s).contDiffAt ((RingOptics.domain_open ν).mem_nhds hx)).differentiableAt
    (by simp))

theorem level_action_deriv (hν : 0 < ν) (hν1 : ν < 1) (s : ℝ)
    (hx : x ∈ RingOptics.domain ν) (v : Vec5) :
    fderiv ℝ (RingOptics.level ν) (tAction ν V s x) (fderiv ℝ (tAction ν V s) x v) =
      fderiv ℝ (RingOptics.level ν) x v := by
  have he : EqOn (RingOptics.level ν ∘ tAction ν V s) (RingOptics.level ν) (RingOptics.domain ν) :=
    fun _ hy => d.level_orbit hν hν1 hy s
  have hd := (he.eventuallyEq_of_mem ((RingOptics.domain_open ν).mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (level_diff hν ((d.complete hν hν1).maps s hx)) (d.diff_action hν hν1 s hx)] at hd
  exact DFunLike.congr_fun hd v

end tField

def tPairing (ν : ℝ) (m : Sym2Field5) (x u v : Vec5) : ℝ :=
  fderiv ℝ (RingOptics.level ν) x u * fderiv ℝ (RingOptics.level ν) x v + u 0 * v 0 +
  bilinForm5 (m (tProj0 ν x)) (fderiv ℝ (tProj0 ν) x u) (fderiv ℝ (tProj0 ν) x v)

private def tBilinear (ν : ℝ) (m : Sym2Field5) (x : Vec5) : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (tPairing ν m x)
    (by intros; simp only [tPairing, map_add, PiLp.add_apply, bilinForm5_add_left]; ring)
    (by intros; simp only [tPairing, map_smul, PiLp.smul_apply, bilinForm5_smul_left, smul_eq_mul]; ring)
    (by intros; simp only [tPairing, map_add, PiLp.add_apply, bilinForm5_add_right]; ring)
    (by intros; simp only [tPairing, map_smul, PiLp.smul_apply, bilinForm5_smul_right, smul_eq_mul]; ring)

def tMetric (ν : ℝ) (m : Sym2Field5) : Sym2Field5 :=
  fun x i j => tPairing ν m x (basisVec5 i) (basisVec5 j)

theorem pair_tMetric (ν : ℝ) (m : Sym2Field5) (x u v : Vec5) :
    bilinForm5 (tMetric ν m x) u v = tPairing ν m x u v :=
  MyersPerryRigidity.Form.represent (tBilinear ν m x) u v

theorem tMetric_positive (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hx : x ∈ RingOptics.domain ν) (v : Vec5) (hv : v ≠ 0) :
    0 < bilinForm5 (tMetric ν (g ∘ coords) x) v v := by
  rw [pair_tMetric, tPairing]
  by_cases hz : fderiv ℝ (tProj0 ν) x v = 0
  · have hp : 0 < fderiv ℝ (RingOptics.level ν) x v * fderiv ℝ (RingOptics.level ν) x v + v 0 * v 0 := by
      by_cases hr : fderiv ℝ (RingOptics.level ν) x v = 0
      · have ht : v 0 ≠ 0 := fun h₀ => hv (tSplit_zero hν hν1 hx h₀ hr hz)
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr ht)
      exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
    simpa [hz, bilinForm5] using hp
  apply add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  exact h.spatial _ (h.covers _ (tProj0_horizon hν hν1 hx).ge)
    (coords (fderiv ℝ (tProj0 ν) x v)) (tProj0_time_slot hν hν1 hx v)
    (fun he => hz (coords.injective (he.trans (map_zero _).symm)))

theorem tMetric_regular (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U) :
    Patch (tMetric ν (g ∘ coords)) (RingOptics.domain ν) := by
  refine ⟨RingOptics.domain_open ν, ?_, ?_,
    fun y hy => MyersPerryRigidity.Form.nonsingular (tMetric_positive hν hν1 h hy)⟩
  · intro i j
    have hd (v : Vec5) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (tProj0 ν) y v) (RingOptics.domain ν) :=
      ((tProj0_cd hν hν1).fderiv_of_isOpen (RingOptics.domain_open ν) (by simp)).clm_apply
        contDiffOn_const
    have hr (v : Vec5) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (RingOptics.level ν) y v)
        (RingOptics.domain ν) :=
      ((RingOptics.level_cd hν).fderiv_of_isOpen (RingOptics.domain_open ν) (by simp)).clm_apply
        contDiffOn_const
    have hm (k l) := (h.toIK.smooth k l).comp (tProj0_cd hν hν1)
      (fun _ hy => h.covers _ (tProj0_horizon hν hν1 hy).ge)
    change ContDiffOn ℝ ∞ (fun y => tPairing ν (g ∘ coords) y (basisVec5 i) (basisVec5 j)) _
    exact (((hr _).mul (hr _)).add contDiffOn_const).add
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ((hm k l).mul (smoothComponent5 (hd _) k)).mul (smoothComponent5 (hd _) l))
  · intro y hy
    have hs : ((g ∘ coords) (tProj0 ν y)).IsSymm :=
      h.symmetric _ (h.covers _ (tProj0_horizon hν hν1 hy).ge)
    ext i j
    change tPairing ν (g ∘ coords) y (basisVec5 j) (basisVec5 i) =
      tPairing ν (g ∘ coords) y (basisVec5 i) (basisVec5 j)
    unfold tPairing
    rw [bilinForm5_symm hs (fderiv ℝ (tProj0 ν) y (basisVec5 j))
      (fderiv ℝ (tProj0 ν) y (basisVec5 i))]
    ring

def tTangential (ν : ℝ) (m : Sym2Field5) (Z : VecField5) : Prop :=
  ∀ x ∈ tHorizon ν, ∀ u v : Vec5,
    fderiv ℝ (RingOptics.level ν) x u = 0 → fderiv ℝ (RingOptics.level ν) x v = 0 →
    (∑ i, ∑ j, u i * v j * lieDerivMetric5 Z m x i j) = 0

theorem tField.pair (d : tField ν V) (hν : 0 < ν) (hν1 : ν < 1)
    (h : StationaryVacuum ν g U) (hk : tTangential ν (g ∘ coords) (tLift ν V))
    (s : ℝ) (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 ((g ∘ coords) (tAction ν V s x)) (fderiv ℝ (tAction ν V s) x u)
      (fderiv ℝ (tAction ν V s) x v) = bilinForm5 ((g ∘ coords) x) u v := by
  have hm := tHorizon_mem hν hν1 hx
  apply (d.complete hν hν1).isometry_pair (RingOptics.region_patch h) hm
    (fun t => RingOptics.covers hν hν1 h (d.horizon_mem hν hν1 t hx)) s u v
  exact fun t => hk _ (d.horizon_mem hν hν1 t hx) _ _
    ((d.level_action_deriv hν hν1 t hm u).trans hu)
    ((d.level_action_deriv hν hν1 t hm v).trans hv)

theorem tField.preserves (d : tField ν V) (hν : 0 < ν) (hν1 : ν < 1)
    (h : StationaryVacuum ν g U) (ht : ∀ p ∈ tHorizon ν, V p 0 = 0)
    (hk : tTangential ν (g ∘ coords) (tLift ν V)) (t : ℝ) :
    MyersPerryRigidity.Rigid.Preserves (tMetric ν (g ∘ coords)) (RingOptics.domain ν)
      (tAction ν V t) := by
  refine ⟨d.slice hν hν1 t, (d.complete hν hν1).maps t, fun y hy u v => ?_⟩
  have ha := (d.complete hν hν1).maps t hy
  have he : proj5CLM 0 ∘ tAction ν V t =ᶠ[𝓝 y] proj5CLM 0 := by
    filter_upwards [(RingOptics.domain_open ν).mem_nhds hy] with z hz
    exact d.space_time hν hν1 ht hz t
  have hr : tProj0 ν ∘ tAction ν V t =ᶠ[𝓝 y] tAction ν V t ∘ tProj0 ν := by
    filter_upwards [(RingOptics.domain_open ν).mem_nhds hy] with z hz
    exact (d.proj0_commute hν hν1 ht hz t).symm
  have he' := he.fderiv_eq (𝕜 := ℝ)
  have hr' := hr.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (proj5CLM 0).differentiableAt (d.diff_action hν hν1 t hy),
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at he'
  rw [fderiv_comp _ (tProj0_diff hν hν1 ha) (d.diff_action hν hν1 t hy),
    fderiv_comp _ (d.diff_action hν hν1 t (tHorizon_mem hν hν1 (tProj0_horizon hν hν1 hy)))
      (tProj0_diff hν hν1 hy)] at hr'
  have hd₁ (w) : fderiv ℝ (tAction ν V t) y w 0 = w 0 := DFunLike.congr_fun he' w
  have hd₂ (w) : fderiv ℝ (tProj0 ν) (tAction ν V t y) (fderiv ℝ (tAction ν V t) y w) =
      fderiv ℝ (tAction ν V t) (tProj0 ν y) (fderiv ℝ (tProj0 ν) y w) :=
    DFunLike.congr_fun hr' w
  rw [pair_tMetric, pair_tMetric, tPairing, tPairing,
    d.level_action_deriv hν hν1 t hy, d.level_action_deriv hν hν1 t hy,
    hd₁, hd₁, hd₂, hd₂, ← d.proj0_commute hν hν1 ht hy,
    d.pair hν hν1 h hk t (tProj0_horizon hν hν1 hy)
      (tProj0_tangent hν hν1 hy u) (tProj0_tangent hν hν1 hy v)]

end ToroidalCylinder

section SurfaceGravity
variable {ν : ℝ} {g : MetricField} {U : Set E} {m : Sym2Field5} {W : Set Vec5}
  {V : VecField5} {x : Vec5}

theorem smooth_tNormal (hν : 0 < ν) (h : StationaryVacuum ν g U) :
    ContDiffOn ℝ ∞ (tNormal ν (g ∘ coords)) (RingOptics.region ν U) :=
  smooth_vector (RingOptics.region_patch h) (RingOptics.region_level hν U)

theorem tNormal_stationary (hν : 0 < ν) (h : StationaryVacuum ν g U) :
    stationaryOn (tNormal ν (g ∘ coords)) (RingOptics.region ν U) := by
  intro y hy s
  ext i
  change grad (g ∘ coords) (RingOptics.level ν) (translate s y) i =
    grad (g ∘ coords) (RingOptics.level ν) y i
  simp only [grad, RingOptics.invariant_metric h hy s, RingOptics.invariant_dr hν h hy s]

theorem tNormal_action (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hx : x ∈ tHorizon ν) :
    nabla (g ∘ coords) (tNormal ν (g ∘ coords)) x (tNormal ν (g ∘ coords) x) =
      (RingOptics.speed ν (g ∘ coords) x / 2) • tNormal ν (g ∘ coords) x := by
  apply coords.injective
  refine (vector_action (RingOptics.region_patch h) (RingOptics.covers hν hν1 h hx)
    (RingOptics.region_level hν _) _).trans ?_
  change shape (g ∘ coords) (RingOptics.level ν) x *ᵥ grad (g ∘ coords) (RingOptics.level ν) x = _
  rw [shape, ← mulVec_mulVec, RingOptics.gradient_slot hν hν1 h hx, mulVec_smul, map_smul]
  rfl

theorem tNormal_pair (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (tNormal ν (g ∘ coords)) x u) v = 0 := by
  refine (hessian (RingOptics.region_patch h) (RingOptics.covers hν hν1 h hx)
    (RingOptics.region_level hν _) u v).trans ?_
  have hf := horizon_flat hν hν1 h hi
  have hh (w : Vec5) (hw : fderiv ℝ (RingOptics.level ν) x w = 0) :
      bilinForm5 (of (Hess (g ∘ coords) (RingOptics.level ν) x)) w w = 0 := by
    have hcov : ∑ i, D i (rho ν) (coords x) * coords w i = 0 := by
      have he := (evaluate (RingOptics.level ν) x w).symm.trans hw
      have hp (i : I) : pderiv5 i (RingOptics.level ν) x = D i (rho ν) (coords x) :=
        congrFun (RingOptics.cov_level ν x) i
      simp only [hp] at he
      rw [← he]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hmat : of (Hess (g ∘ coords) (RingOptics.level ν) x) =
        scalarHessian g (rho ν) (coords x) := by
      ext i j; exact hess_level_eq ν g x i j
    rw [hmat]
    exact hf (coords x) (coords w) hx hcov
  have hs := hh (u + v) (by rw [map_add, hu, hv, add_zero])
  rw [bilinForm5_add_left, bilinForm5_add_right, bilinForm5_add_right, hh u hu, hh v hv,
    bilinForm5_symm (symm_Hess (RingOptics.region_patch h) (RingOptics.covers hν hν1 h hx)
      (RingOptics.region_level hν _)) v u] at hs
  linarith only [hs]

def tLapse (ν : ℝ) (m : Sym2Field5) (y : Vec5) : ℝ := (tNormal ν m y 0)⁻¹
def tDrift (ν : ℝ) (m : Sym2Field5) (y : Vec5) : Vec5 :=
  basisVec5 0 - tLapse ν m y • tNormal ν m y

theorem tNormal_time_pos (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) :
    0 < tNormal ν (g ∘ coords) x 0 :=
  RingOptics.time_pos hi hx

theorem tLapse_pos (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) :
    0 < tLapse ν (g ∘ coords) x :=
  inv_pos.mpr (tNormal_time_pos hi hx)

theorem smooth_tLapse (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) :
    ContDiffOn ℝ ∞ (tLapse ν (g ∘ coords)) (tHorizon ν) :=
  ((smoothComponent5 (smooth_tNormal hν h) 0).mono
    (fun _ hy => RingOptics.covers hν hν1 h hy)).inv (fun _ hy => (tNormal_time_pos hi hy).ne')

theorem diff_tLapse (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) :
    DifferentiableAt ℝ (tLapse ν (g ∘ coords)) x :=
  (MyersPerryRigidity.Multiplier.diff (RingOptics.region_patch h) (RingOptics.covers hν hν1 h hx)
    (smoothComponent5 (smooth_tNormal hν h) 0)).inv (tNormal_time_pos hi hx).ne'

theorem tDrift_field (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) : tField ν (tDrift ν (g ∘ coords)) := by
  refine ⟨contDiffOn_const.sub ((smooth_tLapse hν hν1 h hi).smul
    ((smooth_tNormal hν h).mono (fun _ hy => RingOptics.covers hν hν1 h hy))),
    fun y hy s => ?_, fun y hy => ?_⟩
  · simp only [tDrift, tLapse, tNormal_stationary hν h _ (RingOptics.covers hν hν1 h hy) s]
  · have ht : fderiv ℝ (RingOptics.level ν) y (basisVec5 0) = 0 :=
      time_deriv (level_diff hν (tHorizon_mem hν hν1 hy))
        (fun t => RingOptics.level_translate ν t _)
    have hn : fderiv ℝ (RingOptics.level ν) y (tNormal ν (g ∘ coords) y) = 0 :=
      (pair_vector (RingOptics.level ν) (RingOptics.level ν) _ _).trans (RingOptics.null h hy)
    rw [tDrift, map_sub, ht, map_smul, hn, smul_zero, sub_zero]

theorem tDrift_spatial (hi : HorizonInput ν g) :
    ∀ p ∈ tHorizon ν, tDrift ν (g ∘ coords) p 0 = 0 := by
  intro p hp
  rw [tDrift, PiLp.sub_apply, PiLp.smul_apply, tLapse, smul_eq_mul,
    inv_mul_cancel₀ (tNormal_time_pos hi hp).ne']
  simp [basisVec5]

theorem tTime_killing (h : StationaryVacuum ν g U) (hx : x ∈ RingOptics.region ν U) (u v : Vec5) :
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (fun _ => basisVec5 0) x u) v +
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (fun _ => basisVec5 0) x v) u = 0 := by
  have hp := RingOptics.region_patch h
  have he (i j) : fderiv ℝ (fun y => (g ∘ coords) y i j) x (basisVec5 0) = 0 :=
    time_deriv (MyersPerryRigidity.Multiplier.diff hp hx (hp.hg i j))
      (fun t => congrFun (congrFun (RingOptics.invariant_metric h hx t) i) j)
  rw [← deformation hp hx (differentiableAt_const (basisVec5 0)),
    TruthMines.Results.MyersPerryRigidity.Flow.contract _ (differentiableAt_const _)]
  simp only [he, fderiv_const_apply, _root_.zero_apply, PiLp.zero_apply, mul_zero, zero_mul,
    add_zero, Finset.sum_const_zero]

theorem tDrift_pair (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 ((g ∘ coords) x)
      (nabla (g ∘ coords) (tLift ν (tDrift ν (g ∘ coords))) x u) v =
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (fun _ => basisVec5 0) x u) v := by
  have d := tDrift_field hν hν1 h hi
  have hg := RingOptics.covers hν hν1 h hx
  have hd := ((smooth_tNormal hν h).contDiffAt
    ((RingOptics.region_patch h).ho.mem_nhds hg)).differentiableAt (by simp)
  have ha := diff_tLapse hν hν1 h hi hx
  have ht : DifferentiableAt ℝ (fun _ : Vec5 => basisVec5 0) x := differentiableAt_const _
  have he := ((d.smooth_lift hν hν1).contDiffAt
    ((RingOptics.domain_open ν).mem_nhds (tHorizon_mem hν hν1 hx))).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (tDrift ν (g ∘ coords)) x := ht.sub (ha.smul hd)
  have hr : bilinForm5 ((g ∘ coords) x) (tNormal ν (g ∘ coords) x) v = 0 :=
    (recover (RingOptics.region_patch h) hg (RingOptics.level ν) v).trans hv
  have hb (M : Matrix I I ℝ) (p q : Vec5) :
      bilinForm5 M (p - q) v = bilinForm5 M p v - bilinForm5 M q v := by
    simp only [bilinForm5, PiLp.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [tNabla_congr _ hν hν1 hx he hs (d.agrees hν hν1) hu]
  unfold tDrift
  rw [MyersPerryRigidity.LC.sub
      (Z := fun y => tLapse ν (g ∘ coords) y • tNormal ν (g ∘ coords) y) _ ht (ha.smul hd),
    scale _ ha hd, hb, bilinForm5_add_left, bilinForm5_smul_left, bilinForm5_smul_left,
    hr, tNormal_pair hν hν1 h hi hx hu hv, mul_zero, mul_zero, add_zero, sub_zero]

theorem tDrift_isometric (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) :
    tTangential ν (g ∘ coords) (tLift ν (tDrift ν (g ∘ coords))) := by
  intro y hy u v hu hv
  have he := (((tDrift_field hν hν1 h hi).smooth_lift hν hν1).contDiffAt
    ((RingOptics.domain_open ν).mem_nhds (tHorizon_mem hν hν1 hy))).differentiableAt (by simp)
  rw [deformation (RingOptics.region_patch h) (RingOptics.covers hν hν1 h hy) he,
    tDrift_pair hν hν1 h hi hy hu hv, tDrift_pair hν hν1 h hi hy hv hu]
  exact tTime_killing h (RingOptics.covers hν hν1 h hy) u v

def tRate (ν : ℝ) (m : Sym2Field5) (x : Vec5) : ℝ :=
  -(tLapse ν m (tProj0 ν x) * (RingOptics.speed ν m (tProj0 ν x) / 2))

def tFactor (ν : ℝ) (m : Sym2Field5) : Scalar :=
  MyersPerryRigidity.Discount.inverse (tAction ν (tDrift ν m)) (tRate ν m) (tLapse ν m ∘ tProj0 ν)

def tGenerator (ν : ℝ) (m : Sym2Field5) (x : Vec5) : Vec5 :=
  tFactor ν m x • tNormal ν m x

theorem tDiscount_data (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) :
    let m := g ∘ coords
    MyersPerryRigidity.Discount.Data (RingOptics.domain ν) (tMetric ν m)
      (tLift ν (tDrift ν m)) (tAction ν (tDrift ν m)) (tRate ν m) (tLapse ν m ∘ tProj0 ν) := by
  have d := tDrift_field hν hν1 h hi
  have ha := (smooth_tLapse hν hν1 h hi).comp (tProj0_cd hν hν1) (fun _ hx => tProj0_horizon hν hν1 hx)
  have hb := (RingOptics.cd_speed hν h).comp (tProj0_cd hν hν1)
    (fun _ hx => RingOptics.covers hν hν1 h (tProj0_horizon hν hν1 hx))
  refine ⟨d.complete hν hν1, tMetric_regular hν hν1 h, fun _ hz => tMetric_positive hν hν1 h hz,
    d.preserves hν hν1 h (tDrift_spatial hi) (tDrift_isometric hν hν1 h hi),
    fun _ hy => d.invariant_compact hν hν1 (tDrift_spatial hi) hy,
    (ha.mul (hb.div_const 2)).neg, ha, fun y hy => ?_,
    fun _ hy => tLapse_pos hi (tProj0_horizon hν hν1 hy)⟩
  exact neg_lt_zero.mpr (mul_pos (tLapse_pos hi (tProj0_horizon hν hν1 hy))
    (half_pos (RingOptics.speed_pos hν h hi (tProj0_horizon hν hν1 hy))))

theorem tFactor_stationary (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hx : x ∈ RingOptics.domain ν) (t : ℝ) :
    tFactor ν (g ∘ coords) (translate t x) = tFactor ν (g ∘ coords) x :=
  (tDiscount_data hν hν1 h hi).natural (G := translate t)
    (fun _ _ => by simp only [tRate, tProj0_translate])
    (fun _ _ => by simp only [Function.comp_apply, tProj0_translate])
    (fun s _ hy => (tDrift_field hν hν1 h hi).commutes hν hν1 s t hy) hx

theorem tFactor_equation (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) :
    let m := g ∘ coords
    fderiv ℝ (tFactor ν m) x (tNormal ν m x) +
      (RingOptics.speed ν m x / 2) * tFactor ν m x = 1 := by
  have hm := tHorizon_mem hν hν1 hx
  have he := (tDiscount_data hν hν1 h hi).equation hm
  have hr : tProj0 ν x = translate (-(x 0)) x := by
    unfold tProj0 tProj1 zeroTime
    have hp : RingOptics.project ν 1 x = x := by
      simpa [show RingOptics.level ν x = 1 from hx] using RingOptics.project_identity hν hm
    rw [hp]
  have hs (t : ℝ) : RingOptics.speed ν (g ∘ coords) (translate t x) =
      RingOptics.speed ν (g ∘ coords) x := by
    have hg := RingOptics.covers hν hν1 h hx
    have hf := RingOptics.invariant_deriv hν h (RingOptics.cd_norm hν h) t
      (fun _ hy => RingOptics.invariant_norm hν h hy t) hg
    simp only [RingOptics.speed, RingOptics.rate, evaluate, RingOptics.invariant_ray hν hm t, hf]
  have ha : tLapse ν (g ∘ coords) (tProj0 ν x) = tLapse ν (g ∘ coords) x := by
    rw [hr, tLapse, tNormal_stationary hν h _ (RingOptics.covers hν hν1 h hx)]
    rfl
  have hd : DifferentiableAt ℝ (tFactor ν (g ∘ coords)) x :=
    (((tDiscount_data hν hν1 h hi).smooth.contDiffAt
      ((RingOptics.domain_open ν).mem_nhds hm)).differentiableAt (by simp))
  have ht : fderiv ℝ (tFactor ν (g ∘ coords)) x (basisVec5 0) = 0 :=
    time_deriv hd (tFactor_stationary hν hν1 h hi hm)
  let m := g ∘ coords
  change tLapse ν m (tProj0 ν x) + tRate ν m x * tFactor ν m x +
    fderiv ℝ (tFactor ν m) x (tLift ν (tDrift ν m) x) = 0 at he
  change fderiv ℝ (tFactor ν m) x (tNormal ν m x) + _ * _ = 1
  have hh : RingOptics.speed ν m (tProj0 ν x) = RingOptics.speed ν m x := by rw [hr]; exact hs _
  dsimp only [m] at he hh ⊢
  rw [tRate, ha, hh, (tDrift_field hν hν1 h hi).agrees hν hν1 hx,
    tDrift, map_sub, map_smul, smul_eq_mul, ht] at he
  apply mul_left_cancel₀ (tLapse_pos hi hx).ne'
  linarith only [he]

theorem smooth_tGenerator (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) :
    ContDiffOn ℝ ∞ (tGenerator ν (g ∘ coords)) (RingOptics.region ν U) :=
  ((tDiscount_data hν hν1 h hi).smooth.mono inter_subset_right).smul (smooth_tNormal hν h)

theorem tGenerator_stationary (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) :
    stationaryOn (tGenerator ν (g ∘ coords)) (RingOptics.region ν U) := by
  intro y hy t
  rw [tGenerator, tFactor_stationary hν hν1 h hi hy.2, tNormal_stationary hν h _ hy]
  rfl

theorem tGenerator_field (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) :
    tField ν (tGenerator ν (g ∘ coords)) := by
  refine ⟨(smooth_tGenerator hν hν1 h hi).mono (fun _ hy => RingOptics.covers hν hν1 h hy),
    fun _ hy => tGenerator_stationary hν hν1 h hi _ (RingOptics.covers hν hν1 h hy),
    fun y hy => ?_⟩
  have hn : fderiv ℝ (RingOptics.level ν) y (tNormal ν (g ∘ coords) y) = 0 :=
    (pair_vector (RingOptics.level ν) (RingOptics.level ν) _ _).trans (RingOptics.null h hy)
  rw [tGenerator, map_smul, hn, smul_zero]

theorem tFactor_pos (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) :
    0 < tFactor ν (g ∘ coords) x :=
  (tDiscount_data hν hν1 h hi).positive_inverse (tHorizon_mem hν hν1 hx)

theorem tGenerator_unit (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hx : x ∈ tHorizon ν) :
    let m := g ∘ coords
    nabla m (tGenerator ν m) x (tGenerator ν m x) = tGenerator ν m x := by
  have hd := ((smooth_tNormal hν h).contDiffAt
    ((RingOptics.region_patch h).ho.mem_nhds (RingOptics.covers hν hν1 h hx))).differentiableAt
    (by simp)
  have ha : DifferentiableAt ℝ (tFactor ν (g ∘ coords)) x :=
    (((tDiscount_data hν hν1 h hi).smooth.contDiffAt
      ((RingOptics.domain_open ν).mem_nhds (tHorizon_mem hν hν1 hx))).differentiableAt (by simp))
  dsimp only
  unfold tGenerator
  rw [map_smul, scale _ ha hd, tNormal_action hν hν1 h hx, smul_smul, ← add_smul,
    mul_comm (tFactor ν _ x), add_comm, tFactor_equation hν hν1 h hi hx, one_smul]

structure tSeed (ν : ℝ) (m : Sym2Field5) (W : Set Vec5) (V : VecField5) : Prop where
  patch : Patch m W
  contains : tHorizon ν ⊆ W
  in_domain : W ⊆ RingOptics.domain ν
  smooth : ContDiffOn ℝ ∞ V W
  stat : stationaryOn V W
  pos : ∀ x ∈ tHorizon ν, 0 < V x 0
  normal : ∀ x ∈ tHorizon ν, ∃ b : ℝ, 0 < b ∧ V x = b • tNormal ν m x
  tangent : ∀ x ∈ tHorizon ν, fderiv ℝ (RingOptics.level ν) x (V x) = 0
  gravity : ∀ x ∈ tHorizon ν, nabla m V x (V x) = V x
  geodesic : ∀ x ∈ tHorizon ν, ∀ u v,
    fderiv ℝ (RingOptics.level ν) x u = 0 → fderiv ℝ (RingOptics.level ν) x v = 0 →
    bilinForm5 (m x) (nabla m V x u) v = 0

theorem tNormalized (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) :
    tSeed ν (g ∘ coords) (RingOptics.region ν U) (tGenerator ν (g ∘ coords)) := by
  refine ⟨RingOptics.region_patch h, fun _ hy => RingOptics.covers hν hν1 h hy, inter_subset_right,
    smooth_tGenerator hν hν1 h hi, tGenerator_stationary hν hν1 h hi, ?_,
    fun _ hx => ⟨_, tFactor_pos hν hν1 h hi hx, rfl⟩,
    (tGenerator_field hν hν1 h hi).tangent, fun _ hx => tGenerator_unit hν hν1 h hi hx, ?_⟩
  · intro y hy
    rw [tGenerator, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (tFactor_pos hν hν1 h hi hy) (tNormal_time_pos hi hy)
  intro y hy u v hu hv
  have hd := ((smooth_tNormal hν h).contDiffAt
    ((RingOptics.region_patch h).ho.mem_nhds (RingOptics.covers hν hν1 h hy))).differentiableAt
    (by simp)
  have ha : DifferentiableAt ℝ (tFactor ν (g ∘ coords)) y :=
    (((tDiscount_data hν hν1 h hi).smooth.contDiffAt
      ((RingOptics.domain_open ν).mem_nhds (tHorizon_mem hν hν1 hy))).differentiableAt (by simp))
  have hr : bilinForm5 ((g ∘ coords) y) (tNormal ν (g ∘ coords) y) v = 0 :=
    (recover (RingOptics.region_patch h) (RingOptics.covers hν hν1 h hy)
      (RingOptics.level ν) v).trans hv
  unfold tGenerator
  rw [scale _ ha hd, bilinForm5_add_left, bilinForm5_smul_left, bilinForm5_smul_left, hr,
    tNormal_pair hν hν1 h hi hy hu hv, mul_zero, mul_zero, add_zero]

namespace tSeed
variable (d : tSeed ν m W V)
include d

theorem field : tField ν V :=
  ⟨d.smooth.mono d.contains, fun _ hx => d.stat _ (d.contains hx), d.tangent⟩

theorem at_face (hx : x ∈ tHorizon ν) : DifferentiableAt ℝ V x :=
  (d.smooth.contDiffAt (d.patch.ho.mem_nhds (d.contains hx))).differentiableAt (by simp)

theorem form_smooth : ContDiffOn ℝ ∞ (omega m V) (tHorizon ν) :=
  (((smoothComponent5 d.smooth 0).mono d.contains).inv (fun _ hy => (d.pos _ hy).ne')).smul
    (contDiffOn_const.clm_comp ((smooth_map d.patch d.smooth).mono d.contains))

theorem form_diff (hx : x ∈ tHorizon ν) : DifferentiableAt ℝ (omega m V) x := by
  have ha := ((smooth_map d.patch d.smooth).contDiffAt
    (d.patch.ho.mem_nhds (d.contains hx))).differentiableAt (by simp)
  have ht := MyersPerryRigidity.Multiplier.diff d.patch (d.contains hx) (smoothComponent5 d.smooth 0)
  exact (ht.inv (d.pos _ hx).ne').smul ((differentiableAt_const _).clm_comp ha)

theorem unit_form (hx : x ∈ tHorizon ν) : omega m V x (V x) = 1 := by
  rw [omega_apply, d.gravity _ hx, inv_mul_cancel₀ (d.pos _ hx).ne']

theorem tangent_iff (hx : x ∈ tHorizon ν) (u : Vec5) :
    fderiv ℝ (RingOptics.level ν) x u = 0 ↔ bilinForm5 (m x) (V x) u = 0 := by
  obtain ⟨b, hb, he⟩ := d.normal _ hx
  have h : bilinForm5 (m x) (tNormal ν m x) u = fderiv ℝ (RingOptics.level ν) x u :=
    recover d.patch (d.contains hx) (RingOptics.level ν) u
  rw [he, bilinForm5_smul_left, h, mul_eq_zero, or_iff_right hb.ne']

theorem recurrent (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    nabla m V x u = omega m V x u • V x := by
  have hdom := tHorizon_mem hν hν1 hx
  obtain ⟨b, hb, he⟩ := d.normal _ hx
  let c := bilinForm5 (m x) (nabla m V x u) (RingOptics.ray ν x)
  have hc : nabla m V x u = c • tNormal ν m x := by
    apply TruthMines.Results.MyersPerryRigidity.Surface.separate d.patch (d.contains hx)
    intro w
    have ha : fderiv ℝ (RingOptics.level ν) x
        (w - fderiv ℝ (RingOptics.level ν) x w • RingOptics.ray ν x) = 0 := by
      rw [map_sub, map_smul, RingOptics.ray_level hν hdom, smul_eq_mul, mul_one, sub_self]
    have hh := d.geodesic x hx u _ hu ha
    rw [bilinForm5_smul_left,
      show bilinForm5 (m x) (tNormal ν m x) w = fderiv ℝ (RingOptics.level ν) x w from
        recover d.patch (d.contains hx) (RingOptics.level ν) w]
    rw [show w - fderiv ℝ (RingOptics.level ν) x w • RingOptics.ray ν x =
      w + (-fderiv ℝ (RingOptics.level ν) x w) • RingOptics.ray ν x by
        rw [neg_smul, sub_eq_add_neg], bilinForm5_add_right, bilinForm5_smul_right] at hh
    unfold c
    linarith only [hh]
  have ha : nabla m V x u = (c / b) • V x := by rw [hc, he, smul_smul, div_mul_cancel₀ _ hb.ne']
  rw [omega_apply, ha, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (V x 0)⁻¹,
    mul_assoc, inv_mul_cancel₀ (d.pos _ hx).ne', mul_one]

def tRemainder (ν : ℝ) (m : Sym2Field5) (V : VecField5) (y : Vec5) : Vec5 :=
  nabla m V y (RingOptics.ray ν y) - omega m V y (RingOptics.ray ν y) • V y

theorem extension (hν : 0 < ν) (hν1 : ν < 1) (v : Vec5) :
    EqOn (fun y => nabla m V y v)
      (fun y => omega m V y v • V y +
        fderiv ℝ (RingOptics.level ν) y v • tRemainder ν m V y) (tHorizon ν) := by
  intro y hy
  have hdom := tHorizon_mem hν hν1 hy
  have ha : fderiv ℝ (RingOptics.level ν) y
      (v - fderiv ℝ (RingOptics.level ν) y v • RingOptics.ray ν y) = 0 := by
    rw [map_sub, map_smul, RingOptics.ray_level hν hdom, smul_eq_mul, mul_one, sub_self]
  have he := d.recurrent hν hν1 hy ha
  rw [map_sub, map_smul, map_sub, map_smul, sub_smul, smul_assoc, sub_eq_iff_eq_add] at he
  dsimp only
  rw [he, tRemainder, smul_sub]
  abel

theorem second (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    fderiv ℝ (nabla m V) x u v =
      omega m V x v • fderiv ℝ V x u + fderiv ℝ (omega m V) x u v • V x +
      fderiv ℝ (fderiv ℝ (RingOptics.level ν)) x u v • tRemainder ν m V x := by
  have hdom := tHorizon_mem hν hν1 hx
  have hb := ((smooth_map d.patch d.smooth).contDiffAt
    (d.patch.ho.mem_nhds (d.contains hx))).differentiableAt (by simp)
  have hn := (((RingOptics.level_cd hν).fderiv_of_isOpen (RingOptics.domain_open ν)
    (by simp : ∞ + 1 ≤ ∞)).contDiffAt
    ((RingOptics.domain_open ν).mem_nhds hdom)).differentiableAt (by simp)
  have hray : DifferentiableAt ℝ (RingOptics.ray ν) x :=
    (((RingOptics.ray_cd hν).contDiffAt ((RingOptics.domain_open ν).mem_nhds hdom)).differentiableAt
      (by simp))
  have ho := d.form_diff hx
  have hd := d.at_face hx
  have hw : DifferentiableAt ℝ (tRemainder ν m V) x :=
    (hb.clm_apply hray).sub ((ho.clm_apply hray).smul hd)
  have hc := differentiableAt_const (𝕜 := ℝ) (x := x) v
  have h₁ : DifferentiableAt ℝ (fun y => omega m V y v • V y) x := (ho.clm_apply hc).smul hd
  have h₂ : DifferentiableAt ℝ
      (fun y => fderiv ℝ (RingOptics.level ν) y v • tRemainder ν m V y) x :=
    (hn.clm_apply hc).smul hw
  rw [← fixed_deriv hb, congr_tTangent hν hν1 hx (hb.clm_apply hc) (h₁.fun_add h₂)
    (d.extension hν hν1 v) hu]
  rw [fderiv_fun_add h₁ h₂, fderiv_fun_smul (ho.clm_apply hc) hd,
    fderiv_fun_smul (hn.clm_apply hc) hw]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, hv,
    fixed_deriv ho, fixed_deriv hn, zero_smul, zero_add]

theorem curvature_restriction (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    curvatureMap m V x u v = curl (omega m V) x u v • V x := by
  have hdom := tHorizon_mem hν hν1 hx
  have hs := ((RingOptics.level_cd hν).contDiffAt
    ((RingOptics.domain_open ν).mem_nhds hdom)).isSymmSndFDerivAt (by simp) u v
  have he (w : Vec5) (hw : fderiv ℝ (RingOptics.level ν) x w = 0) :
      fderiv ℝ V x w = omega m V x w • V x - MyersPerryRigidity.Rigid.connection m x w (V x) :=
    eq_sub_of_add_eq ((MyersPerryRigidity.LC.value m V x w).symm.trans (d.recurrent hν hν1 hx hw))
  change curvature m V x u v = _
  rw [curvature, d.second hν hν1 hx hu hv, d.second hν hν1 hx hv hu, hs, he u hu, he v hv,
    d.recurrent hν hν1 hx hu, d.recurrent hν hν1 hx hv, map_smul, map_smul, curl,
    sub_smul, smul_sub, smul_sub, smul_comm (omega m V x v) (omega m V x u)]
  abel

theorem curl_zero (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν)
    (hr : ∀ i j, ricci5 m x i j = 0) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    curl (omega m V) x (V x) u = 0 := by
  have hdom := tHorizon_mem hν hν1 hx
  let a : Vec5 →ₗ[ℝ] ℝ :=
    ((fderiv ℝ (omega m V) x).flip u - fderiv ℝ (omega m V) x u).toLinearMap
  have ha (w : Vec5) : a w = curl (omega m V) x w u := rfl
  have he' (w : Vec5) (hw : fderiv ℝ (RingOptics.level ν) x w = 0) :
      ((curvatureMap m V x).flip u) w = a w • V x := by
    rw [LinearMap.flip_apply, ha]
    exact d.curvature_restriction hν hν1 hx hw hu
  have hf := (d.tangent_iff hx _).mpr
    (perpendicular d.patch (d.contains hx) d.smooth (RingOptics.ray ν x) u)
  have he := trace_restriction ((curvatureMap m V x).flip u) a (fderiv ℝ (RingOptics.level ν) x)
    (RingOptics.ray ν x) (V x) (RingOptics.ray_level hν hdom) (d.tangent x hx) hf he'
  simp only [LinearMap.flip_apply, ha, trace_zero d.patch (d.contains hx) d.smooth hr] at he
  exact he.symm

theorem invariant (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν)
    (hr : ∀ i j, ricci5 m x i j = 0) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    fderiv ℝ (omega m V) x (V x) u + omega m V x (fderiv ℝ V x u) = 0 := by
  have he := congr_tTangent hν hν1 hx ((d.form_diff hx).clm_apply (d.at_face hx))
    (differentiableAt_const (1 : ℝ)) (fun _ hy => d.unit_form hy) hu
  rw [apply_deriv (d.form_diff hx) (d.at_face hx), fderiv_const_apply, _root_.zero_apply] at he
  have ha := d.curl_zero hν hν1 hx hr hu
  unfold curl at ha
  linarith only [he, ha]

theorem dual_pair (hx : x ∈ tHorizon ν) (u : Vec5) :
    bilinForm5 (m x) (dual m V x) u = omega m V x u := by
  rw [bilinForm5_symm (d.patch.hs _ (d.contains hx))]
  change MyersPerryRigidity.form (m x) (coords u) (coords (dual m V x)) = _
  rw [TruthMines.Results.MyersPerryRigidity.Ref.form_dot]
  rw [dual, ContinuousLinearEquiv.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (d.patch.hd _ (d.contains hx))), one_mulVec]
  conv_rhs => rw [vec5_eq_sum_proj_basis u]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  rfl

theorem null_slot (hx : x ∈ tHorizon ν) (u : Vec5)
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    bilinForm5 (m x) (transverse m V x) u = omega m V x u := by
  rw [transverse, bilinForm5_add_left, bilinForm5_smul_left, d.dual_pair hx,
    (d.tangent_iff hx u).mp hu, mul_zero, add_zero]

theorem cross_pair (hx : x ∈ tHorizon ν) :
    bilinForm5 (m x) (V x) (transverse m V x) = 1 := by
  rw [bilinForm5_symm (d.patch.hs _ (d.contains hx)), d.null_slot hx _ (d.tangent _ hx),
    d.unit_form hx]

theorem outward (hx : x ∈ tHorizon ν) :
    0 < fderiv ℝ (RingOptics.level ν) x (transverse m V x) := by
  have he := d.cross_pair hx
  obtain ⟨b, hb, hv⟩ := d.normal _ hx
  rw [hv, bilinForm5_smul_left,
    show bilinForm5 (m x) (tNormal ν m x) _ =
      fderiv ℝ (RingOptics.level ν) x (transverse m V x) from
      recover d.patch (d.contains hx) (RingOptics.level ν) _] at he
  exact pos_of_mul_pos_right (zero_lt_one.trans_eq he.symm) hb.le

theorem transverse_null (hx : x ∈ tHorizon ν) :
    quadForm5 (m x) (transverse m V x) = 0 := by
  have he := d.cross_pair hx
  rw [quadForm5, transverse, bilinForm5_add_left, bilinForm5_smul_left, ← transverse, he, mul_one]
  rw [transverse, bilinForm5_add_right, bilinForm5_smul_right, d.dual_pair hx (V x), d.unit_form hx]
  ring

theorem invariant_form (ht : TimeInvariant W m) : TimeInvariant W (omega m V) := by
  intro y hy s
  have he : (fun z => V (z + s • basisVec5 0)) =ᶠ[𝓝 y] V := by
    filter_upwards [d.patch.ho.mem_nhds hy] with z hz
    exact d.stat z hz s
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  have hc : MyersPerryRigidity.Rigid.connection m (translate s y) =
      MyersPerryRigidity.Rigid.connection m y := by
    simp only [MyersPerryRigidity.Rigid.connection, ht.gamma d.patch.ho _ hy s]
  change fderiv ℝ V (translate s y) = _ at hd
  simp only [omega, nabla, d.stat _ hy s, hd, hc]

theorem transverse_stationary (ht : TimeInvariant W m) :
    stationaryOn (transverse m V) (tHorizon ν) := by
  intro y hy s
  have hm := d.contains hy
  simp only [transverse, dual, d.invariant_form ht _ hm s, d.stat _ hm s, ht _ hm s]

theorem dual_smooth : ContDiffOn ℝ ∞ (dual m V) (tHorizon ν) := by
  refine coords.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  change ContDiffOn ℝ ∞ (fun y => ∑ j, (m y)⁻¹ i j * omega m V y (basisVec5 j)) (tHorizon ν)
  exact ContDiffOn.sum fun j _ => ((Coordinate.smooth_inv d.patch.hg d.patch.hd i j).mono
    d.contains).mul (d.form_smooth.clm_apply contDiffOn_const)

theorem transverse_smooth : ContDiffOn ℝ ∞ (transverse m V) (tHorizon ν) := by
  have h (i) := smoothComponent5 d.dual_smooth i
  have hq : ContDiffOn ℝ ∞ (fun y => bilinForm5 (m y) (dual m V y) (dual m V y)) (tHorizon ν) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((d.patch.hg i j).mono d.contains).mul (h i)).mul (h j)
  exact d.dual_smooth.add ((hq.div_const 2).neg.smul (d.smooth.mono d.contains))

end tSeed
end SurfaceGravity

end TruthMines.Results.BlackRingRigidity.RingHorizonSurface

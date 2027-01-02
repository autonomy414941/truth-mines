/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingHorizonSurface
public import TruthMines.Results.BlackRingRigidity.RingGaugeContinuation
public import TruthMines.Results.MyersPerryRigidity.NormalReduction
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostFlatQuotients5
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed transverse geodesic collar, infinite-order horizon deformation jets,
and degenerate horizon Carleman propagation around `{RingOptics.level ν = 1}`. -/

@[expose] public noncomputable section
open Set Matrix Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity
  (coords translate stationaryOn TimeInvariant StationaryKilling along)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov symm_Hess)
open TruthMines.Results.MyersPerryRigidity.Radial
  (zeroTime zero_tr time_zero undo tr_time tr_add)
open TruthMines.Results.MyersPerryRigidity.Congruence
  (force spray invariant_spray inverse_of_regular)
open TruthMines.Results.MyersPerryRigidity.LC
  (nabla regular smooth_vector hessian metric_deriv smooth_inner zero_left zero_right
   torsion deriv_switch zero_rate bracket smooth_bracket commute_bracket
   lie lie_formula lie_metric lie_apply at_left at_right entry sub_left sub_right self)
open TruthMines.Results.MyersPerryRigidity.Surface
  (omega omega_apply transverse separate trace_restriction)
open TruthMines.Results.MyersPerryRigidity.Palatini
  (Smooth2 test rest middle lead smooth_test smooth_rest smooth_middle smooth_lead
   test_eq vacuum top_pair tr smooth_tr Kills motion motion_pair mixed mixed_pair
   slot contract changeConn contracted lie_drift expansion corner
   raised raise_pair raisedDiv ric symbol div_symbol trace_slot)

namespace TruthMines.Results.BlackRingRigidity.RingHorizonCollar
open RingModel RingComparison Toroidal RingRegularShell RingHorizonSurface

private theorem one_lt_inv {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) : 1 < ν⁻¹ :=
  (one_lt_inv₀ hν).mpr hν1

section SignedStructures
variable {ν : ℝ} {g : MetricField} {U : Set E} {m : Sym2Field5} {V Z L : VecField5}

/-- Signed product coordinates around `{RingOptics.level ν = 1}`. -/
structure tSignedTube (ν : ℝ) where
  width : ℝ
  pos : 0 < width
  region : Set Vec5
  open_region : IsOpen region
  chart : ℝ × Vec5 → Vec5
  inverse : Vec5 → ℝ × Vec5
  smooth_chart : ContDiffOn ℝ ∞ chart (Ioo (-width) width ×ˢ tHorizon ν)
  smooth_inverse : ContDiffOn ℝ ∞ inverse region
  coordinates : MapsTo chart (Ioo (-width) width ×ˢ tHorizon ν) region
  inverse_mem : MapsTo inverse region (Ioo (-width) width ×ˢ tHorizon ν)
  left : LeftInvOn inverse chart (Ioo (-width) width ×ˢ tHorizon ν)
  right : RightInvOn inverse chart region
  zero : ∀ p ∈ tHorizon ν, chart (0, p) = p
  exterior : ∀ s ∈ Ioo (-width) width, ∀ p ∈ tHorizon ν,
    1 < RingOptics.level ν (chart (s, p)) ↔ 0 < s
  time_chart : ∀ t, ∀ s ∈ Ioo (-width) width, ∀ p ∈ tHorizon ν,
    translate t (chart (s, p)) = chart (s, translate t p)

/-- Smooth normalized product action on the signed toroidal tube. -/
structure tNormalFlow (ν : ℝ) (m : Sym2Field5) (V : VecField5) extends tSignedTube ν where
  N : VecField5
  smooth_N : ContDiffOn ℝ ∞ N (tHorizon ν)
  initial : ∀ p ∈ tHorizon ν, HasDerivAt (fun s => chart (s, p)) (N p) 0
  null : ∀ p ∈ tHorizon ν, quadForm5 (m p) (N p) = 0
  pairing : ∀ p ∈ tHorizon ν, bilinForm5 (m p) (V p) (N p) = 1
  time_pos : ∀ p ∈ tHorizon ν, 0 < V p 0
  tangent : ∀ p ∈ tHorizon ν, fderiv ℝ (RingOptics.level ν) p (V p) = 0
  normal : ∀ p ∈ tHorizon ν, ∀ u,
    fderiv ℝ (RingOptics.level ν) p u = 0 → bilinForm5 (m p) (V p) u = 0
  flow : ℝ → Vec5 → Vec5
  smooth_flow : ContDiffOn ℝ ∞ (fun y : ℝ × Vec5 => flow y.1 y.2) (univ ×ˢ region)
  flow_zero : ∀ x ∈ region, flow 0 x = x
  flow_add : ∀ t u, ∀ x ∈ region, flow (t + u) x = flow t (flow u x)
  generates : ∀ x ∈ region, ∀ t, HasDerivAt (fun u => flow u x) (V (flow t x)) t
  commutes : ∀ t u, ∀ x ∈ region, flow t (translate u x) = translate u (flow t x)
  preserves_horizon : ∀ t, MapsTo (flow t) (tHorizon ν) (tHorizon ν)
  product : ∀ t, ∀ s ∈ Ioo (-width) width, ∀ p ∈ tHorizon ν,
    flow t (chart (s, p)) = chart (s, flow t p)

/-- Restricted toroidal horizon tube whose exterior half `1 ≤ level ν` is isometric. -/
structure tHorizonTube (ν : ℝ) (m : Sym2Field5) (V : VecField5) (δ : ℝ)
    extends tNormalFlow ν m V where
  inside : region ⊆ ToroidalSweep.band ν (1 - δ) (1 + δ)
  covers : ∃ ε : ℝ, 0 < ε ∧ ToroidalSweep.band ν (1 - ε) (1 + ε) ⊆ region
  isometry : ∀ t, ∀ x ∈ region, 1 ≤ RingOptics.level ν x → ∀ u v,
    bilinForm5 (m (flow t x)) (fderiv ℝ (flow t) x u) (fderiv ℝ (flow t) x v) =
      bilinForm5 (m x) u v

namespace tSignedTube
variable (T : tSignedTube ν) {x v : Vec5} {a : ℝ}

def param (x : Vec5) : ℝ := (T.inverse x).1
def foot (x : Vec5) : Vec5 := (T.inverse x).2

theorem param_smooth : ContDiffOn ℝ ∞ T.param T.region := T.smooth_inverse.fst
theorem foot_smooth : ContDiffOn ℝ ∞ T.foot T.region := T.smooth_inverse.snd

theorem valid (hx : x ∈ T.region) : T.param x ∈ Ioo (-T.width) T.width :=
  (T.inverse_mem hx).1

theorem base (hx : x ∈ T.region) : T.foot x ∈ tHorizon ν :=
  (T.inverse_mem hx).2

theorem recover_point (hx : x ∈ T.region) : T.chart (T.param x, T.foot x) = x :=
  T.right hx

theorem contains : tHorizon ν ⊆ T.region := by
  intro p hp
  rw [← T.zero p hp]
  exact T.coordinates ⟨⟨neg_lt_zero.mpr T.pos, T.pos⟩, hp⟩

theorem read {s : ℝ} {y : Vec5} (hs : s ∈ Ioo (-T.width) T.width) (hy : y ∈ tHorizon ν) :
    T.param (T.chart (s, y)) = s :=
  congrArg Prod.fst (T.left (show (s, y) ∈ Ioo (-T.width) T.width ×ˢ tHorizon ν from ⟨hs, hy⟩))

theorem param_zero (hx : x ∈ tHorizon ν) : T.param x = 0 := by
  simpa only [T.zero _ hx] using T.read ⟨neg_lt_zero.mpr T.pos, T.pos⟩ hx

theorem face (hx : x ∈ T.region) : T.param x = 0 ↔ RingOptics.level ν x = 1 := by
  refine ⟨fun h => ?_, fun h => T.param_zero h⟩
  have he := T.recover_point hx
  rw [h, T.zero _ (T.base hx)] at he
  exact (congrArg (RingOptics.level ν) he.symm).trans (T.base hx)

theorem side (hx : x ∈ T.region) : 1 < RingOptics.level ν x ↔ 0 < T.param x := by
  simpa only [T.recover_point hx] using T.exterior _ (T.valid hx) _ (T.base hx)

theorem time (hx : x ∈ T.region) (t : ℝ) :
    translate t x = T.chart (T.param x, translate t (T.foot x)) := by
  have he := T.time_chart t _ (T.valid hx) _ (T.base hx)
  rwa [T.recover_point hx] at he

theorem stable (t : ℝ) : MapsTo (translate t) T.region T.region := by
  intro y hy
  rw [T.time hy t]
  exact T.coordinates ⟨T.valid hy, translate_tHorizon t (T.base hy)⟩

def part (a : ℝ) : Set Vec5 := {y | y ∈ T.region ∧ |T.param y| < a}

theorem open_part (a : ℝ) : IsOpen (T.part a) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have hn := T.open_region.mem_nhds hy.1
  exact inter_mem hn (((T.param_smooth.continuousOn.continuousAt hn).abs).eventually
    (gt_mem_nhds hy.2))

theorem time_param (hx : x ∈ T.region) (t : ℝ) :
    T.param (translate t x) = T.param x := by
  rw [T.time hx t, T.read (T.valid hx) (translate_tHorizon t (T.base hx))]

theorem time_foot (hx : x ∈ T.region) (t : ℝ) :
    T.foot (translate t x) = translate t (T.foot x) := by
  rw [T.time hx t]
  exact congrArg Prod.snd (T.left (show (T.param x, translate t (T.foot x)) ∈
    Ioo (-T.width) T.width ×ˢ tHorizon ν from ⟨T.valid hx, translate_tHorizon _ (T.base hx)⟩))

theorem diff_param (hx : x ∈ T.region) : DifferentiableAt ℝ T.param x :=
  (T.param_smooth.contDiffAt (T.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem diff_foot (hx : x ∈ T.region) : DifferentiableAt ℝ T.foot x :=
  (T.foot_smooth.contDiffAt (T.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem foot_tangent (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ T.region) (v : Vec5) :
    fderiv ℝ (RingOptics.level ν) (T.foot x) (fderiv ℝ T.foot x v) = 0 := by
  have hr := level_diff hν (tHorizon_mem hν hν1 (T.base hx))
  have he : RingOptics.level ν ∘ T.foot =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.base hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hr (T.diff_foot hx)] at hd
  simp only [fderiv_fun_const] at hd
  exact DFunLike.congr_fun hd v

theorem separated (hx : x ∈ T.region) (hs : fderiv ℝ T.param x v = 0)
    (hp : fderiv ℝ T.foot x v = 0) : v = 0 := by
  have hi := ((T.diff_param hx).hasFDerivAt).prodMk (T.diff_foot hx).hasFDerivAt
  have hc := (T.smooth_chart.differentiableOn (by simp) _ (T.inverse_mem hx)).hasFDerivWithinAt
  have hd := hc.comp_hasFDerivAt x hi (by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.inverse_mem hy)
  have he : T.chart ∘ (fun y => (T.param y, T.foot y)) =ᶠ[𝓝 x] id := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.recover_point hy
  have he' := hd.fderiv.symm.trans (he.fderiv_eq.trans fderiv_id)
  have hh := DFunLike.congr_fun he' v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hs, hp,
    show ((0 : ℝ), (0 : Vec5)) = 0 from rfl, map_zero, ContinuousLinearMap.id_apply] at hh
  exact hh.symm

theorem sub_interval (ha : a ≤ T.width) : Ioo (-a) a ⊆ Ioo (-T.width) T.width :=
  Ioo_subset_Ioo (neg_le_neg ha) ha

def cut (hp : 0 < a) (ha : a ≤ T.width) : tSignedTube ν where
  width := a
  pos := hp
  region := T.part a
  open_region := T.open_part a
  chart := T.chart
  inverse := T.inverse
  smooth_chart := T.smooth_chart.mono (fun _ hx => ⟨T.sub_interval ha hx.1, hx.2⟩)
  smooth_inverse := T.smooth_inverse.mono (fun _ hx => hx.1)
  coordinates := by
    rintro ⟨s, p⟩ ⟨hs, hy⟩
    have hs' := T.sub_interval ha hs
    exact ⟨T.coordinates ⟨hs', hy⟩, by rw [T.read hs' hy]; exact abs_lt.mpr hs⟩
  inverse_mem := fun y hy => ⟨abs_lt.mp hy.2, T.base hy.1⟩
  left := fun _ hx => T.left ⟨T.sub_interval ha hx.1, hx.2⟩
  right := fun _ hx => T.right hx.1
  zero := T.zero
  exterior := fun s hs => T.exterior s (T.sub_interval ha hs)
  time_chart := fun t s hs => T.time_chart t s (T.sub_interval ha hs)

theorem covers_part (hν : 0 < ν) (hν1 : ν < 1) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ T.part a := by
  have hi : tLevel ν 1 ⊆ T.part a := by
    intro y hy
    exact ⟨T.contains hy.2, by rw [T.param_zero hy.2, abs_zero]; exact ha⟩
  obtain ⟨δ, hδ, _, h⟩ := tThicken hν zero_lt_one (one_lt_inv hν hν1) (T.open_part a) hi
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let z := translate (-(y 0)) y
  have ht : z 0 = 0 := by simp [z, translate, basisVec5]
  have hz : z ∈ T.part a := h z ht (by
    rw [RingOptics.level_translate]
    exact abs_le.mpr (by
      change -(δ) ≤ ToroidalSweep.level ν y - 1 ∧ ToroidalSweep.level ν y - 1 ≤ δ
      constructor <;> linarith [hy.1, hy.2]))
  have he : translate (y 0) z = y := by simp [z, translate, add_assoc]
  rw [← he]
  exact ⟨T.stable _ hz.1, by rw [T.time_param hz.1]; exact hz.2⟩

theorem compact_part (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ K : Set Vec5, IsCompact K ∧ K.Nonempty ∧ K ⊆ T.region ∧
      ∃ t : ℝ, 0 < t ∧ ∀ y ∈ T.part t, y 0 = 0 → y ∈ K := by
  let b := T.width / 2
  have hb : 0 < b := half_pos T.pos
  have hw : b < T.width := half_lt_self T.pos
  let S := Icc (-b) b ×ˢ tLevel ν 1
  have hk : IsCompact S := isCompact_Icc.prod (compact_tLevel hν zero_lt_one (one_lt_inv hν hν1))
  have hn : S.Nonempty :=
    (show (Icc (-b) b).Nonempty from ⟨0, neg_nonpos.mpr hb.le, hb.le⟩).prod
      (nonempty_tLevel hν zero_lt_one (one_lt_inv hν hν1))
  have hi : S ⊆ Ioo (-T.width) T.width ×ˢ tHorizon ν :=
    fun _ hx => ⟨⟨(neg_lt_neg hw).trans_le hx.1.1, hx.1.2.trans_lt hw⟩, hx.2.2⟩
  let P := fun y : Vec5 => translate (-(y 0)) y
  have hc : Continuous P := by unfold P translate; fun_prop
  refine ⟨(P ∘ T.chart) '' S, hk.image_of_continuousOn
    (hc.comp_continuousOn (T.smooth_chart.continuousOn.mono hi)), hn.image _, ?_, b, hb, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact T.stable _ (T.coordinates (hi hy))
  · intro y hy ht
    let p := T.foot y
    let t := -(p 0)
    have hp : p ∈ tHorizon ν := T.base hy.1
    refine ⟨(T.param y, translate t p),
      ⟨Ioo_subset_Icc_self (abs_lt.mp hy.2), ?_, translate_tHorizon _ hp⟩, ?_⟩
    · simp [t, translate, basisVec5]
    · change P (T.chart (T.param y, translate t (T.foot y))) = y
      rw [← T.time hy.1]
      simp [P, translate, basisVec5, ht, add_assoc]

theorem inside_band (hν : 0 < ν) (hν1 : ν < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T.width ∧ T.part a ⊆ ToroidalSweep.band ν (1 - δ) (1 + δ) := by
  let B := ToroidalSweep.band ν (1 - δ) (1 + δ)
  obtain ⟨W, ho, he⟩ :=
    continuousOn_iff'.mp T.smooth_chart.continuousOn B (ToroidalSweep.band_open hν _ _)
  have hW : ({0} : Set ℝ) ×ˢ tLevel ν 1 ⊆ W := by
    rintro ⟨_, p⟩ ⟨(rfl : _ = (0 : ℝ)), hp⟩
    have hy : p ∈ tHorizon ν := hp.2
    have hb : T.chart (0, p) ∈ B := by
      rw [T.zero p hy]
      have h1 : ToroidalSweep.level ν p = 1 := hp.2
      exact ⟨(sub_lt_self _ hδ).trans_eq h1.symm, h1.trans_lt (lt_add_of_pos_right _ hδ)⟩
    exact (he ▸ (show (0, p) ∈ T.chart ⁻¹' B ∩ (Ioo (-T.width) T.width ×ˢ tHorizon ν) from
      ⟨hb, ⟨neg_lt_zero.mpr T.pos, T.pos⟩, hy⟩) :
      (0, p) ∈ W ∩ (Ioo (-T.width) T.width ×ˢ tHorizon ν)).1
  obtain ⟨J, V₀, hJ, _, hj, hv, hsub⟩ := generalized_tube_lemma isCompact_singleton
    (compact_tLevel hν zero_lt_one (one_lt_inv hν hν1)) ho hW
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hj (mem_singleton 0)))
  refine ⟨min a T.width, lt_min ha T.pos, min_le_right _ _, fun y hy => ?_⟩
  let t := -(T.foot y 0)
  let z := translate t (T.foot y)
  have hz : z ∈ tHorizon ν := translate_tHorizon t (T.base hy.1)
  have hz' : z ∈ tLevel ν 1 := ⟨by simp [z, t, translate, basisVec5], hz⟩
  have hs : T.param y ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hy.2.trans_le (min_le_left _ _))
  have hh : (T.param y, z) ∈ W ∩ (Ioo (-T.width) T.width ×ˢ tHorizon ν) :=
    ⟨hsub ⟨hs, hv hz'⟩, T.valid hy.1, hz⟩
  rw [← he] at hh
  have hb : T.chart (T.param y, z) ∈ B := hh.1
  rw [show T.chart (T.param y, z) = translate t y from (T.time hy.1 t).symm] at hb
  simpa only [B, ToroidalSweep.band, mem_ofPred_eq, ToroidalSweep.level_translate] using hb

def travels (L : VecField5) : Prop :=
  ∀ p ∈ tHorizon ν, ∀ s ∈ Ioo (-T.width) T.width,
    HasDerivAt (fun s => T.chart (s, p)) (L (T.chart (s, p))) s

theorem unit_speed (hL : T.travels L) (hx : x ∈ T.region) :
    along L T.param x = 1 := by
  have hd := hL _ (T.base hx) _ (T.valid hx)
  have hm := T.coordinates (show (T.param x, T.foot x) ∈ Ioo (-T.width) T.width ×ˢ tHorizon ν from
    ⟨T.valid hx, T.base hx⟩)
  have hp := (T.param_smooth.contDiffAt (T.open_region.mem_nhds hm)).differentiableAt (by simp)
  have he := hp.hasFDerivAt.comp_hasDerivAt (T.param x) hd
  have hv : T.param ∘ (fun s => T.chart (s, T.foot x)) =ᶠ[𝓝 (T.param x)] id := by
    filter_upwards [isOpen_Ioo.mem_nhds (T.valid hx)] with s hs
    exact T.read hs (T.base hx)
  have he' := (he.congr_of_eventuallyEq hv.symm).unique (hasDerivAt_id _)
  rw [T.recover_point hx, evaluate] at he'
  exact he'

end tSignedTube

namespace tNormalFlow
variable (T : tNormalFlow ν m Z) {x : Vec5} {a : ℝ}

def cut (hp : 0 < a) (ha : a ≤ T.width) : tNormalFlow ν m Z where
  totSignedTube := T.totSignedTube.cut hp ha
  N := T.N
  smooth_N := T.smooth_N
  initial := T.initial
  null := T.null
  pairing := T.pairing
  time_pos := T.time_pos
  tangent := T.tangent
  normal := T.normal
  flow := T.flow
  smooth_flow := T.smooth_flow.mono (fun _ hx => ⟨hx.1, hx.2.1⟩)
  flow_zero := fun _ hx => T.flow_zero _ hx.1
  flow_add := fun s t _ hx => T.flow_add s t _ hx.1
  generates := fun _ hx => T.generates _ hx.1
  commutes := fun t u _ hx => T.commutes t u _ hx.1
  preserves_horizon := T.preserves_horizon
  product := fun t s hs => T.product t s (T.sub_interval ha hs)

theorem stays (t : ℝ) : MapsTo (T.flow t) T.region T.region := by
  intro y hy
  rw [← T.recover_point hy, T.product t _ (T.valid hy) _ (T.base hy)]
  exact T.coordinates ⟨T.valid hy, T.preserves_horizon t (T.base hy)⟩

theorem param_flow (t : ℝ) (hx : x ∈ T.region) :
    T.param (T.flow t x) = T.param x := by
  have he := T.product t _ (T.valid hx) _ (T.base hx)
  rw [T.recover_point hx] at he
  rw [he, T.read (T.valid hx) (T.preserves_horizon t (T.base hx))]

theorem flow_foot (t : ℝ) (hx : x ∈ T.region) :
    T.foot (T.flow t x) = T.flow t (T.foot x) := by
  have he := T.product t _ (T.valid hx) _ (T.base hx)
  rw [T.recover_point hx] at he
  rw [he]
  exact congrArg Prod.snd (T.left (show (T.param x, T.flow t (T.foot x)) ∈
    Ioo (-T.width) T.width ×ˢ tHorizon ν from ⟨T.valid hx, T.preserves_horizon t (T.base hx)⟩))

theorem nonnegative (t : ℝ) (hx : x ∈ T.region) (hr : 1 ≤ RingOptics.level ν x) :
    1 ≤ RingOptics.level ν (T.flow t x) := by
  rcases hr.eq_or_lt with h | h
  · exact (show RingOptics.level ν (T.flow t x) = 1 from T.preserves_horizon t h.symm).ge
  · refine ((T.side (T.stays t hx)).mpr ?_).le
    rw [T.param_flow t hx]
    exact (T.side hx).mp h

end tNormalFlow

namespace tHorizonTube
variable {δ : ℝ} (D : tHorizonTube ν m V δ)

theorem contains : tHorizon ν ⊆ D.region := D.totSignedTube.contains

theorem preserves_exterior (t : ℝ) :
    MapsTo (D.flow t) (D.region ∩ {x | 1 < RingOptics.level ν x})
      (D.region ∩ {x | 1 < RingOptics.level ν x}) := by
  rintro x ⟨hx, hr⟩
  have h := D.inverse_mem hx
  have he : D.chart ((D.inverse x).1, (D.inverse x).2) = x := D.right hx
  rw [← he, D.product t _ h.1 _ h.2]
  have hp := D.preserves_horizon t h.2
  exact ⟨D.coordinates ⟨h.1, hp⟩, (D.exterior _ h.1 _ hp).mpr
    ((D.exterior _ h.1 _ h.2).mp (he.symm ▸ (show 1 < RingOptics.level ν x from hr)))⟩

theorem normal_flow (t : ℝ) {p : Vec5} (hp : p ∈ tHorizon ν) :
    fderiv ℝ (D.flow t) p (D.N p) = D.N (D.flow t p) := by
  have hf : ContDiffOn ℝ ∞ (D.flow t) D.region :=
    D.smooth_flow.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨mem_univ t, hx⟩)
  have hdf := ((hf.contDiffAt (D.open_region.mem_nhds (D.contains hp))).differentiableAt
    (by simp)).hasFDerivAt
  have he := D.initial p hp
  have hdf' : HasFDerivAt (D.flow t) (fderiv ℝ (D.flow t) p) (D.chart (0, p)) := by
    rw [D.zero p hp]; exact hdf
  have hd := hdf'.comp_hasDerivAt (0 : ℝ) he
  refine (hd.congr_of_eventuallyEq ?_).unique (D.initial _ (D.preserves_horizon t hp))
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr D.pos) D.pos] with s hs
  exact (D.product t s hs p hp).symm

theorem normal_time (t : ℝ) {p : Vec5} (hp : p ∈ tHorizon ν) :
    D.N (translate t p) = D.N p := by
  have hd := (D.initial p hp).add_const (t • basisVec5 0)
  refine (D.initial _ (translate_tHorizon t hp)).unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr D.pos) D.pos] with s hs
  exact (D.time_chart t s hs p hp).symm

def sectionForm (x u v : Vec5) : ℝ :=
  bilinForm5 (m x) u v + bilinForm5 (m x) u (D.N x) * bilinForm5 (m x) v (D.N x)

theorem flow_sectionForm (t : ℝ) {p : Vec5} (hp : p ∈ tHorizon ν) (u v : Vec5) :
    D.sectionForm (D.flow t p) (fderiv ℝ (D.flow t) p u) (fderiv ℝ (D.flow t) p v) =
      D.sectionForm p u v := by
  have h := D.isometry t p (D.contains hp) (le_of_eq (show RingOptics.level ν p = 1 from hp).symm)
  unfold sectionForm
  rw [← D.normal_flow t hp, h, h, h]

theorem time_sectionForm {B : tHorizonTube ν (g ∘ coords) V δ}
    (hg : StationaryVacuum ν g U) (t : ℝ) {p : Vec5} (hp : p ∈ tHorizon ν) (u v : Vec5) :
    B.sectionForm (translate t p) u v = B.sectionForm p u v := by
  unfold sectionForm
  simp only [Function.comp_apply, B.normal_time t hp, RingOptics.coords_translate,
    hg.stationary t (coords p)
      (hg.covers _ (le_of_eq (show rho ν (coords p) = 1 from hp).symm))]

theorem positive_sectionForm {B : tHorizonTube ν (g ∘ coords) V δ}
    (hg : StationaryVacuum ν g U) {p : Vec5} (hp : p ∈ tHorizon ν)
    (v : Vec5) (hv : fderiv ℝ (RingOptics.level ν) p v = 0) (hne : v ≠ 0) :
    0 < B.sectionForm p v v := by
  let M := g (coords p)
  have hmem := hg.covers (coords p) (le_of_eq (show rho ν (coords p) = 1 from hp).symm)
  have hsym : M.IsSymm := hg.symmetric _ hmem
  let a := v 0 / V p 0
  let u := v + (-a) • V p
  have hu : u 0 = 0 := by
    simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_mul, a,
      div_mul_cancel₀ _ (B.time_pos p hp).ne', add_neg_cancel]
  have hn : bilinForm5 M (V p) v = 0 := B.normal p hp v hv
  have hnn : bilinForm5 M (V p) (V p) = 0 := B.normal p hp _ (B.tangent p hp)
  have he : bilinForm5 M u u = bilinForm5 M v v := by
    unfold u
    rw [bilinForm5_add_left, bilinForm5_smul_left, bilinForm5_symm hsym v,
      bilinForm5_add_left, bilinForm5_smul_left, hn,
      bilinForm5_symm hsym (V p), bilinForm5_add_left, bilinForm5_smul_left,
      bilinForm5_symm hsym v (V p), hn, hnn]
    ring
  change 0 < bilinForm5 M v v + bilinForm5 M v (B.N p) * bilinForm5 M v (B.N p)
  rw [← he]
  by_cases hz : u = 0
  · have ha : a ≠ 0 := fun hh => hne (by simpa [u, hh] using hz)
    have hrep : v = a • V p := by
      apply sub_eq_zero.mp
      simpa [u, neg_smul, sub_eq_add_neg] using hz
    have hpair : bilinForm5 M (V p) (B.N p) = 1 := B.pairing p hp
    rw [hz, hrep, bilinForm5_smul_left, hpair, mul_one]
    simpa [bilinForm5] using mul_self_pos.mpr ha
  · have hpos : 0 < bilinForm5 M u u :=
      hg.spatial _ hmem (coords u) hu
        (fun hh => hz (coords.injective (hh.trans (map_zero coords).symm)))
    exact add_pos_of_pos_of_nonneg hpos (mul_self_nonneg _)

end tHorizonTube
end SignedStructures

section TransverseGeodesics
variable {ν : ℝ} {g : MetricField} {U : Set E} {m : Sym2Field5} {N F : VecField5}
  {b : ℝ} {x : Vec5}

structure tInverse (ν : ℝ) (F : VecField5) (b : ℝ) where
  width : ℝ
  pos : 0 < width
  small : width ≤ b
  domain : Set Vec5
  inverse : VecField5
  isOpen : IsOpen domain
  smooth : ContDiffOn ℝ ∞ inverse domain
  inside : MapsTo F (tZone ν 1 width) domain
  left : LeftInvOn inverse F (tZone ν 1 width)
  right : RightInvOn inverse F domain

theorem tInverse_exists (hν : 0 < ν) (hν1 : ν < 1) (hb : 0 < b)
    (hs : ContDiffOn ℝ ∞ F (tZone ν 1 b)) (he : EqOn F id (tHorizon ν))
    (ht : ∀ y ∈ tZone ν 1 b, ∀ t, F (translate t y) = translate t (F y))
    (hd : ∀ y ∈ tHorizon ν, (fderiv ℝ F y).IsInvertible) :
    Nonempty (tInverse ν F b) := by
  have hcenter : tLevel ν 1 ⊆ tZone ν 1 b := fun _ hx => center_tZone hb hx.2
  obtain ⟨V₀, H, ho, hv, hi, hl, ho', hs'⟩ := inverse_of_regular
    (compact_tLevel hν zero_lt_one (one_lt_inv hν hν1)) hcenter (open_tZone hν _ _) hs
    (fun _ hx => he hx.2) (fun _ hx => hd _ hx.2)
  let G := fun y : Vec5 => translate (y 0) (H (zeroTime y))
  let W := zeroTime ⁻¹' (F '' V₀)
  have hr : RightInvOn G F W := by
    intro y hy
    obtain ⟨z, hz, he'⟩ := (show zeroTime y ∈ F '' V₀ from hy)
    rw [show G y = translate (y 0) (H (zeroTime y)) from rfl, ← he', hl hz, ht _ (hi hz),
      he', undo]
  have hc : ContDiffOn ℝ ∞ G W :=
    (hs'.comp MyersPerryRigidity.Radial.smooth_zero.contDiffOn (fun _ hy => hy)).add
      (((proj5CLM 0).contDiff.contDiffOn).smul contDiffOn_const)
  let J := fun y : Vec5 => translate (-(F y 0)) y
  have hj : ContinuousOn J (tZone ν 1 b) :=
    continuousOn_id.add ((((proj5CLM 0).continuous.comp_continuousOn hs.continuousOn).neg).smul
      continuousOn_const)
  have hk : tLevel ν 1 ⊆ tZone ν 1 b ∩ J ⁻¹' V₀ := by
    intro y hy
    refine ⟨hcenter hy, ?_⟩
    change translate (-(F y 0)) y ∈ V₀
    simpa [he hy.2, hy.1, translate] using hv hy
  have hi' (t : ℝ) : MapsTo (translate t) (tZone ν 1 b ∩ J ⁻¹' V₀) (tZone ν 1 b ∩ J ⁻¹' V₀) := by
    intro y hy
    refine ⟨ToroidalSweep.band_translate hy.1 t, ?_⟩
    change translate (-(F (translate t y) 0)) (translate t y) ∈ V₀
    rw [ht y hy.1, tr_time, tr_add, neg_add, add_assoc, neg_add_cancel, add_zero]
    exact hy.2
  obtain ⟨a, ha, _, hh⟩ := tExpand hν zero_lt_one (one_lt_inv hν hν1)
    (hj.isOpen_inter_preimage (open_tZone hν _ _) ho) hk hi'
  have hm (y : Vec5) (hy : y ∈ tZone ν 1 (min a b)) : J y ∈ V₀ :=
    (hh (sub_tZone (min_le_left _ _) hy)).2
  have hf (y : Vec5) (hy : y ∈ tZone ν 1 (min a b)) : F (J y) = zeroTime (F y) :=
    ht y (sub_tZone (min_le_right _ _) hy) _
  refine ⟨⟨min a b, lt_min ha hb, min_le_right _ _, W, G,
    ho'.preimage MyersPerryRigidity.Radial.smooth_zero.continuous, hc,
    fun y hy => ⟨J y, hm y hy, hf y hy⟩, ?_, hr⟩⟩
  intro y hy
  change translate (F y 0) (H (zeroTime (F y))) = y
  rw [← hf _ hy, hl (hm y hy)]
  unfold J
  rw [tr_add, add_neg_cancel]
  simp [translate]

structure tSpray (ν : ℝ) (m : Sym2Field5) (U : Set E) (N : VecField5) where
  width : ℝ
  pos : 0 < width
  path : ℝ × Vec5 → Vec5 × Vec5
  smooth : ContDiffOn ℝ ∞ path (Ioo (-width) width ×ˢ RingOptics.domain ν)
  initial : ∀ x ∈ RingOptics.domain ν, path (0, x) = (tProj1 ν x, N (tProj1 ν x))
  base : ∀ x ∈ RingOptics.domain ν, ∀ s, path (s, x) = path (s, tProj1 ν x)
  time : ∀ x ∈ RingOptics.domain ν, ∀ s t, path (s, translate t x) =
    MyersPerryRigidity.Flow.shiftPhase t (path (s, x))
  ode : ∀ x ∈ RingOptics.domain ν, ∀ s ∈ Ioo (-width) width,
    HasDerivAt (fun t => path (t, x)) (spray m (path (s, x))) s ∧
      (path (s, x)).1 ∈ RingOptics.region ν U

theorem exists_tSpray (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hn : ContDiffOn ℝ ∞ N (tHorizon ν)) (ht : stationaryOn N (tHorizon ν)) :
    Nonempty (tSpray ν (g ∘ coords) U N) := by
  let J := fun y : Vec5 => (y, N y)
  have hj : ContDiffOn ℝ ∞ J (tHorizon ν) := contDiffOn_id.prodMk hn
  have hi : tLevel ν 1 ⊆ tHorizon ν := fun _ hx => hx.2
  have hk := (compact_tLevel hν zero_lt_one (one_lt_inv hν hν1)).image_of_continuousOn
    (hj.continuousOn.mono hi)
  have hu : J '' tLevel ν 1 ⊆ RingOptics.region ν U ×ˢ (univ : Set Vec5) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨RingOptics.covers hν hν1 h hy.2, mem_univ _⟩
  have hti : TimeInvariant (RingOptics.region ν U) (g ∘ coords) :=
    h.timeInvariant inter_subset_left
  have hS := invariant_spray (RingOptics.region_patch h) hti (RingOptics.translate_mem hν h)
  obtain ⟨a, W, ha, _, hw, ⟨D⟩⟩ := hS.near hk hu
  have hm : MapsTo (J ∘ tProj1 ν) (RingOptics.domain ν)
      (MyersPerryRigidity.Flow.resetPhase ⁻¹' W) := by
    intro y hy
    have hs := tProj1_mem hν hν1 hy
    have he : MyersPerryRigidity.Flow.resetPhase (J (tProj1 ν y)) = J (zeroTime (tProj1 ν y)) := by
      simp only [MyersPerryRigidity.Flow.resetPhase, J, zeroTime, ht _ hs]
    rw [mem_preimage, Function.comp_apply, he]
    exact hw (mem_image_of_mem J (show zeroTime (tProj1 ν y) ∈ tLevel ν 1 from
      ⟨time_zero _, (zero_tLevel ν _).trans hs⟩))
  have hp1_cd := project_cdOn hν (valid_one hν hν1)
  refine ⟨⟨a, ha, fun z => D.flow z.1 (J (tProj1 ν z.2)), ?_,
    fun _ hx => D.initial _ (hm hx), ?_, ?_,
    fun _ hx s hs => ⟨(D.ode _ (hm hx) s hs).1, (D.ode _ (hm hx) s hs).2.1⟩⟩⟩
  · exact D.smooth.comp (contDiffOn_fst.prodMk ((hj.comp hp1_cd
      (fun _ hx => tProj1_mem hν hν1 hx)).comp contDiffOn_snd (fun _ hz => hz.2)))
      (fun _ hz => ⟨hz.1, hm hz.2⟩)
  · intro y hy s
    have hp1 : tProj1 ν (tProj1 ν y) = tProj1 ν y := by
      have hz := tProj1_mem hν hν1 hy
      have hp := RingOptics.project_identity hν (tHorizon_mem hν hν1 hz)
      rw [show RingOptics.level ν (tProj1 ν y) = 1 from hz] at hp
      exact hp
    simp only [hp1]
  · intro y hy s t
    have htr : tProj1 ν (translate t y) = translate t (tProj1 ν y) := project_translate ν 1 t y
    have he : J (tProj1 ν (translate t y)) =
        MyersPerryRigidity.Flow.shiftPhase t (J (tProj1 ν y)) := by
      simp only [J, htr, ht _ (tProj1_mem hν hν1 hy), MyersPerryRigidity.Flow.shiftPhase]
    simp only [he, D.equivariant]

namespace tSpray
variable (P : tSpray ν m U N) {a s : ℝ}

def chart (z : ℝ × Vec5) : Vec5 := (P.path z).1
def velocity (z : ℝ × Vec5) : Vec5 := (P.path z).2

theorem center_time : (0 : ℝ) ∈ Ioo (-P.width) P.width := ⟨neg_lt_zero.mpr P.pos, P.pos⟩

theorem fixed (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) : P.chart (0, x) = x := by
  have hdom := tHorizon_mem hν hν1 hx
  rw [chart, P.initial _ hdom]
  simpa [tProj1, show RingOptics.level ν x = 1 from hx] using RingOptics.project_identity hν hdom

theorem start_velocity (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    P.velocity (0, x) = N x := by
  have hdom := tHorizon_mem hν hν1 hx
  rw [velocity, P.initial _ hdom]
  have hp1 : tProj1 ν x = x := by
    simpa [tProj1, show RingOptics.level ν x = 1 from hx] using RingOptics.project_identity hν hdom
  rw [hp1]

theorem travel (hs : s ∈ Ioo (-P.width) P.width) (hx : x ∈ RingOptics.domain ν) :
    HasDerivAt (fun t => P.chart (t, x)) (P.velocity (s, x)) s :=
  (ContinuousLinearMap.fst ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ (P.ode x hx s hs).1

theorem acceleration (hs : s ∈ Ioo (-P.width) P.width) (hx : x ∈ RingOptics.domain ν) :
    HasDerivAt (fun t => P.velocity (t, x)) (force m (P.chart (s, x)) (P.velocity (s, x))) s :=
  (ContinuousLinearMap.snd ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ (P.ode x hx s hs).1

def position (x : Vec5) : Vec5 := P.chart (RingOptics.level ν x - 1, x)
def span (ν : ℝ) : ℝ := min P.width (min (1 / 2) ((ν⁻¹ - 1) / 2))

theorem span_pos (hν : 0 < ν) (hν1 : ν < 1) : 0 < P.span ν := by
  have hinv : 1 < ν⁻¹ := one_lt_inv₀ hν |>.mpr hν1
  exact lt_min P.pos (lt_min (by norm_num) (by linarith))

theorem span_le : P.span ν ≤ P.width := min_le_left _ _

theorem span_lower : 0 < 1 - P.span ν := by
  have : P.span ν ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  linarith

theorem span_upper (hν : 0 < ν) (hν1 : ν < 1) : 1 + P.span ν < ν⁻¹ := by
  have hinv : 1 < ν⁻¹ := one_lt_inv₀ hν |>.mpr hν1
  have : P.span ν ≤ (ν⁻¹ - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  linarith

theorem zone_in_domain (hν : 0 < ν) (hν1 : ν < 1) {y : Vec5}
    (hy : y ∈ tZone ν 1 (P.span ν)) : y ∈ RingOptics.domain ν :=
  tZone_domain hν P.span_lower (P.span_upper hν hν1) hy

theorem regular_position (hν : 0 < ν) (hν1 : ν < 1) :
    ContDiffOn ℝ ∞ P.position (tZone ν 1 (P.span ν)) := by
  have hdom : tZone ν 1 (P.span ν) ⊆ RingOptics.domain ν := fun _ hy => P.zone_in_domain hν hν1 hy
  exact (P.smooth.fst.comp
    ((((RingOptics.level_cd hν).mono hdom).sub contDiffOn_const).prodMk contDiffOn_id)
    (fun _ hy => ⟨Ioo_subset_Ioo (neg_le_neg P.span_le) P.span_le
      (abs_lt.mp (mem_tZone.mp hy)), hdom hy⟩))

theorem fixed_position (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    P.position x = x := by
  rw [position, show RingOptics.level ν x = 1 from hx, sub_self, P.fixed hν hν1 hx]

theorem position_time (hx : x ∈ RingOptics.domain ν) (t : ℝ) :
    P.position (translate t x) = translate t (P.position x) := by
  simp only [position, chart, RingOptics.level_translate, P.time _ hx,
    MyersPerryRigidity.Flow.shiftPhase]

theorem differential (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) (u : Vec5) :
    fderiv ℝ P.position x u =
      fderiv ℝ (RingOptics.level ν) x u • N x + fderiv ℝ (tProj1 ν) x u := by
  have hm := tHorizon_mem hν hν1 hx
  let D := fderiv ℝ P.chart (0, x)
  have hd : HasFDerivAt P.chart D (0, x) :=
    ((P.smooth.fst.contDiffAt ((isOpen_Ioo.prod (RingOptics.domain_open ν)).mem_nhds
      (show (0, x) ∈ Ioo (-P.width) P.width ×ˢ RingOptics.domain ν from
        ⟨P.center_time, hm⟩))).differentiableAt (by simp)).hasFDerivAt
  have htime : D (1, 0) = N x := by
    have h : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ x)
    have hc := hd.comp_hasDerivAt (0 : ℝ) h
    exact (hc.unique (P.travel P.center_time hm)).trans (P.start_velocity hν hν1 hx)
  have hspace : D (0, u) = fderiv ℝ (tProj1 ν) x u := by
    have h₁ := hd.comp x ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
    have he : P.chart ∘ (fun z => ((0 : ℝ), z)) =ᶠ[𝓝 x] tProj1 ν := by
      filter_upwards [(RingOptics.domain_open ν).mem_nhds hm] with y hy
      simp only [Function.comp_apply, chart, P.initial _ hy]
    have hp1_diff : DifferentiableAt ℝ (tProj1 ν) x :=
      ((RingOptics.project_cd hν (valid_one hν hν1) hm).differentiableAt (by simp))
    exact DFunLike.congr_fun ((h₁.congr_of_eventuallyEq he.symm).unique hp1_diff.hasFDerivAt) u
  have hf : HasFDerivAt P.chart D (RingOptics.level ν x - 1, x) := by
    rw [show RingOptics.level ν x = 1 from hx, sub_self]; exact hd
  have hc := hf.comp (f := fun y => (RingOptics.level ν y - 1, y)) x
    (((level_diff hν hm).hasFDerivAt.sub_const 1).prodMk (hasFDerivAt_id x))
  let t := fderiv ℝ (RingOptics.level ν) x u
  have h : fderiv ℝ P.position x u = D (t, u) := DFunLike.congr_fun hc.fderiv u
  rw [h, show (t, u) = t • ((1, 0) : ℝ × Vec5) + (0, u) by simp,
    map_add, map_smul, htime, hspace]

theorem invertible (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν)
    (hn : 0 < fderiv ℝ (RingOptics.level ν) x (N x)) :
    (fderiv ℝ P.position x).IsInvertible := by
  have hm := tHorizon_mem hν hν1 hx
  let L := fderiv ℝ P.position x
  have hj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    change fderiv ℝ P.position x u = 0 at hu
    rw [P.differential hν hν1 hx] at hu
    have hp1 : tProj1 ν x = x := by
      simpa [tProj1, show RingOptics.level ν x = 1 from hx] using RingOptics.project_identity hν hm
    have hp1_diff : DifferentiableAt ℝ (tProj1 ν) x :=
      ((RingOptics.project_cd hν (valid_one hν hν1) hm).differentiableAt (by simp))
    have htan : fderiv ℝ (RingOptics.level ν) x (fderiv ℝ (tProj1 ν) x u) = 0 := by
      have hl_diff : HasFDerivAt (RingOptics.level ν) (fderiv ℝ (RingOptics.level ν) x)
          (tProj1 ν x) := by rw [hp1]; exact (level_diff hν hm).hasFDerivAt
      have he : RingOptics.level ν ∘ tProj1 ν =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [(RingOptics.domain_open ν).mem_nhds hm] with y hy
        exact tProj1_mem hν hν1 hy
      exact DFunLike.congr_fun
        ((hl_diff.comp x hp1_diff.hasFDerivAt).unique
          ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq he)) u
    have he := congrArg (fderiv ℝ (RingOptics.level ν) x) hu
    rw [map_add, map_smul, htan, add_zero, map_zero, smul_eq_mul] at he
    have ht0 : fderiv ℝ (RingOptics.level ν) x u = 0 := (mul_eq_zero.mp he).resolve_right hn.ne'
    rw [ht0, zero_smul, zero_add] at hu
    have hpu := RingOptics.project_tangent hν hm ht0
    rw [show RingOptics.level ν x = 1 from hx] at hpu
    exact hpu.symm.trans hu
  have bij : Function.Bijective L.toLinearMap :=
    ⟨hj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv, rfl⟩

def levelSpeed (z : ℝ × Vec5) : ℝ :=
  fderiv ℝ (RingOptics.level ν) (P.chart z) (P.velocity z)

theorem level_rate (hν : 0 < ν) (hs : s ∈ Ioo (-P.width) P.width)
    (hx : x ∈ RingOptics.domain ν) :
    HasDerivAt (fun t => RingOptics.level ν (P.chart (t, x))) (P.levelSpeed (s, x)) s := by
  have hdom : P.chart (s, x) ∈ RingOptics.domain ν := (P.ode x hx s hs).2.2
  exact (level_diff hν hdom).hasFDerivAt.comp_hasDerivAt s (P.travel hs hx)

theorem regular_speed (hν : 0 < ν) :
    ContDiffOn ℝ ∞ P.levelSpeed (Ioo (-P.width) P.width ×ˢ RingOptics.domain ν) :=
  (((RingOptics.level_cd hν).fderiv_of_isOpen (m := ∞) (RingOptics.domain_open ν)
    (by simp)).comp P.smooth.fst
    (fun _ hz => (P.ode _ hz.2 _ hz.1).2.2)).clm_apply P.smooth.snd

theorem tSide (hν : 0 < ν) (hν1 : ν < 1)
    (hn : ∀ p ∈ tHorizon ν, 0 < fderiv ℝ (RingOptics.level ν) p (N p)) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ tHorizon ν, ∀ s ∈ Ioo (-a) a,
      1 < RingOptics.level ν (P.chart (s, p)) ↔ 0 < s := by
  have ho := (P.regular_speed hν).continuousOn.isOpen_inter_preimage
    (isOpen_Ioo.prod (RingOptics.domain_open ν)) (isOpen_Ioi (a := (0 : ℝ)))
  have hk : ({0} : Set ℝ) ×ˢ tLevel ν 1 ⊆
      (Ioo (-P.width) P.width ×ˢ RingOptics.domain ν) ∩ (P.levelSpeed ⁻¹' Ioi 0) := by
    rintro ⟨_, p⟩ ⟨(rfl : _ = (0 : ℝ)), hp⟩
    refine ⟨⟨P.center_time, tHorizon_mem hν hν1 hp.2⟩, ?_⟩
    change 0 < P.levelSpeed (0, p)
    rw [levelSpeed, P.fixed hν hν1 hp.2, P.start_velocity hν hν1 hp.2]
    exact hn _ hp.2
  obtain ⟨J, V₀, hJ, _, hj, hv, hsub⟩ := generalized_tube_lemma isCompact_singleton
    (compact_tLevel hν zero_lt_one (one_lt_inv hν hν1)) ho hk
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hj (mem_singleton 0)))
  refine ⟨a, ha, fun p hp s hs => ?_⟩
  let y := zeroTime p
  have hy : y ∈ tLevel ν 1 := ⟨time_zero _, (zero_tLevel ν _).trans hp⟩
  let f := fun t => RingOptics.level ν (P.chart (t, y))
  have hd (t) (ht : t ∈ Ioo (-a) a) : HasDerivAt f (P.levelSpeed (t, y)) t ∧
      0 < P.levelSpeed (t, y) := by
    have h : t ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr ht)
    have h₁ := hsub (show (t, y) ∈ J ×ˢ V₀ from ⟨h, hv hy⟩)
    exact ⟨P.level_rate hν h₁.1.1 h₁.1.2, h₁.2⟩
  have hm : StrictMonoOn f (Ioo (-a) a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).1.deriv]
    exact (hd t (interior_subset ht)).2
  have he : f 0 = 1 := by unfold f; rw [P.fixed hν hν1 hy.2]; exact hy.2
  have he' : f s = RingOptics.level ν (P.chart (s, p)) := by
    simp only [f, y, zeroTime, chart, P.time _ (tHorizon_mem hν hν1 hp),
      MyersPerryRigidity.Flow.shiftPhase, RingOptics.level_translate]
  rw [← he', ← he]
  exact hm.lt_iff_lt ⟨neg_lt_zero.mpr ha, ha⟩ hs

def tLine (ν : ℝ) (x : Vec5) (s : ℝ) : Vec5 := RingOptics.project ν (1 + s) x

theorem labels (hν : 0 < ν) (hν1 : ν < 1) (ha : a ≤ P.span ν)
    (hx : x ∈ tHorizon ν) (hs : s ∈ Ioo (-a) a) :
    tLine ν x s ∈ tZone ν 1 a ∧ RingOptics.level ν (tLine ν x s) - 1 = s ∧
    tProj1 ν (tLine ν x s) = x ∧ P.position (tLine ν x s) = P.chart (s, x) := by
  have hp := tHorizon_mem hν hν1 hx
  have h1s : validLevel ν (1 + s) := by
    apply (validLevel_iff hν).mpr
    have hl := P.span_lower
    have hu := P.span_upper hν hν1
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have he : RingOptics.level ν (tLine ν x s) - 1 = s := by
    rw [tLine, RingOptics.project_level hν h1s hp]; ring
  have ht : tProj1 ν (tLine ν x s) = x := by
    unfold tProj1 tLine RingOptics.project
    rw [coords.apply_symm_apply,
      bandTransport_compose hν h1s _ ((levelDomain_iff hν _).mp hp)]
    have hid := RingOptics.project_identity hν hp
    rw [show RingOptics.level ν x = 1 from hx] at hid
    exact hid
  have hl : tLine ν x s ∈ tZone ν 1 a :=
    mem_tZone.mpr (by rw [he]; exact abs_lt.mpr hs)
  refine ⟨hl, he, ht, ?_⟩
  rw [position, he, chart, P.base _ (P.zone_in_domain hν hν1 (sub_tZone ha hl)), ht]
  rfl

theorem coordinates (hν : 0 < ν) (hν1 : ν < 1)
    (hn : ∀ p ∈ tHorizon ν, 0 < fderiv ℝ (RingOptics.level ν) p (N p)) :
    ∃ T : tSignedTube ν, T.chart = P.chart ∧ T.width ≤ P.width := by
  obtain ⟨I⟩ := tInverse_exists hν hν1 (P.span_pos hν hν1) (P.regular_position hν hν1)
    (fun _ hy => P.fixed_position hν hν1 hy)
    (fun _ hy => P.position_time (P.zone_in_domain hν hν1 hy))
    (fun _ hy => P.invertible hν hν1 hy (hn _ hy))
  obtain ⟨b, hb, hside⟩ := P.tSide hν hν1 hn
  let a := min I.width b
  have ha : 0 < a := lt_min I.pos hb
  have hai : a ≤ I.width := min_le_left _ _
  have hasp := hai.trans I.small
  have hw := hasp.trans P.span_le
  let W := I.domain ∩ I.inverse ⁻¹' tZone ν 1 a
  let J := fun y => (RingOptics.level ν (I.inverse y) - 1, tProj1 ν (I.inverse y))
  have ho : IsOpen W := I.smooth.continuousOn.isOpen_inter_preimage I.isOpen (open_tZone hν _ _)
  have hi : MapsTo I.inverse W (RingOptics.domain ν) :=
    fun _ hy => P.zone_in_domain hν hν1 (sub_tZone hasp hy.2)
  have hs : MapsTo P.chart (Ioo (-a) a ×ˢ tHorizon ν) W := by
    rintro ⟨s, p⟩ ⟨hs', hp⟩
    obtain ⟨hl, _, _, he⟩ := P.labels hν hν1 hasp hp hs'
    have hI := sub_tZone hai hl
    rw [← he]
    exact ⟨I.inside hI, show I.inverse (P.position (tLine ν p s)) ∈ tZone ν 1 a by
      rw [I.left hI]; exact hl⟩
  have hi' : ContDiffOn ℝ ∞ I.inverse W := I.smooth.mono inter_subset_left
  refine ⟨⟨a, ha, W, ho, P.chart, J, P.smooth.fst.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hw)
    hw) (fun _ hy => tHorizon_mem hν hν1 hy)), ?_, hs, ?_, ?_, ?_,
    fun _ hp => P.fixed hν hν1 hp, ?_, ?_⟩, rfl, hw⟩
  · exact (((RingOptics.level_cd hν).comp hi' hi).sub contDiffOn_const).prodMk
      ((project_cdOn hν (valid_one hν hν1)).comp hi' hi)
  · intro y hy
    exact ⟨abs_lt.mp (mem_tZone.mp hy.2), tProj1_mem hν hν1 (hi hy)⟩
  · rintro ⟨s, p⟩ ⟨h₁, h₂⟩
    obtain ⟨hl, hr, ht, he⟩ := P.labels hν hν1 hasp h₂ h₁
    simp only [J, ← he, I.left (sub_tZone hai hl), hr, ht]
  · intro y hy
    change P.chart (RingOptics.level ν (I.inverse y) - 1, tProj1 ν (I.inverse y)) = y
    rw [chart, ← P.base _ (hi hy)]
    exact I.right hy.1
  · exact fun s hs' p hp => hside p hp s (Ioo_subset_Ioo (neg_le_neg
      (min_le_right _ _)) (min_le_right _ _) hs')
  · intro t s _ p hp
    simp only [chart, P.time p (tHorizon_mem hν hν1 hp), MyersPerryRigidity.Flow.shiftPhase]

end tSpray

structure tAffine (ν : ℝ) (m : Sym2Field5) (U : Set E) (N : VecField5)
    extends tSignedTube ν where
  L : VecField5
  full : ContDiffOn ℝ ∞ chart (Ioo (-width) width ×ˢ RingOptics.domain ν)
  inside : region ⊆ RingOptics.region ν U
  smooth : ContDiffOn ℝ ∞ L region
  stationary : stationaryOn L region
  initial : EqOn L N (tHorizon ν)
  travels : totSignedTube.travels L
  geodesic : ∀ x ∈ region, covDerivVec5 m L L x = 0

theorem tSpray.affine (P : tSpray ν m U N) (hν : 0 < ν) (hν1 : ν < 1)
    (hn : ∀ p ∈ tHorizon ν, 0 < fderiv ℝ (RingOptics.level ν) p (N p)) :
    Nonempty (tAffine ν m U N) := by
  obtain ⟨T, hT, hw⟩ := P.coordinates hν hν1 hn
  let L := P.velocity ∘ T.inverse
  have hi : Ioo (-T.width) T.width ⊆ Ioo (-P.width) P.width :=
    Ioo_subset_Ioo (neg_le_neg hw) hw
  have hs : ContDiffOn ℝ ∞ L T.region := P.smooth.snd.comp T.smooth_inverse
    (fun _ hy => ⟨hi (T.valid hy), tHorizon_mem hν hν1 (T.base hy)⟩)
  have he {s : ℝ} {p : Vec5} (ht : s ∈ Ioo (-T.width) T.width) (hp : p ∈ tHorizon ν) :
      L (T.chart (s, p)) = P.velocity (s, p) := congrArg P.velocity (T.left ⟨ht, hp⟩)
  have hL : T.travels L := by
    intro y hy s ht
    rw [he ht hy, hT]
    exact P.travel (hi ht) (tHorizon_mem hν hν1 hy)
  have h₀ : (0 : ℝ) ∈ Ioo (-T.width) T.width := ⟨neg_lt_zero.mpr T.pos, T.pos⟩
  refine ⟨⟨T, L, ?_, ?_, hs, ?_, ?_, hL, ?_⟩⟩
  · rw [hT]; exact P.smooth.fst.mono (prod_mono hi Subset.rfl)
  · intro y hy
    have h := (P.ode _ (tHorizon_mem hν hν1 (T.base hy)) _ (hi (T.valid hy))).2
    change P.chart (T.param y, T.foot y) ∈ RingOptics.region ν U at h
    rwa [← hT, T.recover_point hy] at h
  · intro y hy t
    have hh := he (T.valid hy) (T.base hy)
    rw [T.recover_point hy] at hh
    rw [T.time hy, he (T.valid hy) (translate_tHorizon _ (T.base hy)), hh, tSpray.velocity,
      P.time _ (tHorizon_mem hν hν1 (T.base hy))]
    rfl
  · intro y hy
    have hh := he h₀ hy
    rw [T.zero _ hy, P.start_velocity hν hν1 hy] at hh
    exact hh
  · intro y hy
    have hd := (hs.contDiffAt (T.open_region.mem_nhds hy)).differentiableAt (by simp)
    apply MyersPerryRigidity.Congruence.Launch.zero_acceleration hd
    have hh := hL _ (T.base hy) _ (T.valid hy)
    have hf : DifferentiableAt ℝ L (T.chart (T.param y, T.foot y)) := by rwa [T.recover_point hy]
    have hc := hf.hasFDerivAt.comp_hasDerivAt (T.param y) hh
    have ha := P.acceleration (hi (T.valid hy)) (tHorizon_mem hν hν1 (T.base hy))
    have he' : L ∘ (fun s => T.chart (s, T.foot y)) =ᶠ[𝓝 (T.param y)]
        fun s => P.velocity (s, T.foot y) := by
      filter_upwards [isOpen_Ioo.mem_nhds (T.valid hy)] with s ht
      exact he ht (T.base hy)
    have hg := hc.unique (ha.congr_of_eventuallyEq he')
    rw [← hT, ← he (T.valid hy) (T.base hy), T.recover_point hy] at hg
    exact hg

end TransverseGeodesics

section HorizonJets
variable {ν : ℝ} {g : MetricField} {U : Set E} {m H : Sym2Field5} {N V Z X Y : VecField5}
  {x : Vec5}

namespace tAffine
variable (T : tAffine ν m U N)

def action (V : VecField5) (t : ℝ) (x : Vec5) : Vec5 :=
  T.chart (T.param x, tAction ν V t (T.foot x))

def extend (V : VecField5) (x : Vec5) : Vec5 :=
  fderiv ℝ T.chart (T.inverse x) (0, V (T.foot x))

theorem in_domain : T.region ⊆ RingOptics.domain ν := T.inside.trans inter_subset_right

theorem chart_deriv (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ T.region) :
    DifferentiableAt ℝ T.chart (T.inverse x) :=
  (T.full.contDiffAt ((isOpen_Ioo.prod (RingOptics.domain_open ν)).mem_nhds (show T.inverse x ∈
    Ioo (-T.width) T.width ×ˢ RingOptics.domain ν from
      ⟨T.valid hx, tHorizon_mem hν hν1 (T.base hx)⟩))).differentiableAt (by simp)

theorem extend_smooth (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) :
    ContDiffOn ℝ ∞ (T.extend V) T.region := by
  have hs := (T.full.fderiv_of_isOpen (m := ∞) (isOpen_Ioo.prod (RingOptics.domain_open ν))
    (by simp)).comp T.smooth_inverse
      (fun _ hy => ⟨T.valid hy, tHorizon_mem hν hν1 (T.base hy)⟩)
  exact hs.clm_apply (contDiffOn_const.prodMk (d.smooth.comp T.foot_smooth (fun _ hy => T.base hy)))

theorem acts (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) (t : ℝ) :
    MapsTo (T.action V t) T.region T.region :=
  fun _ hy => T.coordinates ⟨T.valid hy, d.horizon_mem hν hν1 t (T.base hy)⟩

theorem read_action (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) (t : ℝ) (hx : x ∈ T.region) :
    T.inverse (T.action V t x) = (T.param x, tAction ν V t (T.foot x)) :=
  T.left ⟨T.valid hx, d.horizon_mem hν hν1 t (T.base hx)⟩

theorem start (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) (hx : x ∈ T.region) :
    T.action V 0 x = x := by
  rw [action, (d.complete hν hν1).initial _ (tHorizon_mem hν hν1 (T.base hx)), T.recover_point hx]

theorem solves (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) :
    MyersPerryRigidity.Flow.Solves (T.extend V) T.region (T.action V) := by
  refine ⟨T.open_region, T.extend_smooth hν hν1 d, T.acts hν hν1 d,
    fun _ hy => T.start hν hν1 d hy, ?_⟩
  intro y hy t
  have hh := d.horizon_mem hν hν1 t (T.base hy)
  have hd := T.chart_deriv hν hν1 (T.acts hν hν1 d t hy)
  rw [T.read_action hν hν1 d t hy] at hd
  have ht := (hasDerivAt_const t (T.param y)).prodMk
    ((d.complete hν hν1).ode _ (tHorizon_mem hν hν1 (T.base hy)) t)
  rw [d.agrees hν hν1 hh] at ht
  have he := hd.hasFDerivAt.comp_hasDerivAt t ht
  rw [extend, tSignedTube.foot, T.read_action hν hν1 d t hy]
  exact he

theorem action_chart {p : Vec5} (hp : p ∈ tHorizon ν) {s : ℝ} (hs : s ∈ Ioo (-T.width) T.width)
    (t : ℝ) : T.action V t (T.chart (s, p)) = T.chart (s, tAction ν V t p) := by
  rw [action, tSignedTube.param, tSignedTube.foot,
    T.left (show (s, p) ∈ Ioo (-T.width) T.width ×ˢ tHorizon ν from ⟨hs, hp⟩)]

theorem action_face (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V)
    (hx : x ∈ tHorizon ν) (t : ℝ) : T.action V t x = tAction ν V t x := by
  have he := T.action_chart (V := V) hx (s := 0) ⟨neg_lt_zero.mpr T.pos, T.pos⟩ t
  rwa [T.zero _ hx, T.zero _ (d.horizon_mem hν hν1 t hx)] at he

theorem agrees (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) :
    EqOn (T.extend V) V (tHorizon ν) := by
  intro y hy
  have he := (T.solves hν hν1 d).ode y (T.contains hy) 0
  have hf := (d.complete hν hν1).ode y (tHorizon_mem hν hν1 hy) 0
  rw [T.start hν hν1 d (T.contains hy)] at he
  rw [(d.complete hν hν1).initial _ (tHorizon_mem hν hν1 hy), d.agrees hν hν1 hy] at hf
  exact he.unique (hf.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    T.action_face hν hν1 d hy s))

theorem commutes (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) (t u : ℝ) (hx : x ∈ T.region) :
    T.action V t (translate u x) = translate u (T.action V t x) := by
  rw [action, action, T.time_param hx, T.time_foot hx,
    d.commutes hν hν1 t u (tHorizon_mem hν hν1 (T.base hx)),
    T.time_chart _ _ (T.valid hx) _ (d.horizon_mem hν hν1 t (T.base hx))]

theorem extend_stationary (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) :
    stationaryOn (T.extend V) T.region := by
  intro y hy t
  have he := (T.solves hν hν1 d).ode _ (T.stable t hy) 0
  have hf := (T.solves hν hν1 d).ode _ hy 0
  rw [T.start hν hν1 d (T.stable t hy)] at he
  rw [T.start hν hν1 d hy] at hf
  exact he.unique ((hf.add_const (t • basisVec5 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => T.commutes hν hν1 d s t hy))

theorem product (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) (t : ℝ)
    {s : ℝ} (hs : s ∈ Ioo (-T.width) T.width) (hx : x ∈ tHorizon ν) :
    T.action V t (T.chart (s, x)) = T.chart (s, T.action V t x) := by
  rw [T.action_chart hx hs, T.action_face hν hν1 d hx]

def toNormalFlow (hν : 0 < ν) (hν1 : ν < 1) {W : Set Vec5}
    (d : tSeed ν m W V) (T : tAffine ν m U (transverse m V)) :
    tNormalFlow ν m (T.extend V) where
  totSignedTube := T.totSignedTube
  N := transverse m V
  smooth_N := d.transverse_smooth
  initial p hp := by
    have he := T.travels p hp 0 ⟨neg_lt_zero.mpr T.pos, T.pos⟩
    rwa [T.zero p hp, T.initial hp] at he
  null _ hp := d.transverse_null hp
  pairing p hp := by rw [T.agrees hν hν1 d.field hp]; exact d.cross_pair hp
  time_pos p hp := by rw [T.agrees hν hν1 d.field hp]; exact d.pos p hp
  tangent p hp := by rw [T.agrees hν hν1 d.field hp]; exact d.tangent p hp
  normal _ hp u hu := by rw [T.agrees hν hν1 d.field hp]; exact (d.tangent_iff hp u).mp hu
  flow := T.action V
  smooth_flow := (T.solves hν hν1 d.field).joint
  flow_zero := (T.solves hν hν1 d.field).initial
  flow_add t u _ hx := (T.solves hν hν1 d.field).add t u hx
  generates := (T.solves hν hν1 d.field).ode
  commutes t u _ hx := T.commutes hν hν1 d.field t u hx
  preserves_horizon t y hy := by
    rw [T.action_face hν hν1 d.field hy]
    exact d.field.horizon_mem hν hν1 t hy
  product t _ hs _ hx := T.product hν hν1 d.field t hs hx

theorem product_normal (hν : 0 < ν) (hν1 : ν < 1) {W : Set Vec5}
    (d : tSeed ν m W V) {T : tAffine ν m U (transverse m V)} (hx : x ∈ tHorizon ν) :
    (∃ b : ℝ, 0 < b ∧ T.extend V x = b • tNormal ν m x) ∧
      covDerivVec5 m (T.extend V) (T.extend V) x = T.extend V x := by
  have hd := ((T.extend_smooth hν hν1 d.field).contDiffAt
    (T.open_region.mem_nhds (T.contains hx))).differentiableAt (by simp)
  constructor
  · rw [T.agrees hν hν1 d.field hx]; exact d.normal _ hx
  · rw [covDerivVec5, ← MyersPerryRigidity.LC.along _ hd, T.agrees hν hν1 d.field hx,
      tNabla_congr _ hν hν1 hx hd (d.at_face hx) (T.agrees hν hν1 d.field) (d.tangent x hx),
      d.gravity x hx]

structure Transported (X : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ X T.region
  tangent : ∀ p ∈ tHorizon ν, fderiv ℝ (RingOptics.level ν) p (X p) = 0
  commutes : ∀ y ∈ T.region, bracket T.L X y = 0

theorem moves (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) (t : ℝ) (hx : x ∈ T.region) :
    fderiv ℝ (T.action V t) x (T.L x) = T.L (T.action V t x) := by
  have hv := T.valid hx
  have hp := T.base hx
  have hd : ContDiffOn ℝ ∞ (T.action V t) T.region :=
    (T.solves hν hν1 d).joint.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨mem_univ t, hy⟩)
  have ha := regular T.open_region (T.coordinates ⟨hv, hp⟩) hd
  have hf := ha.hasFDerivAt.comp_hasDerivAt (T.param x) (T.travels _ hp _ hv)
  have he : T.action V t ∘ (fun s => T.chart (s, T.foot x)) =ᶠ[𝓝 (T.param x)]
      fun s => T.chart (s, tAction ν V t (T.foot x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    exact T.action_chart hp hs t
  have hh := hf.unique ((T.travels _ (d.horizon_mem hν hν1 t hp) _ hv).congr_of_eventuallyEq he)
  rw [T.recover_point hx, T.right hx] at hh
  exact hh

theorem transported (hν : 0 < ν) (hν1 : ν < 1) (d : tField ν V) :
    T.Transported (T.extend V) := by
  refine ⟨T.extend_smooth hν hν1 d, fun y hy => ?_, fun y hy => ?_⟩
  · rw [T.agrees hν hν1 d hy]; exact d.tangent _ hy
  have f := T.solves hν hν1 d
  obtain ⟨hi, hr⟩ := f.variational hy 0
  have h₁ := hr.clm_apply (hasDerivAt_const 0 (T.L y))
  have h₂ := (regular T.open_region (f.maps 0 hy) T.smooth).hasFDerivAt.comp_hasDerivAt 0
    (f.ode _ hy 0)
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun t => T.moves hν hν1 d t hy))
  simp only [f.initial _ hy, hi, map_zero, add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] at he
  exact sub_eq_zero.mpr he

theorem bracket_closed (hν : 0 < ν) (hν1 : ν < 1)
    (hX : T.Transported X) (hY : T.Transported Y) :
    T.Transported (bracket X Y) := by
  refine ⟨smooth_bracket T.open_region hX.smooth hY.smooth, fun y hy => ?_,
    fun _ hx => commute_bracket T.open_region hx T.smooth hX.smooth hY.smooth
      hX.commutes hY.commutes⟩
  have hl_cd := (RingOptics.level_cd hν).mono T.in_domain
  have hd := MyersPerryRigidity.LC.diff_map T.open_region (T.contains hy) hl_cd
  have h₁ := congr_tTangent hν hν1 hy (hd.clm_apply (regular T.open_region (T.contains hy) hY.smooth))
    (differentiableAt_const (0 : ℝ)) (fun z hz => hY.tangent z hz) (hX.tangent _ hy)
  have h₂ := congr_tTangent hν hν1 hy (hd.clm_apply (regular T.open_region (T.contains hy) hX.smooth))
    (differentiableAt_const (0 : ℝ)) (fun z hz => hX.tangent z hz) (hY.tangent _ hy)
  rw [fderiv_const_apply, _root_.zero_apply] at h₁ h₂
  have he := deriv_switch T.open_region (T.contains hy) hl_cd hX.smooth hY.smooth
  rw [h₁, h₂, zero_add] at he
  exact he.symm

def tScreen (ν : ℝ) (u : Vec5) (y : Vec5) : Vec5 :=
  u - fderiv ℝ (RingOptics.level ν) y u • RingOptics.ray ν y

theorem tProjected (hν : 0 < ν) (hν1 : ν < 1) (u : Vec5) : tField ν (tScreen ν u) := by
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (RingOptics.level ν) y u) (RingOptics.domain ν) :=
    ((RingOptics.level_cd hν).fderiv_of_isOpen (RingOptics.domain_open ν) (by simp)).clm_apply
      contDiffOn_const
  refine ⟨(contDiffOn_const.sub (hd.smul (RingOptics.ray_cd hν))).mono
      (fun _ hy => tHorizon_mem hν hν1 hy),
    fun y hy t => ?_, fun y hy => ?_⟩
  · have hdom := tHorizon_mem hν hν1 hy
    simp only [tScreen, RingOptics.invariant_ray hν hdom t, dr_translate hν hdom t]
  · rw [tScreen, map_sub, map_smul, RingOptics.ray_level hν (tHorizon_mem hν hν1 hy),
      smul_eq_mul, mul_one, sub_self]

theorem extend_tangent (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) {v : Vec5}
    (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    T.extend (tScreen ν v) x = v := by
  rw [T.agrees hν hν1 (tProjected hν hν1 v) hx, tScreen, hv, zero_smul, sub_zero]

theorem split (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ T.region) (u : Vec5) :
    ∃ a : ℝ, ∃ X : VecField5, T.Transported X ∧ u = a • T.L x + X x := by
  let p := T.foot x
  let s := T.param x
  let v := fderiv ℝ T.foot x u
  let a := fderiv ℝ T.param x u
  let D := fderiv ℝ T.chart (s, p)
  have hd := T.chart_deriv hν hν1 hx
  have ht : D (1, 0) = T.L x := by
    have hh : HasDerivAt (fun t => (t, p)) (1, 0) s :=
      HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ p)
    have ha : DifferentiableAt ℝ T.chart (s, p) := hd
    have hb := ha.hasFDerivAt.comp_hasDerivAt s hh
    have he := hb.unique (T.travels _ (T.base hx) _ (T.valid hx))
    rw [T.recover_point hx] at he
    exact he
  have hi := (T.diff_param hx).hasFDerivAt.prodMk (T.diff_foot hx).hasFDerivAt
  have hc := hd.hasFDerivAt.comp (f := fun y => (T.param y, T.foot y)) x hi
  have he : T.chart ∘ (fun y => (T.param y, T.foot y)) =ᶠ[𝓝 x] id := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.recover_point hy
  have h₁ : D (a, v) = u :=
    DFunLike.congr_fun (hc.unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)) u
  have h₂ : tScreen ν v p = v := by
    change v - fderiv ℝ (RingOptics.level ν) (T.foot x) (fderiv ℝ T.foot x u) •
      RingOptics.ray ν p = v
    rw [T.foot_tangent hν hν1 hx, zero_smul, sub_zero]
  refine ⟨a, T.extend (tScreen ν v), T.transported hν hν1 (tProjected hν hν1 v), ?_⟩
  change u = a • T.L x + D (0, tScreen ν v p)
  rw [h₂, ← ht, ← map_smul, ← map_add, show a • ((1, 0) : ℝ × Vec5) + (0, v) = (a, v) by simp]
  exact h₁.symm

theorem constant {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : Vec5 → B}
    (hs : ContDiffOn ℝ ∞ f T.region) (hf : ∀ y ∈ T.region, fderiv ℝ f y (T.L y) = 0)
    (hx : x ∈ T.region) : f x = f (T.foot x) := by
  have hp := T.base hx
  have hd (s) (ha : s ∈ Ioo (-T.width) T.width) :
      HasDerivAt (fun t => f (T.chart (t, T.foot x))) 0 s := by
    have hm := T.coordinates (show (s, T.foot x) ∈ Ioo (-T.width) T.width ×ˢ tHorizon ν from ⟨ha, hp⟩)
    have h := (regular T.open_region hm hs).hasFDerivAt.comp_hasDerivAt s (T.travels _ hp _ ha)
    exact h.congr_deriv (hf _ hm)
  have h₀ : (0 : ℝ) ∈ Ioo (-T.width) T.width := ⟨neg_lt_zero.mpr T.pos, T.pos⟩
  have he := MyersPerryRigidity.Crossing.constant hd (T.valid hx) h₀
  rwa [T.recover_point hx, T.zero _ hp] at he

theorem affine (hx : x ∈ T.region) : nabla m T.L x (T.L x) = 0 :=
  (MyersPerryRigidity.LC.along m (regular T.open_region hx T.smooth) _).trans (T.geodesic _ hx)

theorem nullity (M : Patch m T.region) (hn : ∀ p ∈ tHorizon ν, quadForm5 (m p) (N p) = 0)
    (hx : x ∈ T.region) : MyersPerryRigidity.LC.inner m T.L T.L x = 0 := by
  have he (y) (hy : y ∈ T.region) :
      fderiv ℝ (MyersPerryRigidity.LC.inner m T.L T.L) y (T.L y) = 0 := by
    rw [metric_deriv M hy T.smooth T.smooth, T.affine hy, zero_left, zero_right, add_zero]
  rw [T.constant (smooth_inner M.hg T.smooth T.smooth) he hx,
    MyersPerryRigidity.LC.inner, T.initial (T.base hx)]
  exact hn _ (T.base hx)

theorem geodesic_pair (M : Patch m T.region) (hn : ∀ p ∈ tHorizon ν, quadForm5 (m p) (N p) = 0)
    (hX : T.Transported X) (hx : x ∈ T.region) :
    fderiv ℝ (MyersPerryRigidity.LC.inner m T.L X) x (T.L x) = 0 := by
  have he := hX.commutes _ hx
  rw [torsion M hx, sub_eq_zero] at he
  rw [metric_deriv M hx T.smooth hX.smooth, T.affine hx, zero_left, zero_add, he]
  have hh := DFunLike.congr_fun (zero_rate T.open_region hx (fun y hy => T.nullity M hn hy)) (X x)
  change fderiv ℝ (MyersPerryRigidity.LC.inner m T.L T.L) x (X x) = 0 at hh
  rw [metric_deriv M hx T.smooth T.smooth, bilinForm5_symm (M.hs _ hx)
    (nabla m T.L x (X x)) (T.L x)] at hh
  linarith only [hh]

theorem gauss (M : Patch m T.region) (hn : ∀ p ∈ tHorizon ν, quadForm5 (m p) (N p) = 0)
    (hX : T.Transported X) (hx : x ∈ T.region) :
    MyersPerryRigidity.LC.inner m T.L X x =
      bilinForm5 (m (T.foot x)) (N (T.foot x)) (X (T.foot x)) := by
  rw [T.constant (smooth_inner M.hg T.smooth hX.smooth)
    (fun _ hy => T.geodesic_pair M hn hX hy) hx, MyersPerryRigidity.LC.inner,
    T.initial (T.base hx)]

theorem cross_constant (M : Patch m T.region) (hn : ∀ p ∈ tHorizon ν, quadForm5 (m p) (N p) = 0)
    (hX : T.Transported X) (hY : T.Transported Y) (hx : x ∈ T.region) :
    fderiv ℝ (fun y => fderiv ℝ (MyersPerryRigidity.LC.inner m T.L X) y (Y y)) x (T.L x) = 0 := by
  have ha := smooth_inner M.hg T.smooth hX.smooth
  rw [deriv_switch T.open_region hx ha T.smooth hY.smooth, hY.commutes _ hx, map_zero, add_zero]
  have he := zero_rate
    (F := fun y => fderiv ℝ (MyersPerryRigidity.LC.inner m T.L X) y (T.L y))
    T.open_region hx (fun _ hy => T.geodesic_pair M hn hX hy)
  rw [he, _root_.zero_apply]

theorem ds (hx : x ∈ T.region) : fderiv ℝ T.param x (T.L x) = 1 := by
  rw [evaluate]; exact T.unit_speed T.travels hx

theorem tangent_zero (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    fderiv ℝ T.param x u = 0 := by
  have he : EqOn T.param (fun _ => (0 : ℝ)) (tHorizon ν) := fun _ hp => T.param_zero hp
  rw [congr_tTangent hν hν1 hx (regular T.open_region (T.contains hx) T.param_smooth)
    (differentiableAt_const _) he hu, fderiv_const_apply, _root_.zero_apply]

theorem by_density {f₁ f₂ : Scalar} (hx : x ∈ T.region)
    (hf : ContinuousAt f₁ x) (hg : ContinuousAt f₂ x)
    (he : ∀ y ∈ T.region, T.param y ≠ 0 → f₁ y = f₂ y) : f₁ x = f₂ x := by
  by_cases ha : T.param x = 0
  · have hp : x ∈ tHorizon ν := (T.face hx).mp ha
    have h₀ : (0 : ℝ) ∈ Ioo (-T.width) T.width := ⟨neg_lt_zero.mpr T.pos, T.pos⟩
    have hu := (T.travels x hp _ h₀).continuousAt
    have ht0 : Tendsto (fun t => T.chart (t, x)) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hc := hu.tendsto
      rwa [T.zero x hp] at hc
    have ht : Tendsto (fun t => T.chart (t, x)) (𝓝[≠] (0 : ℝ)) (𝓝 x) :=
      ht0.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht) ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with t h hne
    apply he (T.chart (t, x))
      (T.coordinates (show (t, x) ∈ Ioo (-T.width) T.width ×ˢ tHorizon ν from ⟨h, hp⟩))
    rw [T.read h hp]
    exact hne
  exact he _ hx ha

theorem divide_on_rays (M : Patch m T.region) {f : Scalar} (hf : ContDiffOn ℝ ∞ f T.region)
    (h₀ : ∀ y ∈ tHorizon ν, f y = 0) :
    ∃ a : Scalar, ContDiffOn ℝ ∞ a T.region ∧
      ∀ y ∈ T.region, f y = T.param y * a y := by
  obtain ⟨P⟩ := NormalRays.of_product T.open_region T.param_smooth
    (fun _ hx => abs_lt.mpr (T.valid hx)) T.foot_smooth (fun _ hx => T.base hx)
    T.smooth_chart T.coordinates T.zero (fun _ hx => T.recover_point hx) T.travels
  exact ⟨_, P.smooth_moment 0 (Transport.cd_along M T.smooth hf),
    fun _ hx => P.initial_moment M T.smooth hf h₀ hx⟩

structure Adapted (Z : VecField5) : Prop where
  seed : tSeed ν m T.region Z
  carried : T.Transported Z
  vacuum : ∀ p ∈ tHorizon ν, ∀ i j, ricci5 m p i j = 0
  null : ∀ p ∈ tHorizon ν, quadForm5 (m p) (N p) = 0
  conormal : ∀ p ∈ tHorizon ν, ∀ u, fderiv ℝ (RingOptics.level ν) p u = 0 →
    bilinForm5 (m p) (N p) u = omega m Z p u

theorem adapted (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (d : tSeed ν (g ∘ coords) (RingOptics.region ν U) V)
    (P : tAffine ν (g ∘ coords) U (transverse (g ∘ coords) V)) :
    P.Adapted (P.extend V) := by
  have M := h.patch P.open_region (P.inside.trans inter_subset_left)
  have hX := P.transported hν hν1 d.field
  have ha := P.agrees hν hν1 d.field
  have hd {p} (hp : p ∈ tHorizon ν) := regular P.open_region (P.contains hp) hX.smooth
  have he {p} (hp : p ∈ tHorizon ν) {u : Vec5}
      (hu : fderiv ℝ (RingOptics.level ν) p u = 0) :=
    tNabla_congr (g ∘ coords) hν hν1 hp (hd hp) (d.at_face hp) ha hu
  refine ⟨⟨M, P.contains, P.in_domain, hX.smooth, P.extend_stationary hν hν1 d.field,
      ?_, ?_, hX.tangent, ?_, ?_⟩, hX,
    fun _ hp => h.toIK.ricci_zero _ (RingOptics.covers hν hν1 h hp).1,
    fun _ hp => d.transverse_null hp, ?_⟩
  · intro p hp; rw [ha hp]; exact d.pos _ hp
  · intro p hp; rw [ha hp]; exact d.normal _ hp
  · intro p hp; rw [ha hp, he hp (d.tangent _ hp), d.gravity _ hp]
  · intro p hp u v hu hv; rw [he hp hu]; exact d.geodesic _ hp _ _ hu hv
  · intro p hp u hu; rw [d.null_slot hp u hu, omega_apply, omega_apply, ha hp, he hp hu]

namespace Adapted
variable {T : tAffine ν m U N} (d : T.Adapted Z)
include d

theorem inverse_order (hx : x ∈ T.region) : bracket Z T.L x = 0 := by
  have he := d.carried.commutes _ hx
  rw [bracket, sub_eq_zero] at he
  exact sub_eq_zero.mpr he.symm

theorem cross_on_face (hν : 0 < ν) (hν1 : ν < 1) (hX : T.Transported X) (hx : x ∈ tHorizon ν) :
    fderiv ℝ (MyersPerryRigidity.LC.inner m T.L X) x (Z x) =
      MyersPerryRigidity.LC.inner m T.L (bracket Z X) x := by
  have h := d.seed
  have hy := T.contains hx
  have he : EqOn (MyersPerryRigidity.LC.inner m T.L X)
      (fun y => omega m Z y (X y)) (tHorizon ν) := by
    intro y hp
    rw [MyersPerryRigidity.LC.inner, T.initial hp, d.conormal _ hp _ (hX.tangent _ hp)]
  have h₁ := regular T.open_region hy (smooth_inner h.patch.hg T.smooth hX.smooth)
  have h₂ := regular T.open_region hy hX.smooth
  have hb := (T.bracket_closed hν hν1 d.carried hX).tangent x hx
  rw [congr_tTangent hν hν1 hx h₁ ((h.form_diff hx).clm_apply h₂) he (h.tangent _ hx),
    MyersPerryRigidity.LC.apply_deriv (h.form_diff hx) h₂,
    MyersPerryRigidity.LC.inner, T.initial hx, d.conormal _ hx _ hb, bracket, map_sub]
  linarith only [h.invariant hν hν1 hx (d.vacuum _ hx) (hX.tangent _ hx)]

theorem cross (hν : 0 < ν) (hν1 : ν < 1) (hX : T.Transported X) (hx : x ∈ T.region) :
    MyersPerryRigidity.LC.inner (lie m Z) T.L X x = 0 := by
  have M := d.seed.patch
  have hY := T.bracket_closed hν hν1 d.carried hX
  have hd : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ (MyersPerryRigidity.LC.inner m T.L X) y (Z y)) T.region :=
    ((smooth_inner M.hg T.smooth hX.smooth).fderiv_of_isOpen T.open_region (by simp)).clm_apply
      d.carried.smooth
  have h₀ : MyersPerryRigidity.LC.inner m (bracket Z T.L) X x = 0 := by
    rw [MyersPerryRigidity.LC.inner, d.inverse_order hx, zero_left]
  rw [lie_formula T.open_region hx M.hg d.carried.smooth T.smooth hX.smooth,
    T.constant hd (fun _ hy => T.cross_constant M d.null hX d.carried hy) hx,
    d.cross_on_face hν hν1 hX (T.base hx), h₀, sub_zero,
    T.constant (smooth_inner M.hg T.smooth hY.smooth)
      (fun _ hy => T.geodesic_pair M d.null hY hy) hx, sub_self]

theorem cross_self (hx : x ∈ T.region) :
    MyersPerryRigidity.LC.inner (lie m Z) T.L T.L x = 0 := by
  have he := zero_rate (F := MyersPerryRigidity.LC.inner m T.L T.L) T.open_region hx
    (fun _ hy => T.nullity d.seed.patch d.null hy)
  rw [lie_formula T.open_region hx d.seed.patch.hg d.carried.smooth T.smooth T.smooth,
    he, _root_.zero_apply, MyersPerryRigidity.LC.inner, MyersPerryRigidity.LC.inner,
    d.inverse_order hx, zero_left, zero_right, sub_zero, sub_zero]

theorem all_cross (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ T.region) (v : Vec5) :
    bilinForm5 (lie m Z x) (T.L x) v = 0 := by
  obtain ⟨a, Y₀, hY, he⟩ := T.split hν hν1 hx v
  have h₁ : bilinForm5 (lie m Z x) (T.L x) (T.L x) = 0 := d.cross_self hx
  have h₂ : bilinForm5 (lie m Z x) (T.L x) (Y₀ x) = 0 := d.cross hν hν1 hY hx
  rw [he, bilinForm5_add_right, bilinForm5_smul_right, h₁, h₂, mul_zero, add_zero]

theorem transverse_lie (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ T.region) (j : I) :
    ∑ i, T.L x i * lieDerivMetric5 Z m x i j = 0 := by
  have he := d.all_cross hν hν1 hx (basisVec5 j)
  rw [at_right] at he
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans he

theorem reverse_cross (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ T.region) (u : Vec5) :
    bilinForm5 (lie m Z x) u (T.L x) = 0 := by
  have hd := regular T.open_region hx d.carried.smooth
  have he := d.all_cross hν hν1 hx u
  rw [lie_metric d.seed.patch hx hd] at he
  rw [lie_metric d.seed.patch hx hd, add_comm, he]

theorem initial (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) (u v : Vec5) :
    bilinForm5 (lie m Z x) u v = 0 := by
  have hy := T.contains hx
  obtain ⟨a, A, hA, ha⟩ := T.split hν hν1 hy u
  obtain ⟨b, B, hB, hb⟩ := T.split hν hν1 hy v
  rw [ha, bilinForm5_add_left, bilinForm5_smul_left, d.all_cross hν hν1 hy, mul_zero, zero_add,
    hb, bilinForm5_add_right, bilinForm5_smul_right, d.reverse_cross hν hν1 hy, mul_zero, zero_add,
    lie_metric d.seed.patch hy (d.seed.at_face hx),
    d.seed.geodesic _ hx _ _ (hA.tangent _ hx) (hB.tangent _ hx),
    d.seed.geodesic _ hx _ _ (hB.tangent _ hx) (hA.tangent _ hx), add_zero]

theorem one (hx : x ∈ T.region) : MyersPerryRigidity.LC.inner m Z T.L x = 1 := by
  rw [MyersPerryRigidity.LC.inner, bilinForm5_symm (d.seed.patch.hs _ hx)]
  exact (T.gauss d.seed.patch d.null d.carried hx).trans
    ((d.conormal _ (T.base hx) _ (d.carried.tangent _ (T.base hx))).trans
      (d.seed.unit_form (T.base hx)))

theorem mixed_rate (hν : 0 < ν) (hν1 : ν < 1) (hX : T.Transported X) (hx : x ∈ tHorizon ν) :
    fderiv ℝ (MyersPerryRigidity.LC.inner m Z X) x (T.L x) =
      -2 * MyersPerryRigidity.LC.inner m T.L X x := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hp := d.carried.smooth
  have h₁ := d.all_cross hν hν1 hy (X x)
  rw [lie_metric M hy (d.seed.at_face hx)] at h₁
  have he : MyersPerryRigidity.LC.inner m Z T.L =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [T.open_region.mem_nhds hy] with y h
    exact d.one h
  have h₂ := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (X x)
  rw [metric_deriv M hy hp T.smooth, fderiv_const_apply, _root_.zero_apply] at h₂
  have h₃ := hX.commutes _ hy
  rw [torsion M hy, sub_eq_zero] at h₃
  have ht : bilinForm5 (m x) (nabla m Z x (X x)) (T.L x) =
      MyersPerryRigidity.LC.inner m T.L X x := by
    have hc : bilinForm5 (m x) (Z x) (T.L x) = 1 := d.one hy
    rw [d.seed.recurrent hν hν1 hx (hX.tangent _ hx), bilinForm5_smul_left, hc, mul_one,
      MyersPerryRigidity.LC.inner, T.initial hx, d.conormal _ hx _ (hX.tangent _ hx)]
  rw [metric_deriv M hy hp hX.smooth, h₃]
  linarith only [h₁, h₂, ht]

theorem first_mixed (hν : 0 < ν) (hν1 : ν < 1) (hX : T.Transported X) (hx : x ∈ tHorizon ν) :
    fderiv ℝ (MyersPerryRigidity.LC.inner (lie m Z) Z X) x (T.L x) = 0 := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hZ := d.carried.smooth
  have hB := T.bracket_closed hν hν1 d.carried hX
  let f := MyersPerryRigidity.LC.inner m Z X
  let a := MyersPerryRigidity.LC.inner m Z (bracket Z X)
  have hf : ContDiffOn ℝ ∞ f T.region := smooth_inner M.hg hZ hX.smooth
  have ha : ContDiffOn ℝ ∞ a T.region := smooth_inner M.hg hZ hB.smooth
  have he : MyersPerryRigidity.LC.inner (lie m Z) Z X =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Z y) - a y := by
    filter_upwards [T.open_region.mem_nhds hy] with y h
    rw [lie_formula T.open_region h M.hg hZ hZ hX.smooth]
    have h₀ : MyersPerryRigidity.LC.inner m (bracket Z Z) X y = 0 := by
      rw [MyersPerryRigidity.LC.inner, self, zero_left]
    rw [h₀, sub_zero]
  have hd := MyersPerryRigidity.LC.diff_map T.open_region hy hf
  have hu := regular T.open_region hy (smooth_inner M.hg T.smooth hX.smooth)
  have hh : EqOn (fun y => fderiv ℝ f y (T.L y))
      (fun y => -2 * MyersPerryRigidity.LC.inner m T.L X y) (tHorizon ν) :=
    fun _ hp => d.mixed_rate hν hν1 hX hp
  have hq := congr_tTangent hν hν1 hx (hd.clm_apply (regular T.open_region hy T.smooth))
    ((differentiableAt_const (-2 : ℝ)).fun_mul hu) hh (d.carried.tangent _ hx)
  have h₁ : fderiv ℝ a x (T.L x) = -2 * MyersPerryRigidity.LC.inner m T.L (bracket Z X) x :=
    d.mixed_rate hν hν1 hB hx
  have h₂ : fderiv ℝ (fun y => -2 * MyersPerryRigidity.LC.inner m T.L X y) x (Z x) =
      -2 * MyersPerryRigidity.LC.inner m T.L (bracket Z X) x := by
    rw [fderiv_fun_mul (differentiableAt_const (-2 : ℝ)) hu]
    simp only [fderiv_const_apply, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      smul_eq_mul, mul_zero, add_zero, d.cross_on_face hν hν1 hX hx]
  rw [he.fderiv_eq, fderiv_fun_sub (hd.clm_apply (d.seed.at_face hx)) (regular T.open_region hy ha),
    _root_.sub_apply, deriv_switch T.open_region hy hf T.smooth hZ, d.carried.commutes _ hy,
    map_zero, add_zero, hq, h₂, h₁, sub_self]

theorem grad_face (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    vector m T.param x = Z x := by
  have hy := T.contains hx
  apply separate d.seed.patch hy
  intro w
  obtain ⟨a, Y₀, hY, hw⟩ := T.split hν hν1 hy w
  have h : bilinForm5 (m x) (Z x) (T.L x) = 1 := d.one hy
  rw [recover d.seed.patch hy, hw, map_add, map_smul, T.ds hy,
    T.tangent_zero hν hν1 hx (hY.tangent _ hx),
    bilinForm5_add_right, bilinForm5_smul_right, h,
    (d.seed.tangent_iff hx _).mp (hY.tangent _ hx)]
  rfl

theorem recur (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    nabla m (vector m T.param) x u = omega m Z x u • Z x := by
  rw [tNabla_congr m hν hν1 hx (regular T.open_region (T.contains hx)
    (smooth_vector d.seed.patch T.param_smooth)) (d.seed.at_face hx)
    (fun _ hp => d.grad_face hν hν1 hp) hu, d.seed.recurrent hν hν1 hx hu]

theorem hess_face (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) {u : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0) (v : Vec5) :
    bilinForm5 (of (Hess m T.param x)) u v = omega m Z x u * fderiv ℝ T.param x v := by
  have M := d.seed.patch
  rw [← hessian M (T.contains hx) T.param_smooth, d.recur hν hν1 hx hu, bilinForm5_smul_left,
    ← recover M (T.contains hx) T.param, d.grad_face hν hν1 hx]

theorem normal_deriv (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    fderiv ℝ T.param x (nabla m (vector m T.param) x (T.L x)) = 1 := by
  have M := d.seed.patch
  have hy := T.contains hx
  rw [← recover M hy T.param, d.grad_face hν hν1 hx, bilinForm5_symm (M.hs _ hy),
    hessian M hy T.param_smooth, bilinForm5_symm (symm_Hess M hy T.param_smooth),
    d.hess_face hν hν1 hx (d.seed.tangent _ hx), d.seed.unit_form hx, T.ds hy, one_mul]

theorem norm_zero (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    pair m T.param T.param x = 0 := by
  rw [← pair_vector, d.grad_face hν hν1 hx, T.tangent_zero hν hν1 hx (d.seed.tangent _ hx)]

theorem norm_rate (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    fderiv ℝ (pair m T.param T.param) x (T.L x) = 2 := by
  have M := d.seed.patch
  have hy := T.contains hx
  have hv := smooth_vector M T.param_smooth
  have he : pair m T.param T.param =ᶠ[𝓝 x]
      MyersPerryRigidity.LC.inner m (vector m T.param) (vector m T.param) := by
    filter_upwards [T.open_region.mem_nhds hy] with y h
    exact (square_vector M h T.param).symm
  rw [he.fderiv_eq, metric_deriv M hy hv hv, bilinForm5_symm (M.hs _ hy) _ (vector m T.param x),
    recover M hy T.param, d.normal_deriv hν hν1 hx]
  norm_num

theorem normal_trace (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    (∑ i, nabla m (vector m T.param) x (basisVec5 i) i) = 2 := by
  let F := nabla m (vector m T.param) x
  let n := fderiv ℝ T.param x
  let p := T.L x
  let B := (F - n.smulRight p).toLinearMap
  have hb (u : Vec5) : B u = F u - n u • p := rfl
  have hp : n p = 1 := T.ds (T.contains hx)
  have hz : n (Z x) = 0 := T.tangent_zero hν hν1 hx (d.seed.tangent _ hx)
  have hf : n (B p) = 0 := by
    have h : n (F p) = 1 := d.normal_deriv hν hν1 hx
    rw [hb, map_sub, map_smul, h, hp, smul_eq_mul, mul_one, sub_self]
  have ht (u : Vec5) (hu : n u = 0) : B u = omega m Z x u • Z x := by
    have h := (d.seed.tangent_iff hx u).mpr (by
      rw [← d.grad_face hν hν1 hx, recover d.seed.patch (T.contains hx)]
      exact hu)
    rw [hb, hu, zero_smul, sub_zero]
    exact d.recur hν hν1 hx h
  have he := trace_restriction B (omega m Z x).toLinearMap n p (Z x) hp hz hf ht
  have hs : (∑ i, n (basisVec5 i) * p i) = 1 := by
    rw [← hp]
    conv_rhs => rw [vec5_eq_sum_proj_basis p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  change (∑ i, B (basisVec5 i) i) = omega m Z x (Z x) at he
  simp only [hb, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, hs,
    d.seed.unit_form hx] at he
  change (∑ i, F (basisVec5 i) i) = 2
  linarith only [he]

theorem div_normal (hν : 0 < ν) (hν1 : ν < 1) (hx : x ∈ tHorizon ν) :
    expansion m T.param x = 2 := by
  have hn := regular T.open_region (T.contains hx) (smooth_vector d.seed.patch T.param_smooth)
  rw [← d.normal_trace hν hν1 hx]
  exact Finset.sum_congr rfl fun i _ => (entry m hn i i).symm

end Adapted

structure Factor (Z : VecField5) (k : ℕ) (H : Sym2Field5) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) T.region
  repr : ∀ x ∈ T.region, ∀ i j, lieDerivMetric5 Z m x i j = T.param x ^ k * H x i j

theorem Adapted.order_zero {T : tAffine ν m U N} (d : T.Adapted Z) :
    T.Factor Z 0 (lie m Z) := by
  refine ⟨fun i j => ?_, fun _ _ _ _ => by rw [pow_zero, one_mul]; rfl⟩
  have M := d.seed.patch
  have h := smoothComponent5 d.carried.smooth
  exact ((ContDiffOn.sum (s := Finset.univ)
    fun a _ => (h a).mul (cd_deriv M (M.hg i j) a)).add
    (ContDiffOn.sum fun a _ => (M.hg a j).mul (cd_deriv M (h a) i))).add
    (ContDiffOn.sum fun a _ => (M.hg i a).mul (cd_deriv M (h a) j))

private theorem quadratic_rate {a b c d f e h : Scalar} {x w : Vec5}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (hf : DifferentiableAt ℝ f x) (he : DifferentiableAt ℝ e x)
    (hh : DifferentiableAt ℝ h x) (za : a x = 0) (zb : b x = 0)
    (zc : c x = 0) (zd : d x = 0) (zf : f x = 0) (df : fderiv ℝ f x w = 2) :
    fderiv ℝ (fun y => a y * b y + c y * d y - f y * e y - a y * (c y * h y)) x w =
      -2 * e x := by
  rw [fderiv_fun_sub (((ha.fun_mul hb).fun_add (hc.fun_mul hd)).fun_sub (hf.fun_mul he))
      (ha.fun_mul (hc.fun_mul hh)), fderiv_fun_sub ((ha.fun_mul hb).fun_add (hc.fun_mul hd))
      (hf.fun_mul he), fderiv_fun_add (ha.fun_mul hb) (hc.fun_mul hd),
    fderiv_fun_mul ha hb, fderiv_fun_mul hc hd, fderiv_fun_mul hf he,
    fderiv_fun_mul ha (hc.fun_mul hh)]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    za, zb, zc, zd, zf, df]
  ring

private theorem first_rate {s A B C : Scalar} {x w : Vec5} (k : ℕ)
    (hs : DifferentiableAt ℝ s x) (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) (hc : DifferentiableAt ℝ C x)
    (h₀ : s x = 0) (h₁ : fderiv ℝ s x w = 1)
    (he : (fun y => s y ^ 2 * A y + (k + 1 : ℝ) * s y * B y +
      (k : ℝ) * (k + 1) * C y) =ᶠ[𝓝 x] fun _ => (0 : ℝ)) :
    B x = -(k : ℝ) * fderiv ℝ C x w := by
  let l := (k : ℝ) + 1
  have hd : DifferentiableAt ℝ (fun _ => l) x := differentiableAt_const l
  have hj : DifferentiableAt ℝ (fun _ => (k : ℝ) * l) x := differentiableAt_const _
  simp only [sq] at he
  have hi := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
  rw [fderiv_fun_add (((hs.fun_mul hs).fun_mul ha).fun_add ((hd.fun_mul hs).fun_mul hb))
      (hj.fun_mul hc), fderiv_fun_add ((hs.fun_mul hs).fun_mul ha) ((hd.fun_mul hs).fun_mul hb),
    fderiv_fun_mul hj hc, fderiv_fun_mul (hs.fun_mul hs) ha, fderiv_fun_mul (hd.fun_mul hs) hb,
    fderiv_fun_mul hd hs, fderiv_fun_mul hs hs] at hi
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h₀, h₁, fderiv_const_apply,
    _root_.zero_apply, mul_zero, zero_mul, zero_add, add_zero, mul_one, l] at hi
  apply mul_left_cancel₀ (show (k : ℝ) + 1 ≠ 0 by positivity)
  linarith only [hi]

namespace Factor
variable {T : tAffine ν m U N} {k : ℕ}

theorem on_pair (a : T.Factor Z k H) (hx : x ∈ T.region) (u v : Vec5) :
    bilinForm5 (lie m Z x) u v = T.param x ^ k * bilinForm5 (H x) u v := by
  simp only [lie, bilinForm5, of_apply, a.repr x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem increase (a : T.Factor Z k H) (M : Patch m T.region)
    (h : ∀ p ∈ tHorizon ν, ∀ u v, bilinForm5 (H p) u v = 0) :
    ∃ B, T.Factor Z (k + 1) B := by
  have he (i j : I) (p : Vec5) (hp : p ∈ tHorizon ν) : H p i j = 0 := by
    simpa [bilinForm5, basisVec5] using h p hp (basisVec5 i) (basisVec5 j)
  choose b hb hd using fun i j => T.divide_on_rays M (a.smooth i j) (he i j)
  refine ⟨fun y => of (fun i j => b i j y), ⟨hb, fun y hy i j => ?_⟩⟩
  rw [a.repr y hy, hd i j y hy, pow_succ, mul_assoc, of_apply]

theorem symmetric (a : T.Factor Z k H) (M : Patch m T.region) (hx : x ∈ T.region) :
    (H x).IsSymm := by
  ext i j
  change H x j i = H x i j
  apply T.by_density hx (regular T.open_region hx (a.smooth j i)).continuousAt
    (regular T.open_region hx (a.smooth i j)).continuousAt
  intro y hy hne
  exact mul_left_cancel₀ (pow_ne_zero k hne) <| (a.repr y hy j i).symm.trans
    ((lieDerivMetric5_symm (Z := Z) M.ho M.hs hy j i).trans (a.repr y hy i j))

theorem cross (a : T.Factor Z k H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hx : x ∈ T.region) (v : Vec5) :
    bilinForm5 (H x) (T.L x) v = 0 := by
  have hc := smooth_inner a.smooth T.smooth (contDiffOn_const (c := v))
  apply T.by_density (f₁ := MyersPerryRigidity.LC.inner H T.L (fun _ => v)) (f₂ := fun _ => 0)
    hx (regular T.open_region hx hc).continuousAt continuousAt_const
  intro y hy hne
  apply mul_left_cancel₀ (pow_ne_zero k hne)
  change T.param y ^ k * bilinForm5 (H y) (T.L y) v = T.param y ^ k * 0
  rw [← a.on_pair hy, d.all_cross hν hν1 hy, mul_zero]

theorem vanish (a : T.Factor Z k H) (hx : x ∈ tHorizon ν) (i j : I)
    (l : List I) (hl : l.length < k) :
    iterPderiv5 l (fun p => lieDerivMetric5 Z m p i j) x = 0 := by
  have he : (fun p => lieDerivMetric5 Z m p i j) =ᶠ[𝓝 x] fun p => T.param p ^ k * H p i j := by
    filter_upwards [T.open_region.mem_nhds (T.contains hx)] with p hp
    exact a.repr _ hp i j
  rw [iterPderiv5_congr_nhds l he]
  exact iterPderiv5_radial_pow_zero T.open_region T.param_smooth (a.smooth i j) (T.contains hx)
    (T.param_zero hx) l hl

theorem stationary (a : T.Factor Z k H) (d : T.Adapted Z) (ht : TimeInvariant T.region m) :
    TimeInvariant T.region H := by
  intro p hp t
  ext i j
  have hc : ContinuousAt (translate t) p := by unfold translate; fun_prop
  have hf := regular T.open_region (T.stable t hp) (a.smooth i j)
  have hg := regular T.open_region hp (a.smooth i j)
  apply T.by_density (f₁ := fun y => H (translate t y) i j) (f₂ := fun y => H y i j)
    hp (hf.continuousAt.comp hc) hg.continuousAt
  intro y hy hne
  have hh := ht.deformation (Z := Z) d.seed.stat T.open_region y hy t
  apply mul_left_cancel₀ (pow_ne_zero k hne)
  have e := a.repr _ (T.stable t hy) i j
  rw [hh, T.time_param hy t] at e
  exact e.symm.trans (a.repr _ hy i j)

theorem mixed_one (a : T.Factor Z 1 H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hx : x ∈ tHorizon ν) {v : Vec5}
    (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 (H x) (Z x) v = 0 := by
  let X₀ := T.extend (tScreen ν v)
  have hX : T.Transported X₀ := T.transported hν hν1 (tProjected hν hν1 v)
  have h₀ := d.first_mixed hν hν1 hX hx
  have he : MyersPerryRigidity.LC.inner (lie m Z) Z X₀ =ᶠ[𝓝 x]
      fun y => T.param y * MyersPerryRigidity.LC.inner H Z X₀ y := by
    filter_upwards [T.open_region.mem_nhds (T.contains hx)] with y hy
    simpa only [pow_one, MyersPerryRigidity.LC.inner] using a.on_pair hy (Z y) (X₀ y)
  have hp := regular T.open_region (T.contains hx)
    (smooth_inner a.smooth d.seed.smooth hX.smooth)
  rw [he.fderiv_eq, fderiv_fun_mul (regular T.open_region (T.contains hx) T.param_smooth) hp] at h₀
  simpa only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, T.ds (T.contains hx),
    T.param_zero hx, mul_one, one_mul, zero_mul, add_zero, zero_add,
    MyersPerryRigidity.LC.inner, X₀, T.extend_tangent hν hν1 hx hv] using h₀

theorem all_mixed (a : T.Factor Z k H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hx : x ∈ tHorizon ν)
    (he : ∀ v, fderiv ℝ (RingOptics.level ν) x v = 0 → bilinForm5 (H x) (Z x) v = 0) (w : Vec5) :
    bilinForm5 (H x) (Z x) w = 0 := by
  have hy := T.contains hx
  obtain ⟨c, Y₀, hY, hw⟩ := T.split hν hν1 hy w
  rw [hw, bilinForm5_add_right, bilinForm5_smul_right, he _ (hY.tangent _ hx),
    bilinForm5_symm (a.symmetric d.seed.patch hy), a.cross hν hν1 d hy, mul_zero, add_zero]

theorem identity (a : T.Factor Z (k + 1) H) (d : T.Adapted Z)
    (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0) (hx : x ∈ T.region) (u v : Vec5) :
    T.param x ^ 2 * test (rest m H) u v x +
      (k + 1 : ℝ) * T.param x * test (middle m T.param H) u v x +
      (k : ℝ) * (k + 1) * test (lead m T.param H) u v x = 0 := by
  have M := d.seed.patch
  have hs := T.param_smooth
  have h : Smooth2 T.region H := a.smooth
  have hr := smooth_test (smooth_rest M h) u v
  have hm := smooth_test (smooth_middle M hs h) u v
  have hl := smooth_test (smooth_lead M hs h) u v
  let c := (k : ℝ) + 1
  have hf := (((hs.pow 2).mul hr).add (((contDiffOn_const (c := c)).mul hs).mul hm)).add
    ((contDiffOn_const (c := k * c)).mul hl)
  exact T.by_density hx (regular M.ho hx hf).continuousAt (continuousAt_const (y := (0 : ℝ)))
    (fun _ hy hne => test_eq M hy hs h k (K := lie m Z) a.repr
      (vacuum M hv d.seed.smooth hy) hne u v)

theorem mixed_higher (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {v : Vec5} (ht : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 (H x) (Z x) v = 0 := by
  by_cases h : k = 0
  · subst k; exact a.mixed_one hν hν1 d hx ht
  have hy := T.contains hx
  have M := d.seed.patch
  have he := a.identity d hv hy (T.L x) v
  have hs := a.symmetric M hy
  simp only [T.param_zero hx, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_add,
    lead, test, top_pair M hy hs, T.ds hy, T.tangent_zero hν hν1 hx ht,
    d.norm_zero hν hν1 hx, one_mul, add_zero, sub_zero, d.grad_face hν hν1 hx] at he
  rw [bilinForm5_symm hs]
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr h) (by positivity))

theorem kernel (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) (u : Vec5) : bilinForm5 (H x) (Z x) u = 0 :=
  a.all_mixed hν hν1 d hx (fun _ ht => a.mixed_higher hν hν1 d hv hx ht) u

theorem kernel_right (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) (w : Vec5) : bilinForm5 (H x) w (Z x) = 0 := by
  rw [bilinForm5_symm (a.symmetric d.seed.patch (T.contains hx)), a.kernel hν hν1 d hv hx]

theorem lead_rate (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0)
    (hw : fderiv ℝ (RingOptics.level ν) x v = 0) :
    fderiv ℝ (test (lead m T.param H) u v) x (T.L x) = -2 * bilinForm5 (H x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  have h : Smooth2 T.region H := a.smooth
  let N₁ := vector m T.param
  let P := fun w y => fderiv ℝ T.param y w
  let K := fun w => MyersPerryRigidity.LC.inner H (fun _ => w) N₁
  have hp (w : Vec5) : DifferentiableAt ℝ (P w) x :=
    regular M.ho hy ((T.param_smooth.fderiv_of_isOpen M.ho (by simp)).clm_apply contDiffOn_const)
  have hk (w : Vec5) : DifferentiableAt ℝ (K w) x :=
    regular M.ho hy (smooth_inner h contDiffOn_const (smooth_vector M T.param_smooth))
  have hz (w : Vec5) : K w x = 0 := by
    rw [show K w x = bilinForm5 (H x) w (vector m T.param x) from rfl, d.grad_face hν hν1 hx,
      bilinForm5_symm (a.symmetric M hy), a.kernel hν hν1 d hv hx]
  have he : test (lead m T.param H) u v =ᶠ[𝓝 x] fun y =>
      P u y * K v y + P v y * K u y - pair m T.param T.param y * test H u v y -
      P u y * (P v y * tr m H y) := by
    filter_upwards [T.open_region.mem_nhds hy] with y hend
    exact top_pair M hend (a.symmetric M hend) T.param u v
  rw [he.fderiv_eq]
  exact quadratic_rate (hp u) (hk v) (hp v) (hk u)
    (diff M hy (cd_pair M T.param_smooth T.param_smooth))
    (diff M hy (smooth_test h u v)) (diff M hy (smooth_tr M h))
    (T.tangent_zero hν hν1 hx hu) (hz v) (T.tangent_zero hν hν1 hx hw) (hz u)
    (d.norm_zero hν hν1 hx) (d.norm_rate hν hν1 hx)

theorem middle_face (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0)
    (hw : fderiv ℝ (RingOptics.level ν) x v = 0) :
    test (middle m T.param H) u v x = 2 * k * bilinForm5 (H x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hs := T.param_smooth
  have h : Smooth2 T.region H := a.smooth
  have he := first_rate k (diff M hy hs) (diff M hy (smooth_test (smooth_rest M h) u v))
    (diff M hy (smooth_test (smooth_middle M hs h) u v))
    (diff M hy (smooth_test (smooth_lead M hs h) u v))
    (T.param_zero hx) (T.ds hy)
    (by filter_upwards [M.ho.mem_nhds hy] with y h using a.identity d hv h u v)
  rw [he, a.lead_rate hν hν1 d hv hx hu hw]
  ring

theorem kill_motion (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u : Vec5} (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    Kills u (motion m H Z x) := by
  intro j
  rw [motion_pair m H (d.seed.at_face hx), d.seed.recurrent hν hν1 hx hu,
    bilinForm5_smul_right, a.kernel_right hν hν1 d hv hx, mul_zero]

theorem kill_slot (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u : Vec5} (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    Kills u (fun i j => mixed m H Z x i j + motion m H Z x i j) := by
  have M := d.seed.patch
  have hy := T.contains hx
  have h : Smooth2 T.region H := a.smooth
  have h₀ (y : Vec5) (hp : y ∈ tHorizon ν) (j : I) : slot H Z y j = 0 :=
    (at_left (H y) j (Z y)).symm.trans (a.kernel_right hν hν1 d hv hp _)
  intro j
  have hf : ContDiffOn ℝ ∞ (fun y => slot H Z y j) T.region :=
    ContDiffOn.sum (s := Finset.univ) fun i _ => (h j i).mul (smoothComponent5 d.seed.smooth i)
  have hh : EqOn (fun y => slot H Z y j) (fun _ => (0 : ℝ)) (tHorizon ν) := fun _ hp => h₀ _ hp j
  rw [mixed_pair M hy h d.seed.smooth (h₀ x hx),
    congr_tTangent hν hν1 hx (diff M hy hf) (differentiableAt_const _) hh hu,
    fderiv_const_apply, _root_.zero_apply]

theorem contract_face (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0)
    (hw : fderiv ℝ (RingOptics.level ν) x v = 0) :
    test (contract T.param (changeConn m H)) u v x = -bilinForm5 (lie H Z x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hi := (a.kill_slot hν hν1 d hv hx hu).sub
    (Kills.normal (T.tangent_zero hν hν1 hx hu) (fun j => ∑ b, changeConn m H x b b j))
  have hj := a.kill_slot hν hν1 d hv hx hw
  have he : bilinForm5 (-(lie H Z x)) u v = -bilinForm5 (lie H Z x) u v := by
    simp only [bilinForm5, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [← he]
  apply Kills.split hi hj
  intro i j
  rw [contracted M hy, Matrix.neg_apply, lie, of_apply,
    ← lie_drift M hy (a.symmetric M hy) Z i j]
  simp only [mixed, MyersPerryRigidity.Palatini.drift, d.grad_face hν hν1 hx]
  ring

theorem kill_corner (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u : Vec5} (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    Kills u (corner m T.param H x) := by
  have hy := T.contains hx
  have M := d.seed.patch
  have he (b : I) : (∑ i, Hess m T.param x b i * u i) = omega m Z x u * pderiv5 b T.param x := by
    have hh := d.hess_face hν hν1 hx hu (basisVec5 b)
    rw [bilinForm5_symm (symm_Hess M hy T.param_smooth), at_left] at hh
    exact hh
  intro j
  have hk := a.kernel_right hν hν1 d hv hx (basisVec5 j)
  rw [← d.grad_face hν hν1 hx, at_left] at hk
  change (∑ b, H x j b * grad m T.param x b) = 0 at hk
  simp only [corner, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_right_comm _ (raised m H x _ j), ← Finset.sum_mul, he]
  simp only [mul_assoc, ← Finset.mul_sum, raise_pair M hy, hk, mul_zero]

theorem kill_sum (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u : Vec5} (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    Kills u (fun i j => corner m T.param H x i j +
      pderiv5 i T.param x * raisedDiv m H x j + motion m H Z x i j) :=
  ((a.kill_corner hν hν1 d hv hx hu).add
    (Kills.normal (T.tangent_zero hν hν1 hx hu) (raisedDiv m H x))).add
    (a.kill_motion hν hν1 d hv hx hu)

theorem ric_face (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0)
    (hw : fderiv ℝ (RingOptics.level ν) x v = 0) :
    test (ric m (symbol m T.param H)) u v x =
      -bilinForm5 (lie H Z x) u v - 2 * bilinForm5 (H x) u v := by
  have hy := T.contains hx
  have M := d.seed.patch
  let R : Matrix I I ℝ := of fun i j => -lieDerivMetric5 Z H x i j - 2 * H x i j -
    Hess m T.param x i j * tr m H x
  have he : bilinForm5 R u v =
      -bilinForm5 (lie H Z x) u v - 2 * bilinForm5 (H x) u v := by
    have ht := d.hess_face hν hν1 hx hu v
    rw [T.tangent_zero hν hν1 hx hw, mul_zero] at ht
    have ha : bilinForm5 R u v =
        -bilinForm5 (lie H Z x) u v - 2 * bilinForm5 (H x) u v -
        tr m H x * bilinForm5 (of (Hess m T.param x)) u v := by
      simp only [R, lie, bilinForm5, of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [ha, ht, mul_zero, sub_zero]
  rw [← he]
  apply Kills.split (a.kill_sum hν hν1 d hv hx hu) ((a.kill_sum hν hν1 d hv hx hw).sub
    (Kills.normal (T.tangent_zero hν hν1 hx hw) (fun i => pderiv5 i (tr m H) x)))
  intro i j
  rw [ric, of_apply, Finset.sum_sub_distrib, div_symbol M hy T.param_smooth a.smooth,
    trace_slot M hy T.param_smooth a.smooth (fun _ hy => a.symmetric M hy),
    d.div_normal hν hν1 hx]
  dsimp only [R, of_apply]
  rw [← lie_drift M hy (a.symmetric M hy) Z i j]
  simp only [MyersPerryRigidity.Palatini.drift, d.grad_face hν hν1 hx]
  ring

theorem recursion (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (hv : ∀ y ∈ T.region, ∀ i j, ricci5 m y i j = 0)
    (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0)
    (hw : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 (lie H Z x) u v = -((k : ℝ) + 1) * bilinForm5 (H x) u v := by
  have he : test (middle m T.param H) u v x =
      test (contract T.param (changeConn m H)) u v x +
      test (ric m (symbol m T.param H)) u v x := by
    simp only [test, middle, bilinForm5, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [a.middle_face hν hν1 d hv hx hu hw, a.contract_face hν hν1 d hv hx hu hw,
    a.ric_face hν hν1 d hv hx hu hw] at he
  linarith only [he]

end Factor

private def tSpatialSphere : Set Vec5 := Metric.sphere 0 1 ∩ {u | u 0 = 0}

private theorem compact_tSpatial : IsCompact tSpatialSphere :=
  (isCompact_sphere _ _).inter_right (isClosed_eq (proj5CLM 0).continuous continuous_const)

private def tEvalQ (H : Sym2Field5) (p : Vec5 × Vec5) : ℝ := bilinForm5 (H p.1) p.2 p.2

private theorem continuous_tEval {A : Sym2Field5} {W : Set Vec5} (h : Smooth2 W A)
    (hi : tHorizon ν ⊆ W) : ContinuousOn (tEvalQ A) (tLevel ν 1 ×ˢ tSpatialSphere) := by
  have he (i : I) : Continuous (fun p : Vec5 × Vec5 => p.2 i) :=
    (proj5CLM i).continuous.comp continuous_snd
  have hg (i j : I) : ContinuousOn (fun p : Vec5 × Vec5 => A p.1 i j)
      (tLevel ν 1 ×ˢ tSpatialSphere) :=
    (h i j).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hi hp.1.2)
  unfold tEvalQ bilinForm5
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hg i j).mul (he i).continuousOn).mul (he j).continuousOn

theorem tSpatial_bound (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    {W : Set Vec5} (hi : tHorizon ν ⊆ W) (hs : Smooth2 W H) (ht : TimeInvariant W H) :
    ∃ C : ℝ, ∀ x ∈ tHorizon ν, ∀ u : Vec5, u 0 = 0 →
      |bilinForm5 (H x) u u| ≤ C * bilinForm5 ((g ∘ coords) x) u u := by
  let m₀ := g ∘ coords
  have hp (p : Vec5 × Vec5) (hx : p ∈ tLevel ν 1 ×ˢ tSpatialSphere) : 0 < tEvalQ m₀ p := by
    have ha : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hx.2.1
    have hb : p.2 ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    exact h.spatial _ (RingOptics.covers hν hν1 h hx.1.2).1 (coords p.2) hx.2.2
      (fun he => hb (coords.injective (he.trans (map_zero _).symm)))
  have hc := (continuous_tEval hs hi).div
    (continuous_tEval (RingOptics.region_patch h).hg (fun _ hy => RingOptics.covers hν hν1 h hy))
    (fun p hx => (hp p hx).ne')
  obtain ⟨C, hC⟩ := ((compact_tLevel hν zero_lt_one (one_lt_inv hν hν1)).prod
    compact_tSpatial).exists_bound_of_continuousOn hc
  have hu {y : Vec5} (hy : y ∈ tHorizon ν) {v : Vec5} (hv : v ∈ tSpatialSphere) :
      |bilinForm5 (H y) v v| ≤ C * bilinForm5 (m₀ y) v v := by
    have hz0 : (zeroTime y, v) ∈ tLevel ν 1 ×ˢ tSpatialSphere :=
      ⟨⟨time_zero y, (zero_tLevel ν _).trans hy⟩, hv⟩
    have hz := hC _ hz0
    rw [Real.norm_eq_abs, Pi.div_apply, abs_div, abs_of_pos (hp _ hz0), div_le_iff₀ (hp _ hz0)] at hz
    simpa only [tEvalQ, m₀, zeroTime, ht y (hi hy),
      RingOptics.invariant_metric h (RingOptics.covers hν hν1 h hy)] using hz
  refine ⟨C, fun y hy u h₀ => ?_⟩
  by_cases hz : u = 0
  · simp [hz, bilinForm5]
  let v := ‖u‖⁻¹ • u
  have hv : v ∈ tSpatialSphere := by
    refine ⟨?_, ?_⟩
    · simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    · simp [v, h₀]
  have he : u = ‖u‖ • v := by
    rw [show v = ‖u‖⁻¹ • u from rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  have ha := mul_le_mul_of_nonneg_left (hu hy hv) (mul_self_nonneg ‖u‖)
  have eq (A : Matrix I I ℝ) : bilinForm5 A u u = ‖u‖ * (‖u‖ * bilinForm5 A v v) := by
    rw [← bilinForm5_smul_right, ← bilinForm5_smul_left, ← he]
  rw [eq (H y), eq ((g ∘ coords) y), abs_mul, abs_mul, abs_of_nonneg (norm_nonneg u)]
  change _ ≤ C * (‖u‖ * (‖u‖ * bilinForm5 (m₀ y) v v))
  linarith only [ha]

theorem tTangent_congr (m : Sym2Field5) (hν : 0 < ν) (hν1 : ν < 1)
    {X Y : VecField5} (hx : x ∈ tHorizon ν)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (he : EqOn X Y (tHorizon ν))
    {u v : Vec5} (hu : fderiv ℝ (RingOptics.level ν) x u = 0)
    (hv : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 (lie m X x) u v = bilinForm5 (lie m Y x) u v := by
  rw [lie_apply, lie_apply, MyersPerryRigidity.Flow.contract m hX,
    MyersPerryRigidity.Flow.contract m hY, he hx,
    congr_tTangent hν hν1 hx hX hY he hu, congr_tTangent hν hν1 hx hX hY he hv]

theorem Adapted.preserves {T : tAffine ν (g ∘ coords) U N} (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) : tTangential ν (g ∘ coords) (tLift ν Z) := by
  intro p hp u v hu hv
  have hc := regular (RingOptics.domain_open ν) (tHorizon_mem hν hν1 hp)
    (d.seed.field.smooth_lift hν hν1)
  rw [← lie_apply, tTangent_congr _ hν hν1 hp hc (d.seed.at_face hp)
    (d.seed.field.agrees hν hν1) hu hv]
  exact d.initial hν hν1 hp u v

namespace Factor
variable {T : tAffine ν (g ∘ coords) U N} {k : ℕ}

theorem bound (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (h : StationaryVacuum ν g U) :
    ∃ C : ℝ, ∀ x ∈ tHorizon ν, ∀ u, fderiv ℝ (RingOptics.level ν) x u = 0 →
      |bilinForm5 (H x) u u| ≤ C * bilinForm5 ((g ∘ coords) x) u u := by
  have ht : TimeInvariant T.region (g ∘ coords) :=
    h.timeInvariant (T.inside.trans inter_subset_left)
  obtain ⟨C, hC⟩ := tSpatial_bound hν hν1 h T.contains a.smooth (a.stationary d ht)
  refine ⟨C, fun y hy u hu => ?_⟩
  let c := u 0 / Z y 0
  have hs : (u - c • Z y) 0 = 0 := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (d.seed.pos _ hy).ne', sub_self]
  have hv : ∀ z ∈ T.region, ∀ i j, ricci5 (g ∘ coords) z i j = 0 :=
    fun _ hz => h.toIK.ricci_zero _ (T.inside hz).1
  have cancel (A : Matrix I I ℝ) (ha : A.IsSymm) (hb : bilinForm5 A (Z y) u = 0)
      (hc : bilinForm5 A (Z y) (Z y) = 0) :
      bilinForm5 A (u - c • Z y) (u - c • Z y) = bilinForm5 A u u := by
    rw [sub_left, sub_right, sub_right, bilinForm5_smul_left, bilinForm5_smul_left,
      bilinForm5_smul_right, bilinForm5_smul_right, bilinForm5_symm ha u (Z y), hb, hc]
    ring
  have hi := hC _ hy _ hs
  rw [cancel _ (a.symmetric d.seed.patch (T.contains hy))
      (a.kernel hν hν1 d hv hy u) (a.kernel hν hν1 d hv hy _),
    cancel _ (d.seed.patch.hs _ (T.contains hy)) ((d.seed.tangent_iff hy _).mp hu)
      ((d.seed.tangent_iff hy _).mp (d.seed.tangent _ hy))] at hi
  exact hi

theorem diagonal (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (h : StationaryVacuum ν g U)
    (hx : x ∈ tHorizon ν) {u : Vec5} (hu : fderiv ℝ (RingOptics.level ν) x u = 0) :
    bilinForm5 (H x) u u = 0 := by
  let V₀ := tAction ν Z
  let w := fun t => fderiv ℝ (V₀ t) x u
  let f := fun t => bilinForm5 (H (V₀ t x)) (w t) (w t)
  have hv : ∀ y ∈ T.region, ∀ i j, ricci5 (g ∘ coords) y i j = 0 :=
    fun _ hy => h.toIK.ricci_zero _ (T.inside hy).1
  have D := d.seed.field
  have hr := tHorizon_mem hν hν1 hx
  have hm (t : ℝ) : V₀ t x ∈ tHorizon ν := D.horizon_mem hν hν1 t hx
  have ht (t : ℝ) : fderiv ℝ (RingOptics.level ν) (V₀ t x) (w t) = 0 :=
    (D.level_action_deriv hν hν1 t hr u).trans hu
  have hd (t : ℝ) : HasDerivAt f (-((k : ℝ) + 1) * f t) t := by
    have he := MyersPerryRigidity.Tube.Affine.tensor_rate (D.complete hν hν1)
      T.open_region a.smooth hr t (T.contains (hm t)) u u
    refine he.congr_deriv ?_
    have hc := regular (RingOptics.domain_open ν) (tHorizon_mem hν hν1 (hm t))
      (D.smooth_lift hν hν1)
    rw [tTangent_congr H hν hν1 (hm t) hc (d.seed.at_face (hm t))
      (D.agrees hν hν1) (ht t) (ht t)]
    exact a.recursion hν hν1 d hv (hm t) (ht t) (ht t)
  obtain ⟨C, hC⟩ := a.bound hν hν1 d h
  have hb (t : ℝ) : |f t| ≤ C * bilinForm5 ((g ∘ coords) x) u u := by
    have he := hC _ (hm t) _ (ht t)
    rw [D.pair hν hν1 h (d.preserves hν hν1) t hx hu hu] at he
    exact he
  have hs := MyersPerryRigidity.Tube.Affine.damped (by positivity) hd hb
  have hi : fderiv ℝ (tAction ν Z 0) x = ContinuousLinearMap.id ℝ Vec5 :=
    ((D.complete hν hν1).variational hr 0).1
  simpa only [f, w, V₀, (D.complete hν hν1).initial x hr, hi,
    ContinuousLinearMap.id_apply] using hs

theorem tangent_pair (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (h : StationaryVacuum ν g U)
    (hx : x ∈ tHorizon ν) {u v : Vec5}
    (hu : fderiv ℝ (RingOptics.level ν) x u = 0)
    (hw : fderiv ℝ (RingOptics.level ν) x v = 0) :
    bilinForm5 (H x) u v = 0 := by
  have he := a.diagonal hν hν1 d h hx (u := u + v) (by rw [map_add, hu, hw, zero_add])
  rw [bilinForm5_add_left, bilinForm5_add_right, bilinForm5_add_right,
    a.diagonal hν hν1 d h hx hu, a.diagonal hν hν1 d h hx hw,
    bilinForm5_symm (a.symmetric d.seed.patch (T.contains hx)) v u] at he
  linarith only [he]

theorem face (a : T.Factor Z (k + 1) H) (hν : 0 < ν) (hν1 : ν < 1)
    (d : T.Adapted Z) (h : StationaryVacuum ν g U)
    (hx : x ∈ tHorizon ν) (u v : Vec5) : bilinForm5 (H x) u v = 0 := by
  have hy := T.contains hx
  obtain ⟨b, X₀, hX, hu⟩ := T.split hν hν1 hy u
  obtain ⟨c, Y₀, hY, hw⟩ := T.split hν hν1 hy v
  rw [hu, bilinForm5_add_left, bilinForm5_smul_left, a.cross hν hν1 d hy, mul_zero, zero_add,
    hw, bilinForm5_add_right, bilinForm5_smul_right,
    bilinForm5_symm (a.symmetric d.seed.patch hy) (X₀ x) (T.L x), a.cross hν hν1 d hy,
    a.tangent_pair hν hν1 d h hx (hX.tangent _ hx) (hY.tangent _ hx), mul_zero, zero_add]

end Factor

theorem Adapted.arbitrary_order {T : tAffine ν (g ∘ coords) U N}
    (hν : 0 < ν) (hν1 : ν < 1) (d : T.Adapted Z) (h : StationaryVacuum ν g U) (k : ℕ) :
    ∃ H, T.Factor Z (k + 1) H := by
  induction k with
  | zero => exact d.order_zero.increase d.seed.patch (fun _ hp => d.initial hν hν1 hp)
  | succ k ih =>
    obtain ⟨H, a⟩ := ih
    exact a.increase d.seed.patch (fun _ hx => a.face hν hν1 d h hx)

theorem tNormalJets {T : tAffine ν (g ∘ coords) U N}
    (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U) (d : T.Adapted Z) (i j : I) :
    AmbientFlat5 T.region (tHorizon ν) (fun y => lieDerivMetric5 Z (g ∘ coords) y i j) := by
  refine ⟨d.order_zero.smooth i j, fun y hy l => ?_⟩
  obtain ⟨H, a⟩ := d.arbitrary_order hν hν1 h l.length
  exact a.vanish hy i j l (Nat.lt_succ_self _)

end tAffine
end HorizonJets

section CollarPropagation
open MyersPerryRigidity.Crossing
variable {ν : ℝ} {g : MetricField} {U : Set E} {m : Sym2Field5} {N Z L : VecField5}
  {A : Sym2Field5} {x : Vec5}

namespace tAffine
variable (T : tAffine ν m U N)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A₁ B₁ : Vec5 → Y} {F : Vec5 × Y → Y} {a : ℝ}

theorem invariant_crossing (hF : Coeff F T.region) :
    MyersPerryRigidity.Flow.Invariant (system T.L F) (T.region ×ˢ univ) := by
  refine ⟨⟨T.open_region.prod isOpen_univ,
    (T.smooth.comp contDiffOn_fst (fun _ hz => hz.1)).prodMk hF.smooth⟩,
    fun s _ hz => ⟨T.stable s hz.1, mem_univ _⟩, ?_⟩
  intro z hz t
  simp only [system, MyersPerryRigidity.Flow.shiftPhase,
    T.stationary _ hz.1 t, hF.stable _ hz.1 t]

theorem orbit {b : ℝ} (hb : b ≤ T.width) {p : Vec5} (hp : p ∈ tHorizon ν) :
    MyersPerryRigidity.Flow.solution T.L T.region (fun s => T.chart (s, p)) (Ioo (-b) b) :=
  fun s hs => ⟨T.travels p hp s (T.sub_interval hb hs), T.coordinates ⟨T.sub_interval hb hs, hp⟩⟩

theorem zero_data (hν : 0 < ν) (hν1 : ν < 1) [CompleteSpace Y] (hF : Coeff F T.region) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T.width ∧ ∃ A₀ : Vec5 → Y, Data A₀ (T.part a) ∧
      MyersPerryRigidity.Crossing.solves T.L F A₀ (T.part a) ∧ ∀ p ∈ tHorizon ν, A₀ p = 0 := by
  have hk := (compact_tLevel hν zero_lt_one (one_lt_inv hν hν1)).prod
    (isCompact_singleton (x := (0 : Y)))
  have hi : tLevel ν 1 ×ˢ ({0} : Set Y) ⊆ T.region ×ˢ (univ : Set Y) :=
    fun _ hy => ⟨T.contains hy.1.2, mem_univ _⟩
  obtain ⟨b, W, hb, _, hw, ⟨D⟩⟩ := (T.invariant_crossing hF).near hk hi
  let a := min b T.width
  have ha : 0 < a := lt_min hb T.pos
  have hin : a ≤ T.width := min_le_right _ _
  have ht : Ioo (-a) a ⊆ Ioo (-b) b :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have h₀ : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have hm {p : Vec5} (hp : p ∈ tHorizon ν) : (p, (0 : Y)) ∈ MyersPerryRigidity.Flow.resetPhase ⁻¹' W :=
    hw ⟨⟨time_zero _, (zero_tLevel ν p).trans hp⟩, rfl⟩
  let A₀ := fun y => (D.flow (T.param y) (T.foot y, (0 : Y))).2
  have hA : ContDiffOn ℝ ∞ A₀ (T.part a) :=
    (D.smooth.comp (((T.param_smooth.mono (fun _ h => h.1)).prodMk
      ((T.foot_smooth.mono (fun _ h => h.1)).prodMk contDiffOn_const)) :
        ContDiffOn ℝ ∞ (fun y => (T.param y, T.foot y, (0 : Y))) (T.part a))
      (fun _ hy => ⟨ht (abs_lt.mp hy.2), hm (T.base hy.1)⟩)).snd
  have he {p : Vec5} (hp : p ∈ tHorizon ν) {s : ℝ} (hs : s ∈ Ioo (-a) a) :
      A₀ (T.chart (s, p)) = (D.flow s (p, (0 : Y))).2 := by
    simp only [A₀, tSignedTube.param, tSignedTube.foot, T.left
      (show (s, p) ∈ Ioo (-T.width) T.width ×ˢ tHorizon ν from ⟨T.sub_interval hin hs, hp⟩)]
  refine ⟨a, ha, hin, A₀, ⟨hA, ?_⟩, ?_, ?_⟩
  · intro y hy t
    unfold A₀
    rw [T.time_param hy.1, T.time_foot hy.1,
      show (translate t (T.foot y), (0 : Y)) =
        MyersPerryRigidity.Flow.shiftPhase t (T.foot y, (0 : Y)) from rfl, D.equivariant]
    rfl
  · intro y hy
    have hp := T.base hy.1
    have hs := abs_lt.mp hy.2
    have H₀ : MyersPerryRigidity.Flow.System T.L T.region := ⟨T.open_region, T.smooth⟩
    have h₁ := H₀.unique h₀ (MyersPerryRigidity.Crossing.base_solution (X := T.L) (F := F)
      (fun s ht' => D.ode _ (hm hp) s (ht ht'))) (T.orbit hin hp)
      (by rw [D.initial _ (hm hp), T.zero _ hp]) hs
    change (D.flow (T.param y) (T.foot y, (0 : Y))).1 = T.chart (T.param y, T.foot y) at h₁
    rw [T.recover_point hy.1] at h₁
    have hd : DifferentiableAt ℝ A₀ (T.chart (T.param y, T.foot y)) := by
      rw [T.recover_point hy.1]
      exact (hA.contDiffAt ((T.open_part a).mem_nhds hy)).differentiableAt (by simp)
    have h₂ := hd.hasFDerivAt.comp_hasDerivAt (T.param y) (T.travels _ hp _ (T.valid hy.1))
    have h₃ := (ContinuousLinearMap.snd ℝ Vec5 Y).hasFDerivAt.comp_hasDerivAt _
      (D.ode _ (hm hp) _ (ht hs)).1
    have hc : A₀ ∘ (fun s => T.chart (s, T.foot y)) =ᶠ[𝓝 (T.param y)]
        fun t => (D.flow t (T.foot y, (0 : Y))).2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht'
      exact he hp ht'
    have hh := h₂.unique (h₃.congr_of_eventuallyEq hc)
    rw [T.recover_point hy.1] at hh
    refine hh.trans (congrArg F ?_)
    exact Prod.ext h₁ rfl
  · intro y hy
    have hh := he hy h₀
    rw [T.zero _ hy, D.initial _ (hm hy)] at hh
    exact hh

theorem graph_solution (ha : 0 < a) (hi : a ≤ T.width)
    (hA : Data A₁ (T.part a)) (hs : MyersPerryRigidity.Crossing.solves T.L F A₁ (T.part a))
    (hx : x ∈ tHorizon ν) :
    MyersPerryRigidity.Flow.solution (system T.L F) (T.region ×ˢ univ)
      (fun t => (T.chart (t, x), A₁ (T.chart (t, x)))) (Ioo (-a) a) := by
  intro t ht
  have hy := (T.totSignedTube.cut ha hi).coordinates
    (show (t, x) ∈ Ioo (-a) a ×ˢ tHorizon ν from ⟨ht, hx⟩)
  change T.chart (t, x) ∈ T.part a at hy
  have hd := regular (T.open_part a) hy hA.smooth
  have hc := T.travels _ hx t (T.sub_interval hi ht)
  have he := hd.hasFDerivAt.comp_hasDerivAt t hc
  exact ⟨hc.prodMk (he.congr_deriv (hs _ hy)), hy.1, mem_univ _⟩

theorem same_solution (ha : 0 < a) (hi : a ≤ T.width) (hf : Coeff F T.region)
    (hA : Data A₁ (T.part a)) (hB : Data B₁ (T.part a))
    (hs : MyersPerryRigidity.Crossing.solves T.L F A₁ (T.part a))
    (ht : MyersPerryRigidity.Crossing.solves T.L F B₁ (T.part a))
    (he : EqOn A₁ B₁ (tHorizon ν)) : EqOn A₁ B₁ (T.part a) := by
  intro y hy
  have hp := T.base hy.1
  have h₀ : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have h := (T.invariant_crossing hf).toSystem.unique h₀ (T.graph_solution ha hi hA hs hp)
    (T.graph_solution ha hi hB ht hp) (by rw [T.zero _ hp, he hp]) (abs_lt.mp hy.2)
  simpa only [T.recover_point hy.1] using congrArg Prod.snd h

theorem stationary_gauge (hν : 0 < ν) (hν1 : ν < 1) (d : T.Adapted Z)
    (ht : TimeInvariant T.region m) (hz : stationaryOn Z T.region) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T.width ∧ ∃ A, MyersPerryRigidity.Gauge m (T.part a) Z T.L A ∧
      TimeInvariant (T.part a) A ∧ ∀ p ∈ tHorizon ν, A p = 0 := by
  have hf := coeff_theta d.seed.patch ht (L := T.L) (Z := Z)
    ⟨T.smooth, T.stationary⟩ ⟨d.seed.smooth, hz⟩
  obtain ⟨b, hb, hi, B, hB, hs, he⟩ := T.zero_data hν hν1 hf
  have hflip : EqOn B (MyersPerryRigidity.Crossing.flip B) (tHorizon ν) := by
    intro y hy; funext i j; simp [MyersPerryRigidity.Crossing.flip, he y hy]
  have ho := T.open_part b
  have hskew := T.same_solution hb hi hf hB (data_flip hB) hs (solves_flip ho hB hs) hflip
  have hj : T.part b ⊆ T.region := fun _ hy => hy.1
  refine ⟨b, hb, hi, MyersPerryRigidity.Crossing.form B,
    ⟨ho, d.seed.smooth.mono hj, T.smooth.mono hj, smooth_ij hB, ?_,
      fun _ hy => T.geodesic _ hy.1, fun _ hy => d.transverse_lie hν hν1 hy.1,
      covariant_theta ho hB hs⟩, ?_, ?_⟩
  · intro y hy i j
    exact eq_neg_iff_add_eq_zero.mp (congrFun (congrFun (hskew hy) i) j)
  · intro y hy t
    simp only [MyersPerryRigidity.Crossing.form, hB.stable y hy t]
  · intro y hy
    rw [MyersPerryRigidity.Crossing.form, he y hy]; rfl

end tAffine

theorem tNormal_direction {W : Set Vec5} {s : Scalar}
    (hν : 0 < ν) (hν1 : ν < 1) (hp : Patch m W) (hx : x ∈ W)
    (hs : ContDiffOn ℝ ∞ s W) (hz : ∀ y, RingOptics.level ν y = 1 → s y = 0)
    (hr : RingOptics.level ν x = 1) (Y : Vec5) :
    fderiv ℝ s x Y = RingOptics.rate ν s x * fderiv ℝ (RingOptics.level ν) x Y := by
  rw [evaluate, evaluate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingOptics.proportional hν hν1 hr (diff hp hx hs) hz i, mul_left_comm]
  rfl

theorem tTangent_of_param {W : Set Vec5} {s : Scalar}
    (hν : 0 < ν) (hν1 : ν < 1) (hp : Patch m W) (hx : x ∈ W)
    (hs : ContDiffOn ℝ ∞ s W) (hz : ∀ y, RingOptics.level ν y = 1 → s y = 0)
    (hr : RingOptics.level ν x = 1) (ht : vector m s x 0 ≠ 0)
    {Y : Vec5} (hY : fderiv ℝ s x Y = 0) :
    fderiv ℝ (RingOptics.level ν) x Y = 0 := by
  rw [tNormal_direction hν hν1 hp hx hs hz hr] at hY
  refine (mul_eq_zero.mp hY).resolve_left fun he => ht ?_
  change grad m s x 0 = 0
  simp only [grad, RingOptics.proportional hν hν1 hr (diff hp hx hs) hz, he,
    zero_mul, mul_zero, Finset.sum_const_zero]

theorem tHessian_tangent {W : Set Vec5} {s : Scalar}
    (hν : 0 < ν) (hν1 : ν < 1) (hp : Patch (g ∘ coords) W) (hx : x ∈ W)
    (hr : RingOptics.level ν x = 1) (hc : tHorizon ν ⊆ W) (hW : W ⊆ RingOptics.domain ν)
    (hs : ContDiffOn ℝ ∞ s W) (hz : ∀ y, RingOptics.level ν y = 1 → s y = 0)
    (hg : HorizonFlat ν g) {Y : Vec5} (hy : fderiv ℝ (RingOptics.level ν) x Y = 0) :
    quadForm5 (of (Hess (g ∘ coords) s x)) Y = 0 := by
  have hn : cov (RingOptics.level ν) x ⬝ᵥ coords Y = 0 := by
    rw [dotProduct_comm]
    exact (evaluate _ _ _).symm.trans hy
  have hcov : ∑ i, D i (rho ν) (coords x) * coords Y i = 0 := by
    have hp' (i : I) : cov (RingOptics.level ν) x i = D i (rho ν) (coords x) :=
      congrFun (RingOptics.cov_level ν x) i
    simpa only [dotProduct, hp'] using hn
  have h₀ := hg (coords x) (coords Y) hr hcov
  have hmat : of (Hess (g ∘ coords) (RingOptics.level ν) x) =
      scalarHessian g (rho ν) (coords x) := by
    ext i j; exact hess_level_eq ν g x i j
  rw [← hmat] at h₀
  obtain ⟨w, hw⟩ := RingOptics.normal_remainder hν hν1 hp hx hr hW hs (fun _ h => hc h) hz
  change MyersPerryRigidity.form (of (Hess (g ∘ coords) s x)) (coords Y) (coords Y) = 0
  rw [sub_eq_iff_eq_add.mp hw, MyersPerryRigidity.Ref.form_add, MyersPerryRigidity.Ref.form_add,
    MyersPerryRigidity.Ref.form_pair, MyersPerryRigidity.Ref.form_pair,
    MyersPerryRigidity.Ref.form_scale, hn,
    show MyersPerryRigidity.form (of (Hess (g ∘ coords) (RingOptics.level ν) x))
      (coords Y) (coords Y) = 0 from h₀]
  ring

theorem tFace_of_normalized {W : Set Vec5} {s f : Scalar}
    (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U) (hi : HorizonInput ν g)
    (ho : IsOpen W) (hu : W ⊆ RingOptics.region ν U) (hc : tHorizon ν ⊆ W)
    (hs : ContDiffOn ℝ ∞ s W) (hf : ContDiffOn ℝ ∞ f W)
    (he : EqOn (pair (g ∘ coords) s s) (fun z => s z * f z) W)
    (hz : ∀ y ∈ W, s y = 0 ↔ RingOptics.level ν y = 1)
    (hn : ∀ y ∈ tHorizon ν, let m := g ∘ coords
      vector m s y 0 ≠ 0 ∧ covDerivVec5 m (vector m s) (vector m s) y = vector m s y)
    (hx : x ∈ W) (hx' : s x = 0) : Horizon.onFace (g ∘ coords) s f x := by
  have hp := h.patch ho (hu.trans inter_subset_left)
  have hr := (hz x hx).mp hx'
  have hz' (y : Vec5) (hy : RingOptics.level ν y = 1) : s y = 0 := (hz y (hc hy)).mpr hy
  have ht := (hn x hr).1
  have hd (y : Vec5) (hy : RingOptics.level ν y = 1) : f y = 2 :=
    Horizon.gravity hp (hc hy) hs hf he (hz' y hy) (hn y hy).1 (hn y hy).2
  refine ⟨hd _ hr, ?_, ht, ?_, ?_⟩
  · have he' : fderiv ℝ s x (vector (g ∘ coords) s x) = 0 := by
      simp only [pair_vector, he hx, hx', zero_mul]
    have ht' := tTangent_of_param hν hν1 hp hx hs hz' hr ht he'
    rw [← pair_vector]
    exact RingOptics.min_tangent hν hν1 hr (diff hp hx hf)
      (fun y hy => by rw [hd _ hr, hd _ hy]) ht'
  · intro Y hy hne
    exact h.spatial _ (hu hx).1 (coords Y) hy (by simpa using hne)
  · intro Y hy
    exact tHessian_tangent hν hν1 hp hx hr hc (hu.trans inter_subset_right) hs hz'
      (horizon_flat hν hν1 h hi) (tTangent_of_param hν hν1 hp hx hs hz' hr ht hy)

theorem tNull_collar {V₀ H₀ K : Set Vec5} {s f : Scalar}
    (h : StationaryVacuum ν g U) (hi : V₀ ⊆ coords ⁻¹' U)
    (d : MyersPerryRigidity.Gauge (g ∘ coords) V₀ Z L A) (hv : ∀ t, MapsTo (translate t) V₀ V₀)
    (hz : stationaryOn Z V₀) (hl : stationaryOn L V₀) (ha : TimeInvariant V₀ A)
    (P : NormalRays V₀ H₀ s L) (hh : H₀ ⊆ V₀)
    (hs : ContDiffOn ℝ ∞ s V₀) (hts : TimeInvariant V₀ s) (hs₀ : ∀ y ∈ H₀, s y = 0)
    (hd : ∀ y ∈ V₀, along L s y = 1)
    (hf : ContDiffOn ℝ ∞ f V₀) (he : EqOn (pair (g ∘ coords) s s) (fun y => s y * f y) V₀)
    (hk : IsCompact K) (hne : K.Nonempty) (hkv : K ⊆ V₀)
    (hK : ∃ t : ℝ, 0 < t ∧ ∀ y ∈ strip V₀ s 0 t, y 0 = 0 → y ∈ K)
    (hface : ∀ y ∈ K, s y = 0 → Horizon.onFace (g ∘ coords) s f y)
    (hπ : ∀ i j, AmbientFlat5 V₀ H₀ (fun y => lieDerivMetric5 Z (g ∘ coords) y i j))
    (hA : ∀ y ∈ H₀, A y = 0) :
    ∃ p : ℝ, 0 < p ∧ IsKillingField5 Z (g ∘ coords) (strip V₀ s 0 p) := by
  have M := h.patch d.openSet hi
  have hm := h.timeInvariant hi
  obtain ⟨t, ht, hK⟩ := hK
  obtain ⟨δ, hδ, hu⟩ := Horizon.unbounded M hm hv hk hne hkv hs hts
    hf he hface d.geodesics hl (fun _ hx => hd _ (hkv hx))
  let r := min δ t
  have hr : 0 < r := lt_min hδ ht
  let p := r / 2
  have hp : 0 < p := half_pos hr
  have hpr : p < r := half_lt_self hr
  have hK' : ∀ y ∈ strip V₀ s 0 r, y 0 = 0 → y ∈ K :=
    fun y hy => hK y ⟨hy.1, hy.2.1, hy.2.2.trans_le (min_le_right _ _)⟩
  have hs' := d.auxiliary_flat M P hh hs hs₀ hd hπ hA
  have htf : (Components.ofGauge (g ∘ coords) Z L A).every
      (fun u => AmbientFlat5 V₀ H₀ u ∧ TimeInvariant V₀ u) := by
    obtain ⟨hw, htr⟩ := RingGauge.flatFields h.toIK hi d hh hπ hs'
    obtain ⟨hw', _, ht'⟩ := RingGauge.stationaryFields hm d hz hl ha
    exact ⟨fun i => ⟨hw i, hw' i⟩, fun i => ⟨htr i, ht' i⟩⟩
  refine ⟨p, hp, RingGauge.propagate h.toIK hi hm d hv hz hl ha hs hts hk hkv hpr hK' ?_⟩
  apply hu r p (min_le_left _ _) hp hpr hK'
  apply Components.cut_every htf
  rintro u ⟨hu', htu⟩
  have hu₀ := AmbientFlat5.mul_left d.openSet hh (smooth_outerCut hs p r) hu'
  refine ⟨hu₀.1, ?_, ?_, ?_⟩
  · intro y hy τ
    simp only [MyersPerryRigidity.Multiplier.outerCut, hts y hy.1 τ, htu y hy.1 τ]
  · intro y hy hy'
    filter_upwards [outer_zero M hs hpr (hkv hy) hy'] with z hz
    exact mul_eq_zero_of_left hz _
  · intro n
    obtain ⟨q, hq, hq'⟩ := P.powers M hh d.geodesics hu₀ (n + 3)
    refine ⟨q, hq, fun y hy => ?_⟩
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hq' hy.1

namespace tSignedTube
variable (T : tSignedTube ν)

theorem factor_level (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hu : T.region ⊆ RingOptics.region ν U) (hx : x ∈ tHorizon ν) :
    vector (g ∘ coords) T.param x =
      RingOptics.rate ν T.param x • vector (g ∘ coords) (RingOptics.level ν) x := by
  have M := h.patch T.open_region (hu.trans inter_subset_left)
  have hz : ∀ y, RingOptics.level ν y = 1 → T.param y = 0 := fun _ hy => T.param_zero hy
  ext i
  change grad (g ∘ coords) T.param x i =
    RingOptics.rate ν T.param x * grad (g ∘ coords) (RingOptics.level ν) x i
  simp only [grad, RingOptics.proportional hν hν1 hx (diff M (T.contains hx) T.param_smooth) hz,
    cov, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem null_param (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hu : T.region ⊆ RingOptics.region ν U) (hx : x ∈ tHorizon ν) :
    pair (g ∘ coords) T.param T.param x = 0 := by
  have M := h.patch T.open_region (hu.trans inter_subset_left)
  have hs := T.param_smooth
  have hy := T.contains hx
  have hz : ∀ y, RingOptics.level ν y = 1 → T.param y = 0 := fun _ hy => T.param_zero hy
  rw [← pair_vector, tNormal_direction hν hν1 M hy hs hz hx, T.factor_level hν hν1 h hu hx,
    map_smul, pair_vector]
  rw [show pair (g ∘ coords) (RingOptics.level ν) (RingOptics.level ν) x = 0 from
    RingOptics.null h hx, smul_zero, mul_zero]

theorem divide (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hu : T.region ⊆ RingOptics.region ν U) (hL : ContDiffOn ℝ ∞ L T.region)
    (P : NormalRays T.region (tHorizon ν) T.param L) :
    ∃ f : Scalar, ContDiffOn ℝ ∞ f T.region ∧
      EqOn (pair (g ∘ coords) T.param T.param) (fun y => T.param y * f y) T.region := by
  have M := h.patch T.open_region (hu.trans inter_subset_left)
  have hc := cd_pair M T.param_smooth T.param_smooth
  exact ⟨_, P.smooth_moment 0 (Transport.cd_along M hL hc),
    fun _ hx => P.initial_moment M hL hc (fun _ hy => T.null_param hν hν1 h hu hy) hx⟩

theorem positive_strip (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hi : HorizonInput ν g) (hu : T.region ⊆ RingOptics.region ν U)
    (d : MyersPerryRigidity.Gauge (g ∘ coords) T.region Z L A)
    (hz : stationaryOn Z T.region) (hl : stationaryOn L T.region)
    (ha : TimeInvariant T.region A) (hL : T.travels L)
    (hn : ∀ y ∈ tHorizon ν, let m := g ∘ coords
      vector m T.param y 0 ≠ 0 ∧
      covDerivVec5 m (vector m T.param) (vector m T.param) y = vector m T.param y)
    (hπ : ∀ i j, AmbientFlat5 T.region (tHorizon ν)
      (fun y => lieDerivMetric5 Z (g ∘ coords) y i j))
    (hA : ∀ y ∈ tHorizon ν, A y = 0) :
    ∃ p : ℝ, 0 < p ∧ IsKillingField5 Z (g ∘ coords) (strip T.region T.param 0 p) := by
  obtain ⟨K, hk, hne, hkv, t, ht, hK⟩ := T.compact_part hν hν1
  obtain ⟨P⟩ := NormalRays.of_product T.open_region T.param_smooth
    (fun _ hx => abs_lt.mpr (T.valid hx)) T.foot_smooth (fun _ hx => T.base hx)
    T.smooth_chart T.coordinates T.zero (fun _ hx => T.recover_point hx) hL
  obtain ⟨f, hf, he⟩ := T.divide hν hν1 h hu d.geodesics P
  refine tNull_collar h (hu.trans inter_subset_left) d T.stable hz hl ha P T.contains
    T.param_smooth (fun _ hx => T.time_param hx) (fun _ hx => T.param_zero hx)
    (fun _ hx => T.unit_speed hL hx) hf he hk hne hkv ⟨t, ht, ?_⟩ ?_ hπ hA
  · intro y hy
    exact hK y ⟨hy.1, by rw [abs_of_pos hy.2.1]; exact hy.2.2⟩
  · intro y hy h₀
    exact tFace_of_normalized hν hν1 h hi T.open_region hu T.contains T.param_smooth
      hf he (fun _ hz' => T.face hz') hn (hkv hy) h₀

end tSignedTube

namespace tNormalFlow
variable (T : tNormalFlow ν (g ∘ coords) Z)

theorem gradient (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hu : T.region ⊆ RingOptics.region ν U) (hL : T.travels L) (hx : x ∈ tHorizon ν)
    (hz : ∃ b : ℝ, 0 < b ∧ Z x = b • vector (g ∘ coords) (RingOptics.level ν) x) :
    vector (g ∘ coords) T.param x = Z x := by
  have M := h.patch T.open_region (hu.trans inter_subset_left)
  have hm := T.contains hx
  obtain ⟨b, _, hb⟩ := hz
  have hn := T.pairing _ hx
  rw [hb, bilinForm5_smul_left, recover M hm] at hn
  have hs := hL x hx 0 ⟨neg_lt_zero.mpr T.pos, T.pos⟩
  have he := (T.initial x hx).unique hs
  rw [T.zero _ hx] at he
  have hd : fderiv ℝ T.param x (T.N x) = 1 := by
    rw [he, evaluate]; exact T.unit_speed hL hm
  rw [tNormal_direction hν hν1 M hm T.param_smooth (fun _ hy => T.param_zero hy) hx] at hd
  have hnz : fderiv ℝ (RingOptics.level ν) x (T.N x) ≠ 0 := fun hz' => by
    rw [hz', mul_zero] at hn; exact zero_ne_one hn
  rw [T.factor_level hν hν1 h hu hx, hb, mul_right_cancel₀ hnz (hd.trans hn.symm)]

private theorem tangent_acceleration {W : Set Vec5} {Y : VecField5}
    (hν : 0 < ν) (hν1 : ν < 1) (M : Patch m W) (hc : tHorizon ν ⊆ W)
    (hz : ContDiffOn ℝ ∞ Z W) (hy : ∀ i, ContDiffOn ℝ ∞ (fun y => Y y i) W)
    (he : EqOn Y Z (tHorizon ν)) (hx : x ∈ tHorizon ν)
    (ht : fderiv ℝ (RingOptics.level ν) x (Z x) = 0) :
    covDerivVec5 m Y Y x = covDerivVec5 m Z Z x := by
  have hi (i : I) : fderiv ℝ (fun y => Y y i) x (Z x) =
      fderiv ℝ (fun y => Z y i) x (Z x) := by
    have h₁ := diff M (hc hx) (hy i)
    have h₂ := diff M (hc hx) (smoothComponent5 hz i)
    have hd := RingOptics.min_tangent hν hν1 hx (h₁.sub h₂) (fun y h => by
      simp only [Pi.sub_apply, he hx, he (show y ∈ tHorizon ν from h), sub_self, le_refl]) ht
    rw [fderiv_sub h₁ h₂, _root_.sub_apply] at hd
    exact sub_eq_zero.mp hd
  ext i
  have hd := hi i
  rw [evaluate, evaluate] at hd
  change (∑ j, Y x j * covDerivVec10_5 m Y x j i) =
    (∑ j, Z x j * covDerivVec10_5 m Z x j i)
  simp only [covDerivVec10_5, Coordinate.covariant, he hx, mul_add, Finset.sum_add_distrib, hd]

theorem normalized (hν : 0 < ν) (hν1 : ν < 1) (h : StationaryVacuum ν g U)
    (hu : T.region ⊆ RingOptics.region ν U) (hZ : ContDiffOn ℝ ∞ Z T.region)
    (hL : T.travels L)
    (hz : ∀ y ∈ tHorizon ν, (∃ b : ℝ, 0 < b ∧ Z y = b • tNormal ν (g ∘ coords) y) ∧
      covDerivVec5 (g ∘ coords) Z Z y = Z y) :
    ∀ y ∈ tHorizon ν, let m := g ∘ coords
      vector m T.param y 0 ≠ 0 ∧
      covDerivVec5 m (vector m T.param) (vector m T.param) y = vector m T.param y := by
  intro y hy
  let m := g ∘ coords
  have M := h.patch T.open_region (hu.trans inter_subset_left)
  have he : EqOn (vector m T.param) Z (tHorizon ν) :=
    fun _ hx => T.gradient hν hν1 h hu hL hx (hz _ hx).1
  exact ⟨by rw [he hy]; exact (T.time_pos y hy).ne',
    (tangent_acceleration hν hν1 M T.contains hZ (cd_grad M T.param_smooth) he hy
      (T.tangent y hy)).trans ((hz y hy).2.trans (he hy).symm)⟩

theorem restrict_isometry (hν : 0 < ν) (hν1 : ν < 1) {δ : ℝ} (hδ : 0 < δ)
    (h : StationaryVacuum ν g U) (hu : T.region ⊆ coords ⁻¹' U)
    (hz : ContDiffOn ℝ ∞ Z T.region)
    (hk : ∀ y ∈ T.region, 1 ≤ RingOptics.level ν y → RingOptics.level ν y < 1 + δ →
      ∀ i j, lieDerivMetric5 Z (g ∘ coords) y i j = 0) :
    Nonempty (tHorizonTube ν (g ∘ coords) Z δ) := by
  obtain ⟨a, ha, ha', hi⟩ := T.inside_band hν hν1 hδ
  let T' := T.cut ha ha'
  have hj : T'.region ⊆ T.region := fun _ hx => hx.1
  have hd : MyersPerryRigidity.Flow.Solves Z T'.region T'.flow :=
    ⟨T'.open_region, hz.mono hj, T'.stays, T'.flow_zero, T'.generates⟩
  refine ⟨⟨T', hi, T.covers_part hν hν1 ha, ?_⟩⟩
  intro t y hy hr u v
  exact hd.isometry (h.patch T'.open_region (hj.trans hu)) hy
    (fun s => hk _ (hj (T'.stays s hy)) (T'.nonnegative s hy hr)
      (hi (T'.stays s hy)).2) t u v

end tNormalFlow

/-- Unconditional exterior collar germ around the toroidal null cylinder `{level ν = 1}`:
constructs a stationary Killing field `Z` on `band ν 1 (1 + δ)` extending smoothly to
a two-sided horizon tube whose exterior flow is isometric. -/
theorem exists_tHorizonTube (hν : 0 < ν) (hν1 : ν < 1)
    (h : StationaryVacuum ν g U) (hi : HorizonInput ν g) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < 1 - δ ∧ 1 + δ < ν⁻¹ ∧
      ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ coords ⁻¹' U ∧
      ∃ Z : VecField5,
        ContDiffOn ℝ ∞ Z (ToroidalSweep.band ν (1 - δ) (1 + δ)) ∧
        stationaryOn Z (ToroidalSweep.band ν (1 - δ) (1 + δ)) ∧
        StationaryKilling (g ∘ coords) (ToroidalSweep.band ν 1 (1 + δ)) Z ∧
        Nonempty (tHorizonTube ν (g ∘ coords) Z δ) ∧
        ∀ y ∈ tHorizon ν, (∃ b : ℝ, 0 < b ∧ Z y = b • tNormal ν (g ∘ coords) y) ∧
          covDerivVec5 (g ∘ coords) Z Z y = Z y := by
  let V := tGenerator ν (g ∘ coords)
  let N := transverse (g ∘ coords) V
  have d := tNormalized hν hν1 h hi
  have ht : TimeInvariant (RingOptics.region ν U) (g ∘ coords) :=
    h.timeInvariant inter_subset_left
  obtain ⟨P⟩ := exists_tSpray hν hν1 h d.transverse_smooth (d.transverse_stationary ht)
  obtain ⟨T⟩ := P.affine hν hν1 (fun _ hp => d.outward hp)
  have ha := tAffine.adapted hν hν1 h d T
  have hz := T.extend_stationary hν hν1 d.field
  obtain ⟨a, hp, ha', A, hg, hA, h₀⟩ :=
    T.stationary_gauge hν hν1 ha (ht.restrict T.inside) hz
  have hf := tAffine.tNormalJets hν hν1 h ha
  let D₀ : tNormalFlow ν (g ∘ coords) (T.extend V) := tAffine.toNormalFlow hν hν1 d T
  let D := D₀.cut hp ha'
  have hu_cut : D.region ⊆ T.region := fun _ hx => hx.1
  have hu : D.region ⊆ RingOptics.region ν U := hu_cut.trans T.inside
  have hL : D.travels T.L := fun _ hx _ hs => T.travels _ hx _ (T.sub_interval ha' hs)
  have hn : ∀ y ∈ tHorizon ν,
      (∃ b : ℝ, 0 < b ∧ T.extend V y = b • tNormal ν (g ∘ coords) y) ∧
      covDerivVec5 (g ∘ coords) (T.extend V) (T.extend V) y = T.extend V y :=
    fun _ hx => tAffine.product_normal hν hν1 d hx
  have hπ : ∀ i j, AmbientFlat5 D.region (tHorizon ν)
      (fun y => lieDerivMetric5 (T.extend V) (g ∘ coords) y i j) :=
    fun i j => ⟨(hf i j).1.mono hu_cut, (hf i j).2⟩
  have Hnorm := D.normalized hν hν1 h hu hg.field hL hn
  obtain ⟨p, hp_pos, hk⟩ := D.positive_strip hν hν1 h hi hu hg
    (fun _ hx => hz _ (hu_cut hx)) (fun _ hx => T.stationary _ (hu_cut hx))
    (fun y hy t => hA y hy t) hL Hnorm hπ h₀
  obtain ⟨δ₀, hδ₀, hb₀⟩ := D.covers_part hν hν1 hp_pos
  have hinv : 1 < ν⁻¹ := one_lt_inv₀ hν |>.mpr hν1
  let δ := min δ₀ (min (1 / 2) ((ν⁻¹ - 1) / 2))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by norm_num) (by linarith))
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : 0 < 1 - δ := by
    have : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδu : 1 + δ < ν⁻¹ := by
    have : δ ≤ (ν⁻¹ - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hb : ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ D.part p := by
    intro y hy
    exact hb₀ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub : ToroidalSweep.band ν (1 - δ) (1 + δ) ⊆ D.region := fun _ hx => (hb hx).1
  have he : IsKillingField5 (T.extend V) (g ∘ coords) (ToroidalSweep.band ν 1 (1 + δ)) := by
    intro y hy
    have hy' := hb (show y ∈ ToroidalSweep.band ν (1 - δ) (1 + δ) from
      ⟨(sub_lt_self _ hδ).trans hy.1, hy.2⟩)
    exact hk _ ⟨hy'.1, (D.side hy'.1).mp hy.1, (abs_lt.mp hy'.2).2⟩
  have hsub_ext : ToroidalSweep.band ν 1 (1 + δ) ⊆ ToroidalSweep.band ν (1 - δ) (1 + δ) :=
    fun _ hy => ⟨(sub_lt_self _ hδ).trans hy.1, hy.2⟩
  refine ⟨δ, hδ, hδ1, hδu, (hsub.trans hu).trans inter_subset_left,
    T.extend V, hg.field.mono hsub,
    fun _ hx => hz _ (hu_cut (hsub hx)),
    ⟨(hg.field.mono hsub).mono hsub_ext,
      fun _ hx => hz _ (hu_cut (hsub (hsub_ext hx))), he⟩,
    D.restrict_isometry hν hν1 hδ h (hu.trans inter_subset_left) hg.field ?_, hn⟩
  intro y _ hy hy' i j
  rcases hy.eq_or_lt with h₀' | h₀'
  · exact (hπ i j).2 y h₀'.symm []
  · exact he y ⟨h₀', hy'⟩ i j

end CollarPropagation

end TruthMines.Results.BlackRingRigidity.RingHorizonCollar

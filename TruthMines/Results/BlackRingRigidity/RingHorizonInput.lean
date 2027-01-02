/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingComparisonData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compact horizon comparison in the actual toroidal geometry.  The
comparison controls the normal time component, transverse derivative
of the null norm, and the stationary spacelike component of time. -/

@[expose] public noncomputable section
open Set Filter Topology TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.MyersPerryRigidity.Comparison (Data Full state mat uniform)

structure HorizonInput (ν : ℝ) (g : MetricField) : Prop where
  time_pos : ∀ x, rho ν x=1→0<jetTime ν (state g x 0)
  slope_pos : ∀ x, rho ν x=1→0<rate ν (jetNorm ν) x 0
    (TruthMines.Results.MyersPerryRigidity.Comparison.full g x)
  stationary_pos : ∀ x, rho ν x=1→0<g x 0 0

theorem close_mono {ν ε δ : ℝ} {g g₀ : MetricField}
    (h : ε≤δ) (hc : Close ν g g₀ ε) : Close ν g g₀ δ := by
  intro x hx i j
  have hh := hc x hx i j
  exact ⟨hh.1.trans_le h,fun hz k=>(hh.2.1 hz k).trans_le h,
    fun hz k l=>(hh.2.2 hz k l).trans_le h⟩

theorem normalSlope_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ContDiffOn ℝ ∞ (normalSlope ν) ringRegular := by
  have hρ := contDiffOn_rho hν
  have hξ := contDiffOn_ringXi
  have hη := contDiffOn_ringEta
  have hηn (x : E) (hx : x∈ringRegular) : ringEta x≠0 := by linarith [ringEta_le_neg_one hx]
  have hScale : 0<scaleSq ν := div_pos (by positivity) (sub_pos.mpr hν1)
  have hN (x : E) (hx : x∈ringRegular) : ν*(ringEta x)^2≠0 :=
    mul_ne_zero hν.ne' (pow_ne_zero _ (hηn x hx))
  have hDen (x : E) (hx : x∈ringRegular) : rho ν x*scaleSq ν*F ν (ringXi x)≠0 :=
    mul_ne_zero (mul_ne_zero ((rho_pos_iff hν x).mpr hx).ne' hScale.ne')
      (F_ref_pos hν hν1 hx).ne'
  have hF : ContDiffOn ℝ ∞ (fun x=>F ν (ringXi x)) ringRegular := by
    unfold F
    exact contDiffOn_const.add (contDiffOn_const.mul hξ)
  unfold normalSlope
  exact (((contDiffOn_const.div (contDiffOn_const.mul (hη.pow 2)) hN).pow 2).mul
    ((hξ.sub hη).pow 2)).mul ((hη.pow 2).sub contDiffOn_const) |>.div
    ((hρ.mul contDiffOn_const).mul hF) hDen

theorem ref_horizon_time_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : rho ν x=1) : 0<reference ν x 0 0 := by
  have hr := (rho_pos_iff hν x).mp (by rw [hx]; norm_num)
  have hD := (sq_pos_of_pos (sub_pos.mpr hν1)).trans_le (ring_fx_bounds hν hr).1
  have hN : 0<1-ν^2 := by nlinarith [mul_pos (sub_pos.mpr hν1) (by positivity : 0<1+ν)]
  rw [reference_time_component,eta_horizon hν hx]
  have he : -(1+2*ν*(-1/ν)+ν^2)=1-ν^2 := by field_simp [hν.ne']; ring
  rw [he]
  exact div_pos hN hD

theorem ref_speed_eq {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : rho ν x=1) :
    rate ν (jetNorm ν) x 0
      (TruthMines.Results.MyersPerryRigidity.Comparison.full (reference ν) x) =
      normalSlope ν x := by
  have hr : x∈ringRegular := (rho_pos_iff hν x).mp (by rw [hx]; norm_num)
  have hax : x∈levelDomain ν := ⟨hr,
    (rho_below_axis_iff hν x).mp (by rw [hx]; exact (one_lt_inv₀ hν).mpr hν1)⟩
  rw [rate_eq hν (reference_stationaryVacuum hν hν1) (cd_jetNorm hν) hx.ge]
  have he : (fun y=>jetNorm ν (state (reference ν) y 0))=ᶠ[𝓝 x]
      fun y=>(rho ν y-1)*normalSlope ν y := by
    filter_upwards [ringRegular_open.mem_nhds hr] with y hy
    exact reference_normalNorm hν hν1 hy
  have hρ := ((contDiffOn_rho hν).contDiffAt (ringRegular_open.mem_nhds hr)).differentiableAt (by simp)
  have hS := ((normalSlope_cd hν hν1).contDiffAt (ringRegular_open.mem_nhds hr)).differentiableAt (by simp)
  rw [he.fderiv_eq,fderiv_fun_mul (hρ.sub_const (1:ℝ)) hS]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,hx,sub_self,zero_mul,zero_add,
    fderiv_sub_const]
  have hb : radial ν x=∑ i,radial ν x i • e i := by
    ext i
    simp [e,Pi.single_apply,Finset.sum_apply]
  have hsum : fderiv ℝ (rho ν) x (radial ν x)=∑ i,rhoCov ν x i*radial ν x i := by
    conv_lhs=>rw [hb]
    simp [map_sum,map_smul,rhoCov,D,Coordinate.partialAlong,smul_eq_mul,mul_comm]
  rw [hsum,radial_level hν hax,mul_one]

theorem horizon_margin {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x : E, x 0=0 → rho ν x=1 →
      δ<normalTime ν x ∧ δ<normalSlope ν x ∧ δ<reference ν x 0 0 := by
  let H : Set E := {x | x 0=0 ∧ 1≤rho ν x ∧ rho ν x≤1}
  have hH : IsCompact H := timeZero_shell_compact hν (by norm_num) (by simpa using hν1)
  have hp : ∀ z∈H, ∀ᶠ p : E×ℝ in 𝓝 (z,0), p.2<normalTime ν p.1 ∧
       p.2<normalSlope ν p.1 ∧ p.2<reference ν p.1 0 0 := by
    intro z hz
    have hρ : rho ν z=1 := le_antisymm hz.2.2 hz.2.1
    have hr : z∈ringRegular := (rho_pos_iff hν z).mp (by rw [hρ]; norm_num)
    have ht := ((normalTime_cont hν hν1).continuousAt (ringRegular_open.mem_nhds hr)).comp
      (f:=Prod.fst) (x:=(z,(0:ℝ))) continuous_fst.continuousAt
    have hs := ((normalSlope_cont hν hν1).continuousAt (ringRegular_open.mem_nhds hr)).comp
      (f:=Prod.fst) (x:=(z,(0:ℝ))) continuous_fst.continuousAt
    have hm := ((contDiffOn_reference hν hν1 0 0).continuousOn.continuousAt
      (ringRegular_open.mem_nhds hr)).comp (f:=Prod.fst) (x:=(z,(0:ℝ))) continuous_fst.continuousAt
    exact (continuous_snd.continuousAt.eventually_lt ht (normalTime_horizon_pos hν hν1 hρ)).and
      ((continuous_snd.continuousAt.eventually_lt hs (normalSlope_horizon_pos hν hν1 hρ)).and
        (continuous_snd.continuousAt.eventually_lt hm (ref_horizon_time_pos hν hν1 hρ)))
  obtain ⟨δ,hδ,Hδ⟩ := uniform hH
    (fun z d=>d<normalTime ν z ∧ d<normalSlope ν z ∧ d<reference ν z 0 0) hp
  refine ⟨δ/2,half_pos hδ,fun x hx hρ=>Hδ x ⟨hx,hρ.ge,hρ.le⟩ _ ?_⟩
  rw [Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
  linarith

theorem exists_horizonInput {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ g U, StationaryVacuum ν g U → Close ν g (reference ν) ε →
      HorizonInput ν g := by
  let g₀ := reference ν
  have h₀ := reference_stationaryVacuum hν hν1
  have hb : (0:ℝ)≤1 := by norm_num
  have hbl : ν*1<1 := by simpa using hν1
  have hb₁ : (1:ℝ)≤4/(1+ν)^2 := by
    apply (le_div_iff₀ (by positivity : 0<(1+ν)^2)).mpr
    nlinarith [mul_pos (sub_pos.mpr hν1) (by positivity : 0<3+ν)]
  have hb₂ : (1:ℝ)≤2/(1+ν) := (le_div_iff₀ (by positivity : 0<1+ν)).mpr (by linarith)
  obtain ⟨δ,hδ,hM⟩ := horizon_margin hν hν1
  obtain ⟨a,ha,hA⟩ := uniform_value hν hb hbl hb₁ h₀ (cd_jetTime hν) hδ
  obtain ⟨b,hb',hB⟩ := uniform_rate hν hb hbl hb₁ hb₂ h₀ (cd_jetNorm hν) hδ
  have hcMat : ContDiffOn ℝ ∞ (fun p : Data=>mat p 0 0) (good ν) := by
    simp only [mat,Matrix.of_apply]
    fun_prop
  obtain ⟨c,hc',hC⟩ := uniform_value hν hb hbl hb₁ h₀ hcMat hδ
  refine ⟨min a (min b c),lt_min ha (lt_min hb' hc'),fun g U hg hc=>?_⟩
  have ht0 (x : E) (hx₀ : x 0=0) (hx : rho ν x=1) :
      0<jetTime ν (state g x 0) ∧
      0<rate ν (jetNorm ν) x 0 (TruthMines.Results.MyersPerryRigidity.Comparison.full g x) ∧
      0<g x 0 0 := by
    have hmem : (x,(0:E))∈shell ν 1 := ⟨⟨hx₀,hx.ge,hx.le⟩,by simp⟩
    have hA' := hA g U hg (close_mono (min_le_left _ _) hc) _ _ hmem
    have hB' := hB g U hg (close_mono ((min_le_right _ _).trans (min_le_left _ _)) hc) _ _ hmem
    have hC' := hC g U hg (close_mono ((min_le_right _ _).trans (min_le_right _ _)) hc) _ _ hmem
    obtain ⟨hm₁,hm₂,hm₃⟩ := hM x hx₀ hx
    rw [jetTime_state,jetTime_state,reference_normalTime hν hν1 ((rho_pos_iff hν x).mp (by rw [hx]; norm_num))] at hA'
    rw [ref_speed_eq hν hν1 hx] at hB'
    change |g x 0 0-reference ν x 0 0|<δ at hC'
    exact ⟨by rw [jetTime_state]; linarith [(abs_lt.mp hA').1],by linarith [(abs_lt.mp hB').1],by linarith [(abs_lt.mp hC').1]⟩
  have ht (x : E) (hx : rho ν x=1) :
      0<jetTime ν (state g x 0) ∧
      0<rate ν (jetNorm ν) x 0 (TruthMines.Results.MyersPerryRigidity.Comparison.full g x) ∧
      0<g x 0 0 := by
    let y := shift (-(x 0)) x
    have hy₀ : y 0=0 := by simp [y,shift,e]
    have hy : rho ν y=1 := by simp [y,hx]
    have he : shift (x 0) y=x := by
      ext i
      simp [y,shift,e,add_assoc]
    have hax : y∉ringAxis :=
      (rho_below_axis_iff hν y).mp (by rw [hy]; exact (one_lt_inv₀ hν).mpr hν1)
    obtain ⟨h1,h2,h3⟩ := ht0 y hy₀ hy
    rw [← shift_jetTime hν hg hy.ge (x 0) 0,he] at h1
    rw [← shift_speed hν hg hy.ge hax (x 0),he] at h2
    rw [← hg.stationary (x 0) y (hg.covers y hy.ge),he] at h3
    exact ⟨h1,h2,h3⟩
  exact ⟨fun x hx=>(ht x hx).1,fun x hx=>(ht x hx).2.1,fun x hx=>(ht x hx).2.2⟩

end TruthMines.Results.BlackRingRigidity.RingComparison

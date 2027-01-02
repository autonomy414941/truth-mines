/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingHessianPullback
public import TruthMines.Results.BlackRingRigidity.RingLevelVector
public import TruthMines.Results.MyersPerryRigidity.ComparisonCompact
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The common finite metric-jet space is reused from the spherical
rigidity proof.  Only the level function and its normalized transverse
direction change. Compact comparison applies to the actual toroidal
shell and not to the entire unbounded exterior. -/

@[expose] public noncomputable section
open Set Filter Topology Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.MyersPerryRigidity.Comparison
  (Values Jet Data Full jet djet full state mat gamma uniform smooth_D)

def good (ν : ℝ) : Set Data :=
  {p | p.1.1∈ringRegular ∧ (mat p).det≠0}

theorem good_open (ν : ℝ) : IsOpen (good ν) := by
  have hd : Continuous (fun p : Data=>(mat p).det) := by unfold mat; fun_prop
  exact (ringRegular_open.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_ne_fun hd continuous_const)

def jetNorm (ν : ℝ) (p : Data) :=
  form (mat p)⁻¹ (rhoCov ν p.1.1) (rhoCov ν p.1.1)

def jetTime (ν : ℝ) (p : Data) :=
  form (mat p)⁻¹ (e 0) (rhoCov ν p.1.1)

def jetHess (ν : ℝ) (p : Data) :=
  ∑ i,∑ j, p.1.2 i*p.1.2 j*
    (D i (D j (rho ν)) p.1.1-∑ k,
      TruthMines.Results.MyersPerryRigidity.Comparison.gamma p k i j*D k (rho ν) p.1.1)

theorem cd_inv (ν : ℝ) (i j : I) : ContDiffOn ℝ ∞ (fun p=> (mat p)⁻¹ i j) (good ν) := by
  refine Coordinate.smooth_inv (fun a b=>?_) (fun _ hp=>hp.2) _ _
  simp only [mat,of_apply]
  fun_prop

theorem cd_gamma (ν : ℝ) (a i j : I) :
    ContDiffOn ℝ ∞ (fun p=>TruthMines.Results.MyersPerryRigidity.Comparison.gamma p a i j) (good ν) := by
  unfold TruthMines.Results.MyersPerryRigidity.Comparison.gamma
  refine contDiffOn_const.mul (ContDiffOn.sum fun k _=>(cd_inv ν a k).mul ?_)
  fun_prop

theorem cd_x {ν : ℝ} {f : E→ℝ} (hf : ContDiffOn ℝ ∞ f ringRegular) :
    ContDiffOn ℝ ∞ (fun p : Data=>f p.1.1) (good ν) :=
  hf.comp contDiff_fst.fst.contDiffOn (fun _ hp=>hp.1)

theorem cd_jetNorm {ν : ℝ} (hν : 0<ν) : ContDiffOn ℝ ∞ (jetNorm ν) (good ν) := by
  unfold jetNorm form
  exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
    ((cd_inv ν i j).mul (cd_x (rhoCov_smooth hν i))).mul (cd_x (rhoCov_smooth hν j))

theorem cd_jetTime {ν : ℝ} (hν : 0<ν) : ContDiffOn ℝ ∞ (jetTime ν) (good ν) := by
  unfold jetTime form
  exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
    ((cd_inv ν i j).mul contDiffOn_const).mul (cd_x (rhoCov_smooth hν j))

theorem cd_jetHess {ν : ℝ} (hν : 0<ν) : ContDiffOn ℝ ∞ (jetHess ν) (good ν) := by
  unfold jetHess
  refine ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>ContDiffOn.mul (by fun_prop) ?_
  exact (cd_x (smooth_D ringRegular_open (rhoCov_smooth hν j) i)).sub
    (ContDiffOn.sum fun k _=>(cd_gamma ν k i j).mul (cd_x (rhoCov_smooth hν k)))

theorem jetNorm_state (ν : ℝ) (g : MetricField) (x X : E) :
    jetNorm ν (state g x X)=form (g x)⁻¹ (rhoCov ν x) (rhoCov ν x) := rfl

theorem jetTime_state (ν : ℝ) (g : MetricField) (x X : E) :
    jetTime ν (state g x X)=form (g x)⁻¹ (e 0) (rhoCov ν x) := rfl

theorem jetHess_state (ν : ℝ) (g : MetricField) (x X : E) :
    jetHess ν (state g x X)=form (scalarHessian g (rho ν) x) X X := by
  have hDeq : TruthMines.Results.MyersPerryRigidity.D = D := rfl
  have hm : mat (state g x X) = g x := by ext a b; rfl
  have hΓ (k i j : I) :
      TruthMines.Results.MyersPerryRigidity.Comparison.gamma (state g x X) k i j =
        Coordinate.christoffel D g x k i j := by
    rw [TruthMines.Results.MyersPerryRigidity.Comparison.gamma, hm]
    simp only [state,jet,hDeq,Coordinate.christoffel,Finset.mul_sum]
  simp only [jetHess,form,scalarHessian,hΓ]
  dsimp only [state]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem valid {ν : ℝ} {g : MetricField} {U : Set E}
    (hν : 0<ν) (h : StationaryVacuum ν g U) {x : E} (hx : 1≤rho ν x) (X : E) :
    state g x X∈good ν :=
  ⟨(rho_pos_iff hν x).mp (zero_lt_one.trans_le hx),(h.determinant x (h.covers x hx)).ne⟩

theorem cd_jet {ν : ℝ} {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U) :
    ContDiffOn ℝ ∞ (jet g) U := by
  refine (contDiffOn_pi.mpr fun i=>contDiffOn_pi.mpr fun j=>h.smooth i j).prodMk ?_
  exact contDiffOn_pi.mpr fun k=>contDiffOn_pi.mpr fun i=>contDiffOn_pi.mpr fun j=>
    smooth_D h.domain (h.smooth i j) k

theorem cd_full {ν : ℝ} {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U) :
    ContDiffOn ℝ ∞ (full g) U := by
  refine (cd_jet h).prodMk (contDiffOn_pi.mpr fun l=>ContDiffOn.prodMk ?_ ?_)
  · exact contDiffOn_pi.mpr fun i=>contDiffOn_pi.mpr fun j=>smooth_D h.domain (h.smooth i j) l
  · exact contDiffOn_pi.mpr fun k=>contDiffOn_pi.mpr fun i=>contDiffOn_pi.mpr
      fun j=>smooth_D h.domain (smooth_D h.domain (h.smooth i j) k) l

private theorem diff_sub {ν : ℝ} {g g₀ : MetricField} {U U₀ : Set E}
    (h : StationaryVacuum ν g U) (h₀ : StationaryVacuum ν g₀ U₀)
    {x : E} (hx : x∈U) (hx₀ : x∈U₀) (i j k : I) :
    D k (fun y=>g y i j-g₀ y i j) x =
      D k (fun y=>g y i j) x-D k (fun y=>g₀ y i j) x :=
  Coordinate.partialAlong_sub e
    ((h.smooth i j).contDiffAt (h.domain.mem_nhds hx) |>.differentiableAt (by simp))
    ((h₀.smooth i j).contDiffAt (h₀.domain.mem_nhds hx₀) |>.differentiableAt (by simp)) k

private theorem second_sub {ν : ℝ} {g g₀ : MetricField} {U U₀ : Set E}
    (h : StationaryVacuum ν g U) (h₀ : StationaryVacuum ν g₀ U₀)
    {x : E} (hx : x∈U) (hx₀ : x∈U₀) (i j k l : I) :
    D l (D k (fun y=>g y i j-g₀ y i j)) x =
      D l (D k (fun y=>g y i j)) x-D l (D k (fun y=>g₀ y i j)) x := by
  have he : D k (fun y=>g y i j-g₀ y i j)=ᶠ[𝓝 x]
      fun y=>D k (fun w=>g w i j) y-D k (fun w=>g₀ w i j) y := by
    filter_upwards [h.domain.mem_nhds hx,h₀.domain.mem_nhds hx₀] with y hy hy₀
    exact diff_sub h h₀ hy hy₀ i j k
  exact (Coordinate.partialAlong_congr_nhds e he l).trans
    (Coordinate.partialAlong_sub e
      (((smooth_D h.domain (h.smooth i j) k).contDiffAt
        (h.domain.mem_nhds hx)).differentiableAt (by simp))
      (((smooth_D h₀.domain (h₀.smooth i j) k).contDiffAt
        (h₀.domain.mem_nhds hx₀)).differentiableAt (by simp)) l)

theorem close_jet {ν ε : ℝ} {g g₀ : MetricField} {U U₀ : Set E}
    (h : StationaryVacuum ν g U) (h₀ : StationaryVacuum ν g₀ U₀)
    (he : 0<ε) (hc : Close ν g g₀ ε) {x : E} (hx : 1≤rho ν x)
    (hr : rho ν x≤4/(1+ν)^2) : ‖jet g x-jet g₀ x‖<ε := by
  rw [Prod.norm_def,max_lt_iff]
  constructor
  · refine (pi_norm_lt_iff he).mpr fun i=>(pi_norm_lt_iff he).mpr fun j=>?_
    rw [Real.norm_eq_abs]
    exact (hc x hx i j).1
  · refine (pi_norm_lt_iff he).mpr fun k=>(pi_norm_lt_iff he).mpr fun i=>
      (pi_norm_lt_iff he).mpr fun j=>?_
    have hb := (hc x hx i j).2.1 hr k
    rw [diff_sub h h₀ (h.covers x hx) (h₀.covers x hx)] at hb
    rw [Real.norm_eq_abs]
    exact hb

theorem close_full {ν ε : ℝ} {g g₀ : MetricField} {U U₀ : Set E}
    (h : StationaryVacuum ν g U) (h₀ : StationaryVacuum ν g₀ U₀)
    (he : 0<ε) (hc : Close ν g g₀ ε) {x : E} (hx : 1≤rho ν x)
    (hr : rho ν x≤4/(1+ν)^2) (hr₂ : rho ν x≤2/(1+ν)) :
    ‖full g x-full g₀ x‖<ε := by
  rw [Prod.norm_def,max_lt_iff]
  refine ⟨close_jet h h₀ he hc hx hr,(pi_norm_lt_iff he).mpr fun l=>?_⟩
  rw [Prod.norm_def,max_lt_iff]
  constructor
  · refine (pi_norm_lt_iff he).mpr fun i=>(pi_norm_lt_iff he).mpr fun j=>?_
    have hb := (hc x hx i j).2.1 hr l
    rw [diff_sub h h₀ (h.covers x hx) (h₀.covers x hx)] at hb
    rw [Real.norm_eq_abs]
    exact hb
  · refine (pi_norm_lt_iff he).mpr fun k=>(pi_norm_lt_iff he).mpr fun i=>
      (pi_norm_lt_iff he).mpr fun j=>?_
    have hb := (hc x hx i j).2.2 hr₂ l k
    rw [second_sub h h₀ (h.covers x hx) (h₀.covers x hx)] at hb
    rw [Real.norm_eq_abs]
    exact hb

def shell (ν b : ℝ) :=
  ({x : E | x 0=0 ∧ 1≤rho ν x ∧ rho ν x≤b} : Set E) ×ˢ Metric.closedBall (0:E) 1

theorem compact_shell {ν b : ℝ} (hν : 0<ν) (hb : 0≤b) (hbl : ν*b<1) :
    IsCompact (shell ν b) :=
  (timeZero_shell_compact hν hb hbl).prod (isCompact_closedBall _ _)


theorem shell_levelDomain {ν b : ℝ} (hν : 0<ν) (hbl : ν*b<1) {z : E×E}
    (hz : z∈shell ν b) : z.1∈levelDomain ν := by
  have hx := hz.1.2.1
  have hr : rho ν z.1<ν⁻¹ := by
    rw [inv_eq_one_div]
    exact hz.1.2.2.trans_lt ((lt_div_iff₀ hν).mpr (by simpa [mul_comm] using hbl))
  exact ⟨(rho_pos_iff hν z.1).mp (zero_lt_one.trans_le hx),(rho_below_axis_iff hν z.1).mp hr⟩

theorem derivative_jet {ν : ℝ} {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {x : E} (hx : x∈U) (Y : E) :
    fderiv ℝ (jet g) x Y=∑ k,Y k • djet g x k := by
  have hd := ((cd_jet h).contDiffAt (h.domain.mem_nhds hx)).differentiableAt (by simp)
  have hdir (i : I) : fderiv ℝ (jet g) x (e i)=djet g x i := by
    ext j k l
    · have hf := (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hd.hasFDerivAt.fst j) k).fderiv
      exact (congrArg (fun L=>L (e i)) hf).symm
    · have hf := (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp
        (hasFDerivAt_pi'.mp hd.hasFDerivAt.snd j) k) l).fderiv
      exact (congrArg (fun L=>L (e i)) hf).symm
  have he : ∑ i,Y i • e i=Y := by
    ext j
    simp [e,Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [← he]
  simp only [map_sum,map_smul,hdir]

def rate (ν : ℝ) (f : Data→ℝ) (x X : E) (u : Full) : ℝ :=
  fderiv ℝ f ((x,X),u.1) ((radial ν x,0),∑ i,radial ν x i • u.2 i)

theorem rate_eq {ν : ℝ} {g : MetricField} {U : Set E}
    (hν : 0<ν) (h : StationaryVacuum ν g U) {f : Data→ℝ}
    (hf : ContDiffOn ℝ ∞ f (good ν)) {x : E} (hx : 1≤rho ν x) (X : E) :
    rate ν f x X (full g x)=
      fderiv ℝ (fun y=>f (state g y X)) x (radial ν x) := by
  have hd := ((cd_jet h).contDiffAt (h.domain.mem_nhds (h.covers x hx))).differentiableAt (by simp)
  have hs := ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (𝕜:=ℝ) X x)).prodMk hd.hasFDerivAt
  have hc := ((hf.contDiffAt ((good_open ν).mem_nhds (valid hν h hx X))).differentiableAt (by simp)).hasFDerivAt.comp x hs
  have he := congrArg (fun L=>L (radial ν x)) hc.fderiv
  unfold rate
  simp only [full,← derivative_jet h (h.covers x hx)]
  exact he.symm

private def velocity (v : E×(I→Jet)) : Data := ((v.1,0),∑ i,v.1 i • v.2 i)
private theorem velocity_cont : Continuous velocity := by unfold velocity; fun_prop

theorem rate_cont {ν : ℝ} (hν : 0<ν) {p : (E×E)×Full} {f : Data→ℝ}
    (hf : ContDiffOn ℝ ∞ f (good ν)) (hp : (p.1,p.2.1)∈good ν)
    (hL : p.1.1∈levelDomain ν) :
    ContinuousAt (fun z : (E×E)×Full=>rate ν f z.1.1 z.1.2 z.2) p := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) (good ν) := hf.fderiv_of_isOpen (good_open ν) (by simp)
  have hc : ContinuousAt (fun z : (E×E)×Full=>fderiv ℝ f (z.1,z.2.1)) p :=
    (hd.continuousOn.continuousAt ((good_open ν).mem_nhds hp)).comp
      (f:=fun z : (E×E)×Full=>(z.1,z.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have hn : ContinuousAt (radial ν) p.1.1 :=
    (radial_cd hν).continuousOn.continuousAt ((levelDomain_open ν).mem_nhds hL)
  have hv : ContinuousAt (fun z : (E×E)×Full=>velocity (radial ν z.1.1,z.2.2)) p :=
    velocity_cont.continuousAt.comp ((hn.comp (f:=fun z : (E×E)×Full=>z.1.1)
      continuous_fst.fst.continuousAt).prodMk continuous_snd.snd.continuousAt)
  exact hc.clm_apply hv

private theorem small_error {ν b : ℝ} (hν : 0<ν) (hb : 0≤b) (hbl : ν*b<1)
    {g₀ : MetricField} {U₀ : Set E} (h₀ : StationaryVacuum ν g₀ U₀)
    (f : (E×E)×Full→ℝ)
    (hf : ∀ p, (p.1,p.2.1)∈good ν → p.1.1∈levelDomain ν → ContinuousAt f p)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ z∈shell ν b, ∀ u : Full, ‖u‖<ε →
      |f (z,full g₀ z.1+u)-f (z,full g₀ z.1)|<δ := by
  refine uniform (compact_shell hν hb hbl)
    (fun z u=>|f (z,full g₀ z.1+u)-f (z,full g₀ z.1)|<δ) ?_
  intro z hz
  let p : (E×E)×Full := (z,0)
  have hx : 1≤rho ν z.1 := hz.1.2.1
  have hL := shell_levelDomain hν hbl hz
  have hg : ContinuousAt (fun q : (E×E)×Full=>full g₀ q.1.1) p :=
    ((cd_full h₀).continuousOn.continuousAt (h₀.domain.mem_nhds (h₀.covers _ hx))).comp
      (f:=fun z : (E×E)×Full=>z.1.1) (x:=p) (g:=full g₀) continuous_fst.fst.continuousAt
  have h₁ : ContinuousAt (fun q : (E×E)×Full=>f (q.1,full g₀ q.1.1+q.2)) p := by
    refine ContinuousAt.comp (f:=fun q : (E×E)×Full=>(q.1,full g₀ q.1.1+q.2))
      (hf _ ?_ hL) (continuous_fst.continuousAt.prodMk (hg.add continuous_snd.continuousAt))
    simp only [p,add_zero]
    exact valid hν h₀ hx z.2
  have h₂ : ContinuousAt (fun q : (E×E)×Full=>f (q.1,full g₀ q.1.1)) p :=
    ContinuousAt.comp (f:=fun q : (E×E)×Full=>(q.1,full g₀ q.1.1))
      (hf _ (valid hν h₀ hx z.2) hL) (continuous_fst.continuousAt.prodMk hg)
  exact (h₁.sub h₂).abs.eventually (Iio_mem_nhds (by simp [p,hδ]))

theorem uniform_value {ν b : ℝ} (hν : 0<ν) (hb : 0≤b) (hbl : ν*b<1)
    (hbc : b≤4/(1+ν)^2) {g₀ : MetricField} {U₀ : Set E}
    (h₀ : StationaryVacuum ν g₀ U₀) {f : Data→ℝ} (hf : ContDiffOn ℝ ∞ f (good ν))
    {δ : ℝ} (hδ : 0<δ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ g U, StationaryVacuum ν g U → Close ν g g₀ ε →
      ∀ x X, (x,X)∈shell ν b → |f (state g x X)-f (state g₀ x X)|<δ := by
  obtain ⟨a,ha,hA⟩ := small_error hν hb hbl h₀ (fun p=>f (p.1,p.2.1))
    (fun p hp _=>(hf.continuousOn.continuousAt ((good_open ν).mem_nhds hp)).comp
      (f:=fun z : (E×E)×Full=>(z.1,z.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousAt) hδ
  refine ⟨a,ha,fun g U hg hc x X hx=>?_⟩
  have hd := close_jet hg h₀ ha hc hx.1.2.1 (hx.1.2.2.trans hbc)
  have hu : ‖(jet g x-jet g₀ x,(0:I→Jet))‖<a := by
    rw [Prod.norm_def,max_lt_iff,norm_zero]
    exact ⟨hd,ha⟩
  have h := hA _ hx _ hu
  simpa [full,state,add_sub_cancel] using h

theorem uniform_rate {ν b : ℝ} (hν : 0<ν) (hb : 0≤b) (hbl : ν*b<1)
    (hbc : b≤4/(1+ν)^2) (hb₂ : b≤2/(1+ν)) {g₀ : MetricField} {U₀ : Set E}
    (h₀ : StationaryVacuum ν g₀ U₀) {f : Data→ℝ} (hf : ContDiffOn ℝ ∞ f (good ν))
    {δ : ℝ} (hδ : 0<δ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ g U, StationaryVacuum ν g U → Close ν g g₀ ε →
      ∀ x X, (x,X)∈shell ν b →
        |rate ν f x X (full g x)-rate ν f x X (full g₀ x)|<δ := by
  obtain ⟨a,ha,hA⟩ := small_error hν hb hbl h₀ (fun p=>rate ν f p.1.1 p.1.2 p.2)
    (fun _ hp hl=>rate_cont hν hf hp hl) hδ
  refine ⟨a,ha,fun g U hg hc x X hx=>?_⟩
  have hd := close_full hg h₀ ha hc hx.1.2.1 (hx.1.2.2.trans hbc) (hx.1.2.2.trans hb₂)
  have h := hA _ hx _ hd
  simpa only [add_sub_cancel] using h


private theorem shift_fderiv {f : E→ℝ} {s : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (shift s x)) (he : (f ∘ shift s)=ᶠ[𝓝 x] f) :
    fderiv ℝ f (shift s x)=fderiv ℝ f x := by
  have hs : HasFDerivAt (shift s) (ContinuousLinearMap.id ℝ E) x := by
    simpa [shift] using (hasFDerivAt_id (𝕜:=ℝ) x).add_const (s • e 0)
  simpa using ((hf.hasFDerivAt.comp x hs).congr_of_eventuallyEq he.symm).fderiv.symm

theorem shift_D {U : Set E} {f : E→ℝ} {s : ℝ} {x : E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hi : MapsTo (shift s) U U)
    (he : ∀ y∈U, f (shift s y)=f y) (hx : x∈U) (i : I) :
    D i f (shift s x)=D i f x := by
  have ht : (f ∘ shift s)=ᶠ[𝓝 x] f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he y hy
  unfold D Coordinate.partialAlong
  rw [shift_fderiv ((hf.contDiffAt (ho.mem_nhds (hi hx))).differentiableAt (by simp)) ht]

theorem level_shift_mem (s : ℝ) : MapsTo (shift s) ringRegular ringRegular := by
  intro x hx
  change 0<sigma0 x at hx
  change 0<sigma0 (shift s x)
  simpa using hx

theorem rhoCov_shift {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈ringRegular) (s : ℝ) :
    rhoCov ν (shift s x)=rhoCov ν x := by
  funext i
  exact shift_D ringRegular_open (contDiffOn_rho hν) (level_shift_mem s)
    (fun y _=>rho_shift ν s y) hx i

theorem shift_jet {ν : ℝ} {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    {x : E} (hx : x∈U) (s : ℝ) : jet g (shift s x)=jet g x := by
  apply Prod.ext
  · exact congrArg (fun m : Matrix I I ℝ=>fun i j=>m i j) (h.stationary s x hx)
  · funext k i j
    exact shift_D h.domain (h.smooth i j) (h.invariant s)
      (fun y hy=>congrFun (congrFun (h.stationary s y hy) i) j) hx k

theorem shift_full {ν : ℝ} {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    {x : E} (hx : x∈U) (s : ℝ) : full g (shift s x)=full g x := by
  apply Prod.ext
  · exact shift_jet h hx s
  · funext l
    apply Prod.ext
    · funext i j
      exact shift_D h.domain (h.smooth i j) (h.invariant s)
        (fun y hy=>congrFun (congrFun (h.stationary s y hy) i) j) hx l
    · funext k i j
      exact shift_D h.domain (smooth_D h.domain (h.smooth i j) k) (h.invariant s)
        (fun y hy=>shift_D h.domain (h.smooth i j) (h.invariant s)
          (fun z hz=>congrFun (congrFun (h.stationary s z hz) i) j) hy k) hx l

theorem shift_jetTime {ν : ℝ} (hν : 0<ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {x : E} (hx : 1≤rho ν x) (s : ℝ) (X : E) :
    jetTime ν (state g (shift s x) X)=jetTime ν (state g x X) := by
  have hr := (rho_pos_iff hν x).mp (zero_lt_one.trans_le hx)
  simp [jetTime_state,h.stationary s x (h.covers x hx),rhoCov_shift hν hr s]

theorem shift_jetNorm {ν : ℝ} (hν : 0<ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {x : E} (hx : x∈U) (hr : x∈ringRegular) (s : ℝ) :
    jetNorm ν (state g (shift s x) 0)=jetNorm ν (state g x 0) := by
  simp [jetNorm_state,h.stationary s x hx,rhoCov_shift hν hr s]

theorem shift_speed {ν : ℝ} (hν : 0<ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) {x : E} (hx : 1≤rho ν x) (hAxis : x∉ringAxis) (s : ℝ) :
    rate ν (jetNorm ν) (shift s x) 0 (full g (shift s x))=
      rate ν (jetNorm ν) x 0 (full g x) := by
  have hr := (rho_pos_iff hν x).mp (zero_lt_one.trans_le hx)
  have hL : x∈levelDomain ν := by
    -- The transport direction is used only strictly below the ring axis.
    exact ⟨hr,hAxis⟩
  rw [rate_eq hν h (cd_jetNorm hν) (by rwa [rho_shift] : 1≤rho ν (shift s x)),
    rate_eq hν h (cd_jetNorm hν) hx,radial_shift hν hL s]
  have hf : DifferentiableAt ℝ (fun y=>jetNorm ν (state g y 0)) (shift s x) := by
    have hz : 1≤rho ν (shift s x) := by rwa [rho_shift]
    have hc : ContDiffOn ℝ ∞ (fun y=>state g y 0) U :=
      (contDiffOn_id.prodMk contDiffOn_const).prodMk (cd_jet h)
    exact (ContDiffAt.comp (g := jetNorm ν) (f := fun y => state g y 0) (shift s x)
      ((cd_jetNorm hν).contDiffAt ((good_open ν).mem_nhds (valid hν h hz 0)))
      (hc.contDiffAt (h.domain.mem_nhds (h.covers _ hz)))).differentiableAt (by simp)
  have he : ((fun y=>jetNorm ν (state g y 0)) ∘ shift s)=ᶠ[𝓝 x]
      (fun y=>jetNorm ν (state g y 0)) := by
    filter_upwards [h.domain.mem_nhds (h.covers x hx),ringRegular_open.mem_nhds hr] with y hy hr'
    exact shift_jetNorm hν h hy hr' s
  rw [shift_fderiv hf he]

end TruthMines.Results.BlackRingRigidity.RingComparison

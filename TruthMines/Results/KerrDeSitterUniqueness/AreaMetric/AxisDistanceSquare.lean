module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisGraphFromGeodesic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisInitialRegularity
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisFactorization
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # The actual area distance has a smooth positive quadratic axis factor

The graph inverse has derivative y times a smooth even positive
function. Integrating that derivative from its genuine collapsed
endpoint, without assuming a Taylor expansion for the distance,
gives the exact form s=y² A(y). Consequently the signed square
root of the area parameter is an ordinary smooth coordinate at
the axis. -/
@[expose] public noncomputable section
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem axis_distance_squared_factor {r:ℝ}(r0:0<r)
    {H:Plane→ℝ}(hH:ContDiff ℝ ∞ H)(evenH:∀x y:ℝ,H (x,-y)=H (x,y))
    {X U η:ℝ→ℝ}(xs:ContDiffOn ℝ ∞ X (Ioo (-r) r))(us:ContDiffOn ℝ ∞ U (Ioo (-r) r))
    (xeven:Function.Even X)(uodd:Function.Odd U)(u0:U 0=0)(H0:0<H (X 0,0))
    (ηlim:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0))
    (jet:∀s∈Ioo 0 r,HasDerivAt η (s*H (X s,s)/Real.sqrt (1-U s^2)) s):
    ∃A:ℝ→ℝ,ContDiff ℝ ∞ A∧Function.Even A∧A 0=H (X 0,0)/2∧
      ∃δ:ℝ,0<δ∧δ<r∧∀y∈Ioo 0 δ,η y=y^2*A y := by
  let q:=fun y:ℝ=>H (X y,y)/Real.sqrt (1-U y^2)
  have zero:(0:ℝ)∈Ioo (-r) r:=⟨neg_lt_zero.mpr r0,r0⟩
  have win:Ioo (-r) r∈𝓝 (0:ℝ):=isOpen_Ioo.mem_nhds zero
  have hs:ContDiffAt ℝ ∞ (fun y:ℝ=>H (X y,y)) 0:=
    hH.contDiffAt.comp 0 ((xs.contDiffAt win).prodMk contDiffAt_id)
  have z0:1-U 0^2≠0:=by simp [u0]
  have sr:ContDiffAt ℝ ∞ (fun y:ℝ=>Real.sqrt (1-U y^2)) 0:=
    (contDiffAt_const.sub ((us.contDiffAt win).pow 2)).sqrt z0
  have qs:ContDiffAt ℝ ∞ q 0:=hs.div sr (by simp [u0])
  have qeven:Function.Even q:=by
    intro y
    dsimp [q]
    rw [xeven y,uodd y,neg_sq,evenH]
  have E0:∀ᶠ y in 𝓝 (0:ℝ),|U y|<1/2:=
    (us.contDiffAt win).continuousAt.abs.tendsto.eventually
      (eventually_lt_nhds (by rw [u0,abs_zero];norm_num))
  obtain ⟨R,R0,RB⟩:=Metric.mem_nhds_iff.mp (inter_mem win E0)
  have qreg:ContDiffOn ℝ ∞ q (ball (0:ℝ) R):=by
    intro y hy
    have Y:=RB hy
    have U1:0<1-U y^2:=by
      have T:U y^2<(1/2:ℝ)^2:=by rw [←sq_abs];exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr Y.2
      linarith only [T]
    have W:=isOpen_Ioo.mem_nhds Y.1
    exact ((hH.contDiffAt.comp y ((xs.contDiffAt W).prodMk contDiffAt_id)).div
      ((contDiffAt_const.sub ((us.contDiffAt W).pow 2)).sqrt U1.ne')
      (Real.sqrt_pos.2 U1).ne').contDiffWithinAt
  let b:ContDiffBump (0:ℝ):=⟨R/4,R/2,by positivity,by linarith only [R0]⟩
  let f:=fun y:ℝ=>b y*q y
  have fs:ContDiff ℝ ∞ f:=by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h:y∈tsupport (b:ℝ→ℝ)
    · have Y:y∈ball (0:ℝ) R:=by
        rw [b.tsupport_eq] at h
        exact mem_ball.mpr ((show dist y (0:ℝ)≤R/2 from h).trans_lt (half_lt_self R0))
      exact b.contDiffAt.mul (qreg.contDiffAt (isOpen_ball.mem_nhds Y))
    · have E:(b:ℝ→ℝ)=ᶠ[𝓝 y] 0:=notMem_tsupport_iff_eventuallyEq.mp h
      have A:f=ᶠ[𝓝 y] (fun _:ℝ=>(0:ℝ)):=E.mono fun z hz=>by
        change b z=0 at hz
        simp [f,hz]
      exact contDiffAt_const.congr_of_eventuallyEq A
  let Q:=fun y:ℝ=>(f y+f (-y))/2
  have QS:ContDiff ℝ ∞ Q:=(fs.add (fs.comp contDiff_id.neg)).div_const 2
  have Qeven:Function.Even Q:=by intro y; simp only [Q,neg_neg];ring
  have same(y:ℝ)(hy:|y|≤R/4):Q y=q y:=by
    have b1:b y=1:=b.one_of_mem_closedBall (by change dist y (0:ℝ)≤R/4;simpa [Real.dist_eq] using hy)
    have b2:b (-y)=1:=b.one_of_mem_closedBall (by change dist (-y) (0:ℝ)≤R/4;simpa [Real.dist_eq] using hy)
    simp only [Q,f,b1,b2,one_mul,qeven y]
    ring
  let A:=fun y:ℝ=>transverseFactor 1 (fun z:Plane=>Q z.2) (0,y)
  have AS:ContDiff ℝ ∞ A:=
    (transverseFactor_smooth 1 (QS.comp contDiff_snd)).comp (contDiff_const.prodMk contDiff_id)
  have Aeven:Function.Even A:=fun y=>transverseFactor_even 1
    (G:=fun z:Plane=>Q z.2) (fun _ y=>Qeven y) (0,y)
  have Az:A 0=H (X 0,0)/2:=by
    change transverseFactor 1 (fun z:Plane=>Q z.2) (0,0)=_
    rw [transverseFactor_value_zero]
    norm_num
    rw [same 0 (by rw [abs_zero];positivity)]
    simp [q,u0]
  let P:=fun y:ℝ=>∫t in (0:ℝ)..y,t*Q t
  have cP:Continuous (fun t:ℝ=>t*Q t):=continuous_id.mul QS.continuous
  have Pd(y:ℝ):HasDerivAt P (y*Q y) y:=
    intervalIntegral.integral_hasDerivAt_right (cP.intervalIntegrable 0 y)
      cP.aestronglyMeasurable.stronglyMeasurableAtFilter cP.continuousAt
  have Pval(y:ℝ):P y=y^2*A y:=by
    have E:=intervalIntegral.smul_integral_comp_mul_left (f:=fun z:ℝ=>z*Q z) (c:=y) (a:=(0:ℝ)) (b:=(1:ℝ))
    simp only [mul_zero,mul_one,smul_eq_mul] at E
    calc P y=y*(∫t in (0:ℝ)..1,y*t*Q (y*t)):=E.symm
         _=y*(∫t in (0:ℝ)..1,y*(t*Q (t*y))):=by
           congr 1
           apply intervalIntegral.integral_congr
           intro t _
           change y*t*Q (y*t)=y*(t*Q (t*y))
           rw [mul_comm t y]
           ring
         _=y^2*A y:=by
           rw [intervalIntegral.integral_const_mul]
           have E':A y=∫t in (0:ℝ)..1,t*Q (t*y):=by simp [A,transverseFactor]
           rw [←E']
           ring
  let δ:=min (r/2) (R/8)
  have δ0:0<δ:=lt_min (half_pos r0) (by positivity)
  have δr:δ<r:=(min_le_left _ _).trans_lt (half_lt_self r0)
  have δR:δ<R/4:=(min_le_right _ _).trans_lt (by linarith only [R0])
  have dP(y:ℝ)(hy:y∈Ioo 0 δ):HasDerivAt (fun y=>η y-P y) 0 y:=by
    have S:=same y (by rw [abs_of_pos hy.1];exact hy.2.le.trans δR.le)
    have D:=jet y ⟨hy.1,hy.2.trans δr⟩
    rw [show y*H (X y,y)/Real.sqrt (1-U y^2)=y*q y by dsimp [q];ring,←S] at D
    change HasDerivAt (η-P) 0 y
    simpa only [sub_self] using D.sub (Pd y)
  have lim:Tendsto (fun y=>η y-P y) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have L: Tendsto P (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa only [P,intervalIntegral.integral_same] using
        ((Pd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [sub_zero] using ηlim.sub L
  have E:=slope_bound_from_collapsed_endpoint δ0 (B:=0) le_rfl dP (by simp) lim
  refine ⟨A,AS,Aeven,Az,δ,δ0,δr,?_⟩
  intro y hy
  have ηP:η y=P y:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using E y hy) (abs_nonneg _)))
  exact ηP.trans (Pval y)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

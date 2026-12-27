module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisGraphFromGeodesic
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.LocalRadialBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # A corner endpoint would trap the genuine axis graph on the horizon

The regularized graph is smooth at the axis. A horizon reflection
forces the tangential force to vanish to first order at the corner.
Two elementary mean-value bounds for the actual momentum and graph
show that their maximum longitudinal displacement is zero on a
short interval; thus an interior bridge cannot end at a corner. -/
@[expose] public noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem corner_axis_graph_no_departure {μ edge r:ℝ}(hm:0<μ)(r0:0<r)
    {H:Plane→ℝ}(hH:ContDiff ℝ ∞ H)
    (even:∀x y:ℝ,H (2*edge-x,y)=H (x,y))(h0:0<H (edge,0))
    {X U:ℝ→ℝ}(xs:ContDiffOn ℝ ∞ X (Ioo (-r) r))(us:ContDiffOn ℝ ∞ U (Ioo (-r) r))
    (x0:X 0=edge)(u0:U 0=0)
    (dx:∀y∈Ioo 0 r,HasDerivAt X (graphSlope μ (axisGraphJet X U y)) y)
    (mom:∀y∈Ioo 0 r,HasDerivAt (graphMomentum H X U)
      (y*graphSource μ H (axisGraphJet X U y)) y):
    ∃δ:ℝ,0<δ∧δ<r∧∀y∈Icc 0 δ,X y=edge := by
  let p:Plane:=(edge,0)
  let Q:=fun y:ℝ=>(X y,y)
  let G:=orbitD 0 H
  let B:=‖fderiv ℝ G p‖+1
  let α:=H p/2
  have B0:0<B:=by dsimp [B];positivity
  have α0:0<α:=half_pos h0
  have Gs:ContDiff ℝ ∞ G:=(hH.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have E1:∀ᶠ z in 𝓝 p,‖fderiv ℝ G z‖<B:=
    (Gs.contDiffAt.continuousAt_fderiv (by simp)).norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  have E2:∀ᶠ z in 𝓝 p,α<H z:=
    hH.continuous.continuousAt.tendsto.eventually (eventually_gt_nhds (half_lt_self h0))
  obtain ⟨ρ,ρ0,rb⟩:=Metric.mem_nhds_iff.mp (inter_mem E1 E2)
  have zD(y:ℝ)(hy:(p.1,y)∈ball p ρ):orbitD 0 H (p.1,y)=0:=
    reflected_normal_derivative_zero (hH.differentiable (by simp) _)
      (Eventually.of_forall fun x=>(even x y).symm)
  have hgrad:=reflection_derivative_bound hH ρ0 B0.le zD (fun z hz=>(rb hz).1.le)
  have zero:(0:ℝ)∈Ioo (-r) r:=⟨neg_lt_zero.mpr r0,r0⟩
  have cX:= (xs.contDiffAt (isOpen_Ioo.mem_nhds zero)).continuousAt
  have cU:= (us.contDiffAt (isOpen_Ioo.mem_nhds zero)).continuousAt
  have cQ:ContinuousAt Q 0:=cX.prodMk continuousAt_id
  have q0:Q 0=p:=by simp [Q,p,x0]
  have E3:∀ᶠ y in 𝓝 (0:ℝ),Q y∈ball p ρ:=by
    filter_upwards [cQ.tendsto.eventually (show ball p ρ∈𝓝 (Q 0) by rw [q0];exact isOpen_ball.mem_nhds (mem_ball_self ρ0))] with y hy
    exact hy
  have E4:∀ᶠ y in 𝓝 (0:ℝ),|U y|<1/2:=
    cU.abs.tendsto.eventually (eventually_lt_nhds (by rw [u0,abs_zero];norm_num))
  obtain ⟨ε,ε0,εb⟩:=Metric.mem_nhds_iff.mp (inter_mem E3 E4)
  let A:=2/μ
  let C:=A*B/α
  have A0:0<A:=by dsimp [A];positivity
  have C0:0<C:=by dsimp [C];positivity
  let δ:=min (r/2) (min (ε/2) (1/(2*(A*C+1))))
  have δ0:0<δ:=lt_min (half_pos r0) (lt_min (half_pos ε0) (by positivity))
  have δr:δ<r:=(min_le_left _ _).trans_lt (half_lt_self r0)
  have δε:δ<ε:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ε0)
  have δcap:δ≤1/(2*(A*C+1)):=(min_le_right _ _).trans (min_le_right _ _)
  have δprod:δ*(2*(A*C+1))≤1:=(le_div_iff₀ (by positivity:0<2*(A*C+1))).mp δcap
  have δone:δ<1:=by nlinarith only [δprod,mul_nonneg δ0.le (mul_nonneg A0.le C0.le)]
  have tiny:A*C*δ^2<1:=by
    have L:=mul_lt_mul_of_pos_left δone (mul_pos (mul_pos A0 C0) δ0)
    nlinarith only [δprod,L,δ0]
  let I:=Icc (0:ℝ) δ
  have I_sub:I⊆Ioo (-r) r:=fun y hy=>⟨(neg_lt_zero.mpr r0).trans_le hy.1,hy.2.trans_lt δr⟩
  have cx:ContinuousOn X I:=xs.continuousOn.mono I_sub
  let F:=fun y=>|X y-edge|
  have cF:ContinuousOn F I:=(cx.sub continuousOn_const).abs
  obtain ⟨y₀,hy₀,maxim⟩:=isCompact_Icc.exists_isMaxOn
    (show I.Nonempty from ⟨0,le_rfl,δ0.le⟩) cF
  let M:=F y₀
  have M0:0≤M:=abs_nonneg _
  have nb(y:ℝ)(hy:y∈I):Q y∈ball p ρ∧|U y|<1/2:=εb
    (show y∈ball (0:ℝ) ε by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hy.1];exact hy.2.trans_lt δε)
  have Hlow(y:ℝ)(hy:y∈I):α≤H (Q y):=(rb (nb y hy).1).2.le
  have sqrtlow(y:ℝ)(hy:y∈I):1/2≤Real.sqrt (1-(U y)^2):=by
    have sq:(U y)^2≤(1/2:ℝ)^2:=by
      rw [←sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (nb y hy).2.le
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by nlinarith only [sq])]
    nlinarith only [sq]
  have sqrtpos(y:ℝ)(hy:y∈I):0<Real.sqrt (1-(U y)^2):=
    (show 0<(1/2:ℝ) by norm_num).trans_le (sqrtlow y hy)
  have force(y:ℝ)(hy:y∈I):|graphSource μ H (axisGraphJet X U y)|≤A*B*M:=by
    change |orbitD 0 H (Q y)/(μ*Real.sqrt (1-(U y)^2))|≤_
    rw [abs_div,abs_of_pos (mul_pos hm (sqrtpos y hy))]
    have den:μ/2≤μ*Real.sqrt (1-(U y)^2):=by simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (sqrtlow y hy) hm.le
    have F:|orbitD 0 H (Q y)|≤B*|X y-edge|:=hgrad _ (nb y hy).1
    calc _≤|orbitD 0 H (Q y)|/(μ/2):=
           div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) den
         _≤(B*|X y-edge|)/(μ/2):=div_le_div_of_nonneg_right F (by positivity)
         _≤(B*M)/(μ/2):=div_le_div_of_nonneg_right
           (mul_le_mul_of_nonneg_left (maxim hy) B0.le) (by positivity)
         _=A*B*M:=by dsimp [A];ring
  let P:=graphMomentum H X U
  have Ps:ContDiffOn ℝ ∞ P (Ioo (-r) r):=
    (contDiffOn_id.mul (hH.contDiffOn.comp (xs.prodMk contDiffOn_id)
      (fun _ _=>mem_univ _))).mul us
  have Pc:ContinuousOn P I:=Ps.continuousOn.mono I_sub
  have P0:P 0=0:=by simp [P,graphMomentum]
  have ub(y:ℝ)(hy:y∈I):|U y|≤C*y*M:=by
    rcases eq_or_lt_of_le hy.1 with e|yp
    · rw [←e,u0,abs_zero];simp
    have sub:Icc (0:ℝ) y⊆I:=fun s hs=>⟨hs.1,hs.2.trans hy.2⟩
    obtain ⟨t,ht,E⟩:=exists_deriv_eq_slope P yp (Pc.mono sub)
      (fun t ht=>(Ps.contDiffAt (isOpen_Ioo.mem_nhds (I_sub (sub (Ioo_subset_Icc_self ht))))).differentiableAt (by simp) |>.differentiableWithinAt)
    have tI:=sub (Ioo_subset_Icc_self ht)
    rw [(mom t ⟨ht.1,ht.2.trans_le (hy.2.trans δr.le)⟩).deriv,P0,sub_zero,sub_zero] at E
    have L:|P y/y|≤y*(A*B*M):=by
      rw [←E,abs_mul,abs_of_nonneg ht.1.le]
      exact (mul_le_mul_of_nonneg_left (force t tI) ht.1.le).trans
        (mul_le_mul_of_nonneg_right ht.2.le (mul_nonneg (mul_nonneg A0.le B0.le) M0))
    have E':P y/y=H (Q y)*U y:=by dsimp [P,graphMomentum,Q];field_simp [yp.ne']
    rw [E',abs_mul,abs_of_pos (α0.trans_le (Hlow y hy))] at L
    have R:=mul_le_mul_of_nonneg_right (Hlow y hy) (abs_nonneg (U y))
    have T:α*|U y|≤y*(A*B*M):=R.trans L
    dsimp [C]
    calc |U y|≤(y*(A*B*M))/α:=(le_div_iff₀ α0).mpr (by linarith only [T])
         _=(A*B/α*y*M):=by ring
  have boundX(y:ℝ)(hy:y∈I):|X y-edge|≤A*C*δ^2*M:=by
    rcases eq_or_lt_of_le hy.1 with e|yp
    · rw [←e,x0,sub_self,abs_zero];positivity
    have sub:Icc (0:ℝ) y⊆I:=fun s hs=>⟨hs.1,hs.2.trans hy.2⟩
    obtain ⟨t,ht,E⟩:=exists_deriv_eq_slope X yp (cx.mono sub)
      (fun t ht=>(xs.contDiffAt (isOpen_Ioo.mem_nhds (I_sub (sub (Ioo_subset_Icc_self ht))))).differentiableAt (by simp) |>.differentiableWithinAt)
    have tI:=sub (Ioo_subset_Icc_self ht)
    rw [(dx t ⟨ht.1,ht.2.trans_le (hy.2.trans δr.le)⟩).deriv,x0,sub_zero] at E
    have S:|graphSlope μ (axisGraphJet X U t)|≤A*|U t|:=by
      change |U t/(μ*Real.sqrt (1-(U t)^2))|≤_
      rw [abs_div,abs_of_pos (mul_pos hm (sqrtpos t tI))]
      calc _≤|U t|/(μ/2):=div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
             (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (sqrtlow t tI) hm.le)
           _=A*|U t|:=by dsimp [A];ring
    have Q:|(X y-edge)/y|≤A*(C*δ*M):=by
      rw [←E]
      exact S.trans (mul_le_mul_of_nonneg_left
        ((ub t tI).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tI.2 C0.le) M0)) A0.le)
    rw [abs_div,abs_of_pos yp] at Q
    have L:|X y-edge|≤A*(C*δ*M)*y:=(div_le_iff₀ yp).mp Q
    exact L.trans (by
      calc _≤A*(C*δ*M)*δ:=mul_le_mul_of_nonneg_left hy.2 (by positivity)
           _=A*C*δ^2*M:=by ring)
  have Mbound:M≤A*C*δ^2*M:=boundX y₀ hy₀
  have Mzero:M=0:=by
    by_contra! N
    have P:=mul_lt_mul_of_pos_right tiny (lt_of_le_of_ne M0 (Ne.symm N))
    linarith only [P,Mbound]
  refine ⟨δ,δ0,δr,fun y hy=>?_⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa [Mzero] using boundX y hy) (abs_nonneg _)))

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

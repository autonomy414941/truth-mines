module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AxisSquareRootCoordinate
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.CurvatureEnergy
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.CompactAreaDistance
import Mathlib.Tactic

/-! # A genuine global smooth parametrization of the minimizing meridian

Use s=L sin²(πt/2), whose square roots at the two endpoints are
ordinary smooth signed coordinates. The actual endpoint graphs,
not a prescribed smooth minimizing representative, extend the
path across both axes. Interior unit speed then gives the exact
area length and the positive transverse derivative at each axis. -/
@[expose] public noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)

private theorem right_event_interval {P:ℝ→Prop}(E:∀ᶠ t in 𝓝[>] (0:ℝ),P t):
    ∃ε:ℝ,0<ε∧∀t∈Ioo 0 ε,P t := by
  obtain ⟨N,n0,H⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp E
  obtain ⟨ε,e0,B⟩:=Metric.mem_nhds_iff.mp n0
  exact ⟨ε,e0,fun t ht=>H ⟨B (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1];exact ht.2),ht.1⟩⟩

private theorem left_event_interval {P:ℝ→Prop}(E:∀ᶠ t in 𝓝[<] (1:ℝ),P t):
    ∃ε:ℝ,0<ε∧∀t∈Ioo (1-ε) 1,P t := by
  obtain ⟨N,n0,H⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp E
  obtain ⟨ε,e0,B⟩:=Metric.mem_nhds_iff.mp n0
  refine ⟨ε,e0,fun t ht=>H ⟨B ?_,ht.2⟩⟩
  rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
  linarith only [ht.1]

theorem smooth_area_meridian {μ L:ℝ}(L0:0<L){F:Fields}{γ B₀ B₁:ℝ→Plane}
    {x₀ x₁ u₀ u₁:ℝ}(u0:0<u₀)(u1:0<u₁)
    (B0s:ContDiffAt ℝ ∞ B₀ 0)(B1s:ContDiffAt ℝ ∞ B₁ 0)
    (B0:B₀ 0=(x₀,0))(B1:B₁ 0=(x₁,Real.pi))
    (dB0:HasDerivAt B₀ (0,u₀) 0)(dB1:HasDerivAt B₁ (0,-u₁) 0)
    (first:B₀=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (t^2))
    (last:B₁=ᶠ[𝓝[>] (0:ℝ)] fun t=>γ (L-t^2))
    (regular:∀s∈Ioo 0 L,ContDiffAt ℝ ∞ γ s)
    (unit:∀s∈Ioo 0 L,areaMetric μ F (γ s) (deriv γ s) (deriv γ s)=1)
    (pos:∀s∈Ioo 0 L,0<F.axial (γ s))
    (axis:F.axial (x₀,0)=0∧F.axial (x₁,Real.pi)=0)
    {a b:ℝ}(x0:x₀∈Ioo a b)(x1:x₁∈Ioo a b)
    (image:MapsTo γ (Ioo 0 L) (Ioo a b×ˢIoo 0 Real.pi)):
    ∃β:ℝ→Plane, (∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t)∧
      β 0=(x₀,0)∧β 1=(x₁,Real.pi)∧
      MapsTo β (Icc 0 1) (Ioo a b×ˢIcc 0 Real.pi)∧
      MapsTo β (Ioo 0 1) (Ioo a b×ˢIoo 0 Real.pi)∧
      (∀t∈Icc 0 1,deriv β t≠0)∧
      (deriv β 0).1=0∧0<(deriv β 0).2∧(deriv β 1).1=0∧0<(deriv β 1).2∧
      (∀s∈Ioo 0 L,∃t∈Ioo 0 1,β t=γ s)∧
      (∀t∈Ioo 0 1,β t=γ ((Real.sqrt L*Real.sin ((Real.pi/2)*t))^2))∧
      (∫t in (0:ℝ)..1,areaSpeed μ F (β t) (deriv β t))=L := by
  let c:=Real.pi/2
  let h₀:=fun t:ℝ=>Real.sqrt L*Real.sin (c*t)
  let h₁:=fun t:ℝ=>Real.sqrt L*Real.cos (c*t)
  let g:=fun t:ℝ=>(h₀ t)^2
  have c0:0<c:=half_pos Real.pi_pos
  have r0:0<Real.sqrt L:=Real.sqrt_pos.2 L0
  have h₀s:ContDiff ℝ ∞ h₀:=contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have h₁s:ContDiff ℝ ∞ h₁:=contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have gs:ContDiff ℝ ∞ g:=h₀s.pow 2
  have h₀0:h₀ 0=0:=by simp [h₀]
  have h₁1:h₁ 1=0:=by simp [h₁,c,Real.cos_pi_div_two]
  have g0:g 0=0:=by simp [g,h₀0]
  have g1:g 1=L:=by simp [g,h₀,c,Real.sin_pi_div_two,Real.sq_sqrt L0.le]
  have G(t:ℝ):L-g t=(h₁ t)^2:=by
    dsimp [g,h₀,h₁]
    simp only [mul_pow,Real.sq_sqrt L0.le]
    have E:=congrArg (fun z:ℝ=>L*z) (Real.sin_sq_add_cos_sq (c*t))
    nlinarith only [E]
  have h₀pos(t:ℝ)(ht:t∈Ioo 0 1):0<h₀ t:=
    mul_pos r0 (Real.sin_pos_of_pos_of_lt_pi (mul_pos c0 ht.1) (by
      have P:=mul_lt_mul_of_pos_left ht.2 c0;dsimp [c] at *;linarith only [P,Real.pi_pos]))
  have h₁pos(t:ℝ)(ht:t∈Ioo 0 1):0<h₁ t:=
    mul_pos r0 (Real.cos_pos_of_mem_Ioo ⟨by have P:=mul_pos c0 ht.1;dsimp [c] at *;linarith only [P,Real.pi_pos],
      by have P:=mul_lt_mul_of_pos_left ht.2 c0;dsimp [c] at *;simpa using P⟩)
  have gimg(t:ℝ)(ht:t∈Ioo 0 1):g t∈Ioo 0 L:=
    ⟨sq_pos_of_pos (h₀pos t ht),sub_pos.mp (by rw [G];exact sq_pos_of_pos (h₁pos t ht))⟩
  have dh₀(t:ℝ):HasDerivAt h₀ (Real.sqrt L*(Real.cos (c*t)*c)) t:=by
    have H:=(((hasDerivAt_id t).const_mul c).sin).const_mul (Real.sqrt L)
    simpa only [id_eq,mul_one] using H
  have dh₁(t:ℝ):HasDerivAt h₁ (Real.sqrt L*((-Real.sin (c*t))*c)) t:=by
    have H:=(((hasDerivAt_id t).const_mul c).cos).const_mul (Real.sqrt L)
    simpa only [id_eq,mul_one] using H
  have dg(t:ℝ):HasDerivAt g ((2:ℝ)*h₀ t*(Real.sqrt L*(Real.cos (c*t)*c))) t:=by
    convert (dh₀ t).pow 2 using 1
    simp
  have gp(t:ℝ)(ht:t∈Ioo 0 1):0<deriv g t:=by
    rw [(dg t).deriv]
    have R:0<Real.cos (c*t):=pos_of_mul_pos_right (h₁pos t ht) r0.le
    exact mul_pos (mul_pos (by norm_num) (h₀pos t ht)) (mul_pos r0 (mul_pos R c0))
  have hr₀:Tendsto h₀ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    have T:Tendsto h₀ (𝓝 (0:ℝ)) (𝓝 (h₀ 0)):=h₀s.continuous.continuousAt.tendsto
    rw [h₀0] at T
    refine ⟨T.mono_left nhdsWithin_le_nhds,?_⟩
    have win:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) 1:=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
    exact win.mono h₀pos
  have hr₁:Tendsto h₁ (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    have T:Tendsto h₁ (𝓝 (1:ℝ)) (𝓝 (h₁ 1)):=h₁s.continuous.continuousAt.tendsto
    rw [h₁1] at T
    refine ⟨T.mono_left nhdsWithin_le_nhds,?_⟩
    have win:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1:=
      inter_mem ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin
    exact win.mono h₁pos
  have E₀:∀ᶠ t in 𝓝[>] (0:ℝ),γ (g t)=B₀ (h₀ t):=
    (hr₀.eventually first).mono fun t ht=>ht.symm
  have E₁:∀ᶠ t in 𝓝[<] (1:ℝ),γ (g t)=B₁ (h₁ t):=by
    filter_upwards [hr₁.eventually last] with t ht
    have D:g t=L-(h₁ t)^2:=by linarith only [G t]
    rw [D];exact ht.symm
  let β:=fun t:ℝ=>if t≤0 then B₀ (h₀ t) else if 1≤t then B₁ (h₁ t) else γ (g t)
  have e0:β=ᶠ[𝓝 (0:ℝ)] fun t=>B₀ (h₀ t):=by
    obtain ⟨ε,ε0,E⟩:=right_event_interval E₀
    filter_upwards [eventually_lt_nhds (lt_min ε0 zero_lt_one)] with t ht
    by_cases h:t≤0
    · simp [β,h]
    · change (if t≤0 then B₀ (h₀ t) else if 1≤t then B₁ (h₁ t) else γ (g t))=B₀ (h₀ t)
      rw [ite_eq_right h,ite_eq_right (not_le.mpr (ht.trans_le (min_le_right _ _)))]
      exact E t ⟨not_le.mp h,ht.trans_le (min_le_left _ _)⟩
  have e1:β=ᶠ[𝓝 (1:ℝ)] fun t=>B₁ (h₁ t):=by
    obtain ⟨ε,ε0,E⟩:=left_event_interval E₁
    have low:max (0:ℝ) (1-ε)<1:=max_lt zero_lt_one (by linarith only [ε0])
    filter_upwards [eventually_gt_nhds low] with t ht
    have z:0<t:=(le_max_left _ _).trans_lt ht
    by_cases h:1≤t
    · simp [β,not_le.mpr z,h]
    · change (if t≤0 then B₀ (h₀ t) else if 1≤t then B₁ (h₁ t) else γ (g t))=B₁ (h₁ t)
      rw [ite_eq_right (not_le.mpr z),ite_eq_right h]
      exact E t ⟨(le_max_right _ _).trans_lt ht,not_le.mp h⟩
  have inEq(t:ℝ)(ht:t∈Ioo 0 1):β t=γ (g t):=by simp [β,not_le.mpr ht.1,not_le.mpr ht.2]
  have eI(t:ℝ)(ht:t∈Ioo 0 1):β=ᶠ[𝓝 t] fun t=>γ (g t):=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds ht).mono inEq
  have β0:β 0=(x₀,0):=by
    calc β 0=B₀ (h₀ 0):=e0.self_of_nhds
         _=_:=by rw [h₀0,B0]
  have β1:β 1=(x₁,Real.pi):=by
    calc β 1=B₁ (h₁ 1):=e1.self_of_nhds
         _=_:=by rw [h₁1,B1]
  have Breg:∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t:=by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|l
    · subst t
      exact (((show ContDiffAt ℝ ∞ B₀ (h₀ 0) by rw [h₀0];exact B0s).comp 0 h₀s.contDiffAt)).congr_of_eventuallyEq e0
    rcases eq_or_lt_of_le ht.2 with h|r
    · subst t
      exact (((show ContDiffAt ℝ ∞ B₁ (h₁ 1) by rw [h₁1];exact B1s).comp 1 h₁s.contDiffAt)).congr_of_eventuallyEq e1
    exact ((regular _ (gimg t ⟨l,r⟩)).comp t gs.contDiffAt).congr_of_eventuallyEq (eI t ⟨l,r⟩)
  have Bim:MapsTo β (Ioo 0 1) (Ioo a b×ˢIoo 0 Real.pi):=fun t ht=>by rw [inEq t ht];exact image (gimg t ht)
  have Bclosed:MapsTo β (Icc 0 1) (Ioo a b×ˢIcc 0 Real.pi):=by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e|l
    · subst t;rw [β0];exact ⟨x0,⟨le_rfl,Real.pi_pos.le⟩⟩
    rcases eq_or_lt_of_le ht.2 with e|r
    · subst t;rw [β1];exact ⟨x1,⟨Real.pi_pos.le,le_rfl⟩⟩
    exact ⟨(Bim ⟨l,r⟩).1,Ioo_subset_Icc_self (Bim ⟨l,r⟩).2⟩
  have db0:deriv β 0=(0,u₀*(Real.sqrt L*c)):=by
    have H:=dB0.scomp_of_eq 0 (dh₀ 0) h₀0.symm
    have P:HasDerivAt β (0,u₀*(Real.sqrt L*c)) 0:=by
      convert H.congr_of_eventuallyEq e0 using 1
      ext <;> simp [smul_eq_mul]; ring
    exact P.deriv
  have db1:deriv β 1=(0,u₁*(Real.sqrt L*c)):=by
    have H:=dB1.scomp_of_eq 1 (dh₁ 1) h₁1.symm
    have P:HasDerivAt β (0,u₁*(Real.sqrt L*c)) 1:=by
      convert H.congr_of_eventuallyEq e1 using 1
      ext <;> simp [smul_eq_mul,c,Real.sin_pi_div_two]; ring
    exact P.deriv
  have Bd(t:ℝ)(ht:t∈Ioo 0 1):deriv β t=deriv g t•deriv γ (g t):=
    ((((regular _ (gimg t ht)).differentiableAt (by simp)).hasDerivAt.scomp t
      ((gs.differentiable (by simp) t).hasDerivAt)).congr_of_eventuallyEq (eI t ht)).deriv
  have Bnz(t:ℝ)(ht:t∈Icc 0 1):deriv β t≠0:=by
    rcases eq_or_lt_of_le ht.1 with e|l
    · subst t;rw [db0];intro h
      have :=congrArg Prod.snd h
      change u₀*(Real.sqrt L*c)=0 at this
      exact (mul_pos u0 (mul_pos r0 c0)).ne' this
    rcases eq_or_lt_of_le ht.2 with e|r
    · subst t;rw [db1];intro h
      have :=congrArg Prod.snd h
      change u₁*(Real.sqrt L*c)=0 at this
      exact (mul_pos u1 (mul_pos r0 c0)).ne' this
    have nz:deriv γ (g t)≠0:=by
      intro h
      have U:=unit _ (gimg t ⟨l,r⟩);rw [h] at U
      simp [areaMetric] at U
    rw [Bd t ⟨l,r⟩]
    exact smul_ne_zero (gp t ⟨l,r⟩).ne' nz
  have cover(s:ℝ)(hs:s∈Ioo 0 L):∃t∈Ioo 0 1,β t=γ s:=by
    obtain ⟨t,ht,gts⟩:=intermediate_value_Icc zero_le_one gs.continuous.continuousOn
      (show s∈Icc (g 0) (g 1) by rw [g0,g1];exact Ioo_subset_Icc_self hs)
    have ti:t∈Ioo 0 1:=⟨lt_of_le_of_ne ht.1 (fun e=>by rw [←e,g0] at gts;linarith only [gts,hs.1]),
      lt_of_le_of_ne ht.2 (fun e=>by rw [e,g1] at gts;linarith only [gts,hs.2])⟩
    exact ⟨t,ti,by rw [inEq t ti,gts]⟩
  have length(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):areaSpeed μ F (β t) (deriv β t)=deriv g t:=by
    rw [uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with e|l
    · subst t;rw [β0,(dg 0).deriv,h₀0]
      simp [areaSpeed,completionDensity,axis.1]
    rcases eq_or_lt_of_le ht.2 with e|r
    · subst t;rw [β1,(dg 1).deriv]
      simp [areaSpeed,completionDensity,axis.2,c,Real.cos_pi_div_two]
    let v:=deriv γ (g t)
    let q:=γ (g t)
    let m:=deriv g t
    have m0:0<m:=gp t ⟨l,r⟩
    have U:=areaSpeed_sq μ F (pos _ (gimg t ⟨l,r⟩)) v
    rw [unit _ (gimg t ⟨l,r⟩)] at U
    have S:areaSpeed μ F q v=1:=by
      nlinarith only [U,areaSpeed_nonneg μ F q v]
    rw [inEq t ⟨l,r⟩,Bd t ⟨l,r⟩]
    change areaSpeed μ F q (m•v)=m
    have H:areaSpeed μ F q (m•v)=m*areaSpeed μ F q v:=by
      unfold areaSpeed
      have E:(μ*(m•v).1)^2+(m•v).2^2=m^2*((μ*v.1)^2+v.2^2):=by
        simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
      rw [E,Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq m0.le]
      ring
    rw [H,S,mul_one]
  have Int:∫t in (0:ℝ)..1,areaSpeed μ F (β t) (deriv β t)=L:=by
    rw [intervalIntegral.integral_congr length,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>(gs.differentiable (by simp) t).hasDerivAt)
      ((gs.continuous_deriv (by simp)).intervalIntegrable _ _),g1,g0,sub_zero]
  refine ⟨β,Breg,β0,β1,Bclosed,Bim,Bnz,?_,?_,?_,?_,cover,inEq,Int⟩
  · rw [db0]
  · rw [db0];positivity
  · rw [db1]
  · rw [db1];positivity

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

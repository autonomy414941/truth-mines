module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.Statement
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.NativeSlowRotationCone
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.UnboostedCoercivity
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AreaEnergyUpper
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.NativeHorizonSharpSpin
import Mathlib.Tactic

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates
open Comparison Bochner
local notation "Plane" => (ℝ×ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

/-- The reverse inequality is realized by a horizon meridian, adjoining
zero-length arcs on the two collapsed axes. -/
private theorem meridian_upper {μ:ℝ}{F:Fields}{v a:Plane→ℝ}
    (vs:Continuous v)(as:Continuous a)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p):
    finiteAreaDistance μ F Dπ (0,0) (0,Real.pi) ≤
      min (∫y in (0:ℝ)..Real.pi,completionDensity F (0,y))
        (∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y)):=by
  have W(q:Plane):completionDensity F q=Real.sin q.2*v q*Real.exp (a q):=by rw [completionDensity,V,A]
  have WC:Continuous (completionDensity F):=by
    rw [funext W]
    exact ((Real.continuous_sin.comp continuous_snd).mul vs).mul (Real.continuous_exp.comp as)
  have nonneg(q:Plane)(hq:q∈Dπ):0≤completionDensity F q:=by
    rw [W]
    exact mul_nonneg (mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1 hq.2.2) (vp q hq).le) (Real.exp_nonneg _)
  have cv:Convex ℝ Dπ := (convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have a0:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have b0:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have a1:((Real.pi,0):Plane)∈Dπ:=⟨⟨Real.pi_pos.le,le_rfl⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have b1:((Real.pi,Real.pi):Plane)∈Dπ:=⟨⟨Real.pi_pos.le,le_rfl⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have zero(q:Plane)(_ :q∈Dπ)(hq:q.2=0):F.axial q=0:=by rw [V,hq,Real.sin_zero,zero_mul]
  have top(q:Plane)(_ :q∈Dπ)(hq:q.2=Real.pi):F.axial q=0:=by rw [V,hq,Real.sin_pi,zero_mul]
  have Z1:finiteAreaDistance μ F Dπ (0,0) (Real.pi,0)=0:=
    collapsed_axis_zero a0 a1 rfl rfl zero
  have Z2:finiteAreaDistance μ F Dπ (Real.pi,Real.pi) (0,Real.pi)=0:=
    collapsed_axis_zero b1 b0 rfl rfl top
  have horizon(x:ℝ)(hx:x∈Icc 0 Real.pi):
      finiteAreaDistance μ F Dπ (x,0) (x,Real.pi)≤
        ∫y in (0:ℝ)..Real.pi,completionDensity F (x,y):=by
    let γ:=fun y:ℝ=>(x,y)
    have hsm(t:ℝ)(_ :t∈Icc (0:ℝ) Real.pi):ContDiffAt ℝ 1 γ t:=
      contDiffAt_const.prodMk contDiffAt_id
    have image:MapsTo γ (Icc (0:ℝ) Real.pi) Dπ:=fun t ht=>⟨hx,ht⟩
    have D(t:ℝ):HasDerivAt γ (0,1) t:=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have L:=interval_arc_distance (μ:=μ) WC.continuousOn Real.pi_pos hsm image
    have E(t:ℝ)(ht:t∈uIcc (0:ℝ) Real.pi):
        areaSpeed μ F (γ t) (deriv γ t)=completionDensity F (x,t):=by
      rw [uIcc_of_le Real.pi_pos.le] at ht
      rw [(D t).deriv,areaSpeed]
      change |completionDensity F (x,t)| * Real.sqrt ((μ*0)^2+1^2)=_
      rw [abs_of_nonneg (nonneg _ ⟨hx,ht⟩)]
      norm_num
    rw [intervalIntegral.integral_congr E] at L
    exact L
  apply le_min (horizon 0 ⟨le_rfl,Real.pi_pos.le⟩)
  have L:=finiteAreaDistance_triangle (μ:=μ) cv cp WC.continuousOn a0 a1 b0
  have R:=finiteAreaDistance_triangle (μ:=μ) cv cp WC.continuousOn a1 b1 b0
  rw [Z1,zero_add] at L
  rw [Z2,add_zero] at R
  exact L.trans (R.trans (horizon Real.pi ⟨Real.pi_pos.le,le_rfl⟩))

universe u

theorem areaMetricEstimates : Claim.areaMetricEstimates.{u} := by
  intro X _ _ _ g D c F shift u v a μ Λ J hm hΛ S shiftEq every us vs as ys ss U V A
    uvp ur vr ar yr sr strut0 strutπ Yaxis
  obtain ⟨Ab,Ac,sep,bounds⟩ :=
    Comparison.native_all_J_apriori hm hΛ S shiftEq every us vs as ys ss U V A
      uvp ur vr ar yr sr strut0 strutπ Yaxis
  let B:=∫y in (0:ℝ)..Real.pi,completionDensity F (0,y)
  let C₀:=∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y)
  have E:min (2*Real.pi*B) (2*Real.pi*C₀)/(2*Real.pi)=min B C₀:=by
    rcases le_total B C₀ with h|h
    · rw [min_eq_left (mul_le_mul_of_nonneg_left h (by positivity)),min_eq_left h]
      field_simp [Real.pi_pos.ne']
    · rw [min_eq_right (mul_le_mul_of_nonneg_left h (by positivity)),min_eq_right h]
      field_simp [Real.pi_pos.ne']
  have dEq:finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)=min B C₀:=by
    apply le_antisymm (meridian_upper vs.continuous as.continuous V A (fun q hq=>(uvp q hq).2))
    rw [←E]
    exact sep
  refine ⟨Ab,Ac,?_,?_,bounds,?_⟩
  · change finiteAreaDistance μ F Dπ (0,0) (0,Real.pi)=min (2*Real.pi*B) (2*Real.pi*C₀)/(2*Real.pi)
    rw [E,dEq]
  · have Ea:min (2*Real.pi*B) (2*Real.pi*C₀)/(4*Real.pi)=min B C₀/2:=by
      rw [show 4*Real.pi=(2*Real.pi)*2 by ring,←div_div,E]
    change Λ*(min (2*Real.pi*B) (2*Real.pi*C₀)/(4*Real.pi))≤1 ∧
      4*J^2≤(min (2*Real.pi*B) (2*Real.pi*C₀)/(4*Real.pi))^2*
        (1-Λ*(min (2*Real.pi*B) (2*Real.pi*C₀)/(4*Real.pi)))*
        (1-Λ*(min (2*Real.pi*B) (2*Real.pi*C₀)/(4*Real.pi))/3)
    rw [Ea]
    rcases le_total B C₀ with h|h
    · rw [min_eq_left h]
      exact native_horizon_sharp_spin hm hΛ S shiftEq us vs as ys ss U V A uvp ur vr ar yr sr
        strut0 strutπ Yaxis (b:=0) (Or.inl rfl) (by rw [dEq,min_eq_left h])
    · rw [min_eq_right h]
      exact native_horizon_sharp_spin hm hΛ S shiftEq us vs as ys ss U V A uvp ur vr ar yr sr
        strut0 strutπ Yaxis (b:=Real.pi) (Or.inr rfl) (by rw [dEq,min_eq_right h])
  · intro slow
    have rotSmall:=slow_rotation_rescaled_twist hΛ Ab Ac slow
    obtain ⟨C,hc⟩:=Comparison.native_slow_rotation_cone hm hΛ S shiftEq every us vs as ys ss U V A
      uvp ur vr ar yr sr strut0 strutπ Yaxis slow
    refine ⟨C,?_⟩
    intro z hz
    let σ:=orbitSigma F C
    let n:=Λ/3+(1/4:ℝ)*gradSq μ F.conformal σ z
    let r:=orbitLogRatio F
    let L:=-physicalWirtinger μ F.conformal σ z
    let Sz:=physicalWirtinger μ F.conformal r z
    let jz:=physicalWirtingerTwist μ F z
    obtain ⟨sigma0,n0,gap,_,floor⟩:=hc z hz
    have hn:0<n:=n0
    have K:Real.sqrt (orbitSpinSq μ F z)≤(13/100:ℝ)*Real.sqrt Λ:=by
      have H:=(bounds z hz).2.2.2.2.trans rotSmall
      rwa [←orbitSpinSq_eq_div] at H
    obtain ⟨up,vp⟩:=S.positive _ hz
    have J0:0≤orbitSpinSq μ F z:=by
      rw [orbitTwistVector_sq vp]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have Q:=(sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).2 K
    rw [Real.sq_sqrt J0,mul_pow,Real.sq_sqrt hΛ.le] at Q
    have G0:0≤gradSq μ F.conformal σ z:=by
      rw [orthoNorm_eq]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have nB:Λ/3≤n:=by dsimp only [n];linarith only [G0]
    have sharp:orbitSpinSq μ F z/4≤(507/40000:ℝ)*n:=by
      nlinarith only [Q,nB]
    have O:IsOpen Ωπ:=isOpen_Ioo.prod isOpen_Ioo
    have Dz:=(S.Ureg.contDiffAt (O.mem_nhds hz)).differentiableAt (by norm_num)
    have Ez:=(S.Vreg.contDiffAt (O.mem_nhds hz)).differentiableAt (by norm_num)
    have G:gradSq μ F.conformal σ z=
        gradSq μ F.conformal (orbitLogDensity F) z:=by
      unfold gradSq
      congr 1
      change μ⁻¹^2*(orbitD 0 σ z*orbitD 0 σ z)+orbitD 1 σ z*orbitD 1 σ z=
        μ⁻¹^2*(orbitD 0 (orbitLogDensity F) z*orbitD 0 (orbitLogDensity F) z)+
          orbitD 1 (orbitLogDensity F) z*orbitD 1 (orbitLogDensity F) z
      dsimp only [σ]
      rw [orbitSigma_rate C Dz Ez up vp 0,orbitSigma_rate C Dz Ez up vp 1,
        orbitLogDensity_rate Dz Ez up vp 0,orbitLogDensity_rate Dz Ez up vp 1]
      ring
    have B:=native_barrier_explicit (μ:=μ) (Λ:=Λ) (M:=0) (C:=C) O S hz
    unfold orbitBarrier at B
    rw [extendedOrbitWeyl_eq S hz] at B
    simp only [mul_zero,zero_mul,add_zero] at B
    rw [←G] at B
    have hL:Complex.normSq L≤n:=by
      unfold L
      rw [Complex.normSq_neg,physicalWirtinger_normSq]
      change (1/4:ℝ)*gradSq μ F.conformal σ z≤n
      unfold n;linarith only [hΛ]
    have hj:Complex.normSq jz≤(507/40000:ℝ)*n:=by
      unfold jz
      rw [physicalWirtingerTwist_normSq μ F z vp.ne']
      exact sharp
    have hS:Complex.normSq Sz≤(227/100:ℝ)*n+Complex.normSq jz:=by
      unfold Sz jz
      rw [physicalWirtinger_normSq,physicalWirtingerTwist_normSq μ F z vp.ne']
      change (1/4:ℝ)*gradSq μ F.conformal r z≤
        (227/100:ℝ)*n+orbitSpinSq μ F z/4
      dsimp only [n,r] at *
      linarith only [B,floor]
    obtain ⟨k11,k22,kdet⟩:=unboosted_positive hn hL hS hj
    exact ⟨sigma0,hn,gap,sharp,floor,hS,k11,k22,kdet⟩

end TruthMines.Results.KerrDeSitterAreaMetricEstimates

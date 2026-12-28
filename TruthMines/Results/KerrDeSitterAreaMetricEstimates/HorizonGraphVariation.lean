module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.OpticalMeridianSeparation
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AreaEnergyUpper
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.LocalMinimumSecond
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Complete second variation at a distance-realizing boundary meridian

The graph perturbation is a genuine path through the closed orbit rectangle,
with endpoints on collapsed axes. Reflection gives a two-sided local
minimum of the actual length. The index inequality uses its second
derivative, not an assumed stability condition. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ×ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

private theorem dX_smooth {f:Plane→ℝ} (hf:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (orbitD 0 f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact directional_contDiffAt (n:=∞) (planarBasis 0)
    (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using hf.contDiffAt)

private theorem graph_x_deriv {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(b r y t:ℝ):
    HasDerivAt (fun e=>f (b+e*r,y)) (r*orbitD 0 f (b+t*r,y)) t := by
  have H : HasDerivAt (fun e:ℝ=>(b+e*r,y)) (r,0) t := by
    have E:HasDerivAt (fun e:ℝ=>b+e*r) r t:=by
      simpa using ((hasDerivAt_id t).mul_const r).const_add b
    exact E.prodMk (hasDerivAt_const t y)
  have D := (hf.differentiable (by simp) (b+t*r,y)).hasFDerivAt.comp_hasDerivAt t H
  have E : ((r,0):Plane)=r • planarBasis 0:=by norm_num [planarBasis]
  rw [E,map_smul,smul_eq_mul] at D
  exact D

private theorem graph_second_jet {W:Plane→ℝ}(Ws:ContDiff ℝ ∞ W)
    (b r y c:ℝ) :
    deriv (deriv (fun e=>W (b+e*r,y)*Real.sqrt (1+(c*e)^2))) 0 =
      orbitD 0 (orbitD 0 W) (b,y)*r^2+W (b,y)*c^2 := by
  let g := fun e:ℝ=>W (b+e*r,y)
  let q := fun e:ℝ=>Real.sqrt (1+(c*e)^2)
  have qp (e:ℝ):0<q e:=Real.sqrt_pos.2 (by positivity)
  have gd(e:ℝ):HasDerivAt g (r*orbitD 0 W (b+e*r,y)) e:=graph_x_deriv Ws b r y e
  have qd(e:ℝ):HasDerivAt q (c^2*e/q e) e:=by
    have H:=((((hasDerivAt_id e).const_mul c).pow 2).const_add 1).sqrt
      (show 1+(c*e)^2≠0 by positivity)
    have E : c^2*e/q e = (↑(2:ℕ)*(c*e)^(2-1)* (c*1))/(2*q e) := by
      norm_num; field_simp [(qp e).ne']
    rw [E]
    exact H
  have E : deriv (fun e=>g e*q e)=
      (fun e=>r*orbitD 0 W (b+e*r,y)*q e+g e*(c^2*e/q e)) :=
    funext fun e=>((gd e).mul (qd e)).deriv
  change deriv (deriv (fun e=>g e*q e)) 0=_
  rw [E]
  have d0 := ((graph_x_deriv (dX_smooth Ws) b r y 0).const_mul r).mul (qd 0)
  have B := (((hasDerivAt_id (0:ℝ)).const_mul (c^2)).div (qd 0) (qp 0).ne')
  have H := d0.add ((gd 0).mul B)
  have Hd : deriv (fun e=>r*orbitD 0 W (b+e*r,y)*q e+g e*(c^2*e/q e)) 0=_ := H.deriv
  rw [Hd]
  simp [g,q]
  ring

theorem horizon_graph_second_minimum {F:Fields}{μ b:ℝ}
    (hb:b=0∨b=Real.pi)
    (Wsm:ContDiff ℝ ∞ (completionDensity F))
    (nonneg:∀p∈Dπ,0≤completionDensity F p)
    (edge0:∀p∈Dπ,p.2=0→F.axial p=0)
    (edgeπ:∀p∈Dπ,p.2=Real.pi→F.axial p=0)
    (reflection:∀x y,completionDensity F (2*b-x,y)=completionDensity F (x,y))
    (minimum: (∫y in (0:ℝ)..Real.pi,completionDensity F (b,y))≤
      finiteAreaDistance μ F Dπ (0,0) (0,Real.pi))
    {ξ:ℝ→ℝ}(ξs:ContDiff ℝ ∞ ξ)(ξpos:∀t,0≤ξ t):
    0≤∫y in (0:ℝ)..Real.pi,
      orbitD 0 (orbitD 0 (completionDensity F)) (b,y)*ξ y^2+
        μ^2*completionDensity F (b,y)*(deriv ξ y)^2 := by
  let W:=completionDensity F
  let integrand:=fun p:Plane=>W (b+p.1*ξ p.2,p.2)*
    Real.sqrt (1+(μ*p.1*deriv ξ p.2)^2)
  let L:=fun e:ℝ=>∫y in (0:ℝ)..Real.pi,integrand (e,y)
  have ξds:ContDiff ℝ ∞ (deriv ξ):=(contDiff_infty_iff_deriv.mp ξs).2
  have I : ContDiff ℝ ∞ integrand :=
    (Wsm.comp ((contDiff_const.add (contDiff_fst.mul (ξs.comp contDiff_snd))).prodMk contDiff_snd)).mul
      ((contDiff_const.add ((((contDiff_const (c:=μ)).mul contDiff_fst).mul (ξds.comp contDiff_snd)).pow 2)).sqrt
        (fun p=>by positivity))
  obtain ⟨m,_hm,mm⟩:=isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.pi_pos.le) ξs.continuous.continuousOn
  let C:=ξ m+1
  have C0:0<C:=by dsimp [C];linarith only [ξpos m]
  let r:=Real.pi/C
  have r0:0<r:=div_pos Real.pi_pos C0
  have minL:IsLocalMin L 0:=by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) r0] with t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    let u:=if b=0 then |t| else -|t|
    have U(y:ℝ)(hy:y∈Icc (0:ℝ) Real.pi):b+u*ξ y∈Icc 0 Real.pi := by
      have q:|t| * ξ y≤Real.pi:=by
        have A:=mul_le_mul_of_nonneg_left (mm hy) (abs_nonneg t)
        have B:=mul_lt_mul_of_pos_right ht C0
        rw [div_mul_cancel₀ _ C0.ne'] at B
        dsimp [C] at B
        nlinarith only [A,B,abs_nonneg t]
      have q0:=mul_nonneg (abs_nonneg t) (ξpos y)
      rcases hb with hb|hb
      · simp only [hb,ite_true,zero_add,u]
        exact ⟨q0,q⟩
      · simp only [u,hb,ite_eq_right (fun h=>False.elim (Real.pi_pos.ne' h)),neg_mul]
        constructor <;> linarith only [q,q0,Real.pi_pos]
    let γ:=fun y:ℝ=>(b+u*ξ y,y)
    have γs:ContDiff ℝ ∞ γ:=(contDiff_const.add (contDiff_const.mul ξs)).prodMk contDiff_id
    have image:MapsTo γ (Icc (0:ℝ) Real.pi) Dπ:=fun y hy=>⟨U y hy,hy⟩
    have dγ(y:ℝ):HasDerivAt γ (u*deriv ξ y,1) y :=
      by exact (((ξs.differentiable (by simp) y).hasDerivAt.const_mul u).const_add b).prodMk (hasDerivAt_id y)
    have H:=interval_arc_distance (μ:=μ) Wsm.continuous.continuousOn Real.pi_pos
      (fun y _=>γs.contDiffAt.of_le (by simp)) image
    have E(y:ℝ)(hy:y∈uIcc (0:ℝ) Real.pi):areaSpeed μ F (γ y) (deriv γ y)=integrand (u,y):=by
      rw [uIcc_of_le Real.pi_pos.le] at hy
      rw [(dγ y).deriv,areaSpeed]
      change |W (γ y)| * Real.sqrt ((μ*(u*deriv ξ y))^2+1^2)=_
      rw [abs_of_nonneg (nonneg _ (image hy))]
      dsimp only [γ,integrand]
      congr 2; ring
    rw [intervalIntegral.integral_congr E] at H
    have a0:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
    have a1:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
    have b0:γ 0∈Dπ:=image ⟨le_rfl,Real.pi_pos.le⟩
    have b1:γ Real.pi∈Dπ:=image ⟨Real.pi_pos.le,le_rfl⟩
    have Z0:finiteAreaDistance μ F Dπ (0,0) (γ 0)=0:=collapsed_axis_zero a0 b0 rfl rfl edge0
    have Z1:finiteAreaDistance μ F Dπ (γ Real.pi) (0,Real.pi)=0:=collapsed_axis_zero b1 a1 rfl rfl edgeπ
    have cv:Convex ℝ Dπ := (convex_Icc _ _).prod (convex_Icc _ _)
    have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
    have T0:=finiteAreaDistance_triangle (μ:=μ) cv cp Wsm.continuous.continuousOn a0 b0 a1
    have T1:=finiteAreaDistance_triangle (μ:=μ) cv cp Wsm.continuous.continuousOn b0 b1 a1
    rw [Z0,zero_add] at T0
    rw [Z1,add_zero] at T1
    have L0:L 0=(∫y in (0:ℝ)..Real.pi,W (b,y)):=by simp [L,integrand]
    have Lu:L u=L t:=by
      apply intervalIntegral.integral_congr
      intro y _
      have eu:u=t∨u= -t:=by
        rcases le_total 0 t with h|h <;> unfold u <;> split <;>
          simp [abs_of_nonneg,abs_of_nonpos,h]
      rcases eu with h|h
      · rw [h]
      · rw [h]
        dsimp only [integrand]
        have R:W (b+ -t*ξ y,y)=W (b+t*ξ y,y):=by
          rw [show b+ -t*ξ y=2*b-(b+t*ξ y) by ring]
          exact reflection _ _
        rw [R]
        congr 2; ring
    rw [L0,←Lu]
    exact minimum.trans (T0.trans (T1.trans H))
  have two(e:ℝ):=
    compactInterval_two_jet_has (U:=Set.univ) isOpen_univ (x:=e) (mem_univ _)
      (a:=0) (b:=Real.pi) Real.pi_pos.le (W:=Set.univ) isOpen_univ
      (by simp) (F:=integrand) (I.of_le (by simp)).contDiffOn
  have J:=localMinimum_second_nonneg minL (Filter.Eventually.of_forall fun e=>(two e).1.differentiableAt) (two 0).2
  convert J using 1
  apply intervalIntegral.integral_congr
  intro y _
  have E : (fun e:ℝ=>integrand (e,y))=(fun e=>W (b+e*ξ y,y)*
      Real.sqrt (1+((μ*deriv ξ y)*e)^2)):=by funext e; dsimp only [integrand]; congr 2; ring
  change orbitD 0 (orbitD 0 W) (b,y)*ξ y^2+μ^2*W (b,y)*(deriv ξ y)^2 =
    deriv (deriv (fun e=>integrand (e,y))) 0
  rw [E,graph_second_jet Wsm]
  ring

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

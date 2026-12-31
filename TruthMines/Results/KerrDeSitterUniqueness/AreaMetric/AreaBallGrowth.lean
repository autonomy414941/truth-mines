module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAreaMetricEstimates
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinAreaBall
import Mathlib.Tactic

/-! # Radius and axial-scale control on an actual area ball.
Triangle inequalities use the true compact completion, and variation of
the logarithmic axial radius is integrated along a minimizing geodesic. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "Bπ" => (Set.prod (univ:Set ℝ) (Ioo 0 Real.pi))

theorem rod_distances_ball {μ:ℝ}{F:Fields}(hF:ContinuousOn (completionDensity F) Dπ)
    {p q:Plane}(hp:p∈Dπ)(hq:q∈Dπ):
    let r:=finiteAreaDistance μ F Dπ p q
    lowerRodDistance μ F p≤lowerRodDistance μ F q+r ∧
    lowerRodDistance μ F q≤lowerRodDistance μ F p+r ∧
    upperRodDistance μ F p≤upperRodDistance μ F q+r ∧
    upperRodDistance μ F q≤upperRodDistance μ F p+r := by
  let r:=finiteAreaDistance μ F Dπ p q
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have aD:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have A:=finiteAreaDistance_triangle (μ:=μ) cv cp hF aD hq hp
  have B:=finiteAreaDistance_triangle (μ:=μ) cv cp hF aD hp hq
  have C:=finiteAreaDistance_triangle (μ:=μ) cv cp hF bD hq hp
  have E:=finiteAreaDistance_triangle (μ:=μ) cv cp hF bD hp hq
  rw [rod_distance_symmetric μ F q p] at A C
  exact ⟨A,B,C,E⟩

theorem nearestRodDistance_lower_ball {μ:ℝ}{F:Fields}(hF:ContinuousOn (completionDensity F) Dπ)
    {p q:Plane}(hp:p∈Dπ)(hq:q∈Dπ):
    nearestRodDistance μ F p-finiteAreaDistance μ F Dπ p q≤nearestRodDistance μ F q:=by
  obtain ⟨A,B,C,E⟩:=rod_distances_ball (μ:=μ) hF hp hq
  have L:nearestRodDistance μ F p≤lowerRodDistance μ F p:=min_le_left _ _
  have U:nearestRodDistance μ F p≤upperRodDistance μ F p:=min_le_right _ _
  exact le_min (by linarith only [A,L]) (by linarith only [C,U])

theorem ball_small_energy {μ:ℝ}{F:Fields}{p q:Plane}(hF:ContinuousOn (completionDensity F) Dπ)
    (pD:p∈Dπ)(qD:q∈Dπ)(d0:0<nearestRodDistance μ F p)
    (near:finiteAreaDistance μ F Dπ p q≤(3/50:ℝ)*nearestRodDistance μ F p)
    (E:(nearestRodDistance μ F q)^2*energy μ F q≤24)
    (v:0<F.axial q)(vd:DifferentiableAt ℝ F.axial q):
    bernsteinX ((3/50:ℝ)*nearestRodDistance μ F p) μ F q≤1/20 ∧
    bernsteinY ((3/50:ℝ)*nearestRodDistance μ F p) μ F q≤1/5 := by
  let d:=nearestRodDistance μ F p
  let dq:=nearestRodDistance μ F q
  let R:ℝ:=(3/50)*d
  let x:=bernsteinX R μ F q
  let y:=bernsteinY R μ F q
  have dql:(47/50:ℝ)*d≤dq:=by linarith only [nearestRodDistance_lower_ball (μ:=μ) hF pD qD,near]
  have dq0:0<dq:=lt_of_lt_of_le (mul_pos (by norm_num) d0) dql
  have e:=energy_eq_components μ F vd v
  have X0:=gradSq_nonneg μ F.k (logRadius F) q
  have Y0:=spinSq_nonneg μ F q
  have e0:0≤energy μ F q:=by linarith only [e,X0,Y0]
  have dqs:((47/50:ℝ)*d)^2≤dq^2:=(sq_le_sq₀ (by positivity) dq0.le).mpr dql
  have eB:= (mul_le_mul_of_nonneg_right dqs e0).trans E
  have H:R^2*energy μ F q≤1/10:=by
    dsimp only [R]
    nlinarith only [eB, mul_nonneg (sq_nonneg d) e0]
  have ex:2*x+y/2=R^2*energy μ F q:=by unfold x y bernsteinX bernsteinY;rw [e];ring
  have x0:0≤x:=mul_nonneg (sq_nonneg _) X0
  have y0:0≤y:=mul_nonneg (sq_nonneg _) Y0
  exact ⟨by linarith only [H,ex,y0],by linarith only [H,ex,x0]⟩

theorem axial_growth_on_area_ball {μ C R:ℝ}{F:Fields}(hm:0<μ)(C0:0<C)(R0:0<R)
    (cont:Continuous (completionDensity F))
    (density:∀p∈Dπ,Real.sin p.2≤C*|completionDensity F p|)
    (kreg:ContDiffOn ℝ ∞ F.k Bπ)
    (pos:∀q∈Icc (0:ℝ) Real.pi×ˢIoo 0 Real.pi,0<F.axial q)
    (edge0:∀q∈Dπ,q.2=0→F.axial q=0)(edgeπ:∀q∈Dπ,q.2=Real.pi→F.axial q=0)
    (left:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*0-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo 0 Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y))
    (Vreg:ContDiff ℝ ∞ F.axial)
    (energyBound:∀q∈Ωπ,(nearestRodDistance μ F q)^2*energy μ F q≤24)
    {p q:Plane}(hp:p∈Ωπ)(hq:q∈Dπ)(Rd:R<nearestRodDistance μ F p)
    (near:finiteAreaDistance μ F Dπ p q≤R):
    F.axial q*(nearestRodDistance μ F p-R)^4≤F.axial p*(nearestRodDistance μ F p)^4:=by
  let d:=nearestRodDistance μ F p
  let r:=finiteAreaDistance μ F Dπ p q
  have d0:0<d:=R0.trans Rd
  have r0:0≤r:=ENNReal.toReal_nonneg
  have dr:r<d:=near.trans_lt Rd
  have pD:p∈Dπ:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  rcases eq_or_lt_of_le r0 with rz|rp
  · have eq:=rod_distance_separates_regular hm C0 cont density pD hq hp.2 rz.symm
    rw [←eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr Rd.le) (by linarith only [R0]) 4)
      (pos p ⟨Ioo_subset_Icc_self hp.1,hp.2⟩).le
  obtain ⟨γ,J,Jo,inc,gs,g0,gr,img,height,inter,geo,unit,acc⟩:=
    regular_ball_minimizer hm C0 cont density kreg pos edge0 edgeπ left right hp hq rp dr
  let W:=fun t:ℝ=>F.axial (γ t)*(d-t)^4
  have Wc:ContinuousOn W (Icc 0 r):=(Vreg.continuous.comp_continuousOn (gs.continuousOn.mono inc)).mul
    ((continuous_const.sub continuous_id).pow 4).continuousOn
  have Wanti:AntitoneOn W (Icc 0 r):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) Wc
    · intro t ht
      rw [interior_Icc] at ht
      have A:DifferentiableAt ℝ (fun t=>F.axial (γ t)) t:=
        (Vreg.differentiable (by simp) _).comp t ((gs.contDiffAt (Jo.mem_nhds (inc (Ioo_subset_Icc_self ht)))).differentiableAt (by simp))
      have B:DifferentiableAt ℝ (fun t:ℝ=>(d-t)^4) t:=
        ((differentiableAt_const d).sub differentiableAt_id).pow 4
      exact (A.mul B).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have I:t∈Icc 0 r:=Ioo_subset_Icc_self ht
      have ti:γ t∈Ωπ:=inter ⟨ht.1.le,ht.2⟩
      have ds:finiteAreaDistance μ F Dπ p (γ t)=t:=by
        have E:=geo 0 ⟨le_rfl,rp.le⟩ t I
        rw [g0,zero_sub,abs_neg,abs_of_nonneg ht.1.le] at E;exact E
      have dlow:d-t≤nearestRodDistance μ F (γ t):=by
        have E:=nearestRodDistance_lower_ball (μ:=μ) cont.continuousOn pD (img I)
        rwa [ds] at E
      have dt:0<d-t:=sub_pos.mpr (ht.2.trans dr)
      have EB:(d-t)^2*energy μ F (γ t)≤24:=by
        have E:=energyBound _ ti
        have non:0≤energy μ F (γ t):=by
          have H:=energy_eq_components μ F (Vreg.differentiable (by simp) _) (pos _ ⟨Ioo_subset_Icc_self ti.1,ti.2⟩)
          linarith only [H,gradSq_nonneg μ F.k (logRadius F) (γ t),spinSq_nonneg μ F (γ t)]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dt.le dlow 2) non).trans E
      have V0:=pos (γ t) ⟨Ioo_subset_Icc_self ti.1,ti.2⟩
      have Vd:=Vreg.differentiable (by simp) (γ t)
      have γd:=((gs.contDiffAt (Jo.mem_nhds (inc I))).differentiableAt (by simp)).hasDerivAt
      have Dv:HasDerivAt (fun t=>F.axial (γ t)) (directional (deriv γ t) F.axial (γ t)) t:=
        Vd.hasFDerivAt.comp_hasDerivAt t γd
      have L:=log_axial_speed_bound hm.ne' dt V0 Vd (unit t I) EB
      have four:Real.sqrt 12≤4:=by nlinarith only [Real.sq_sqrt (by norm_num:(0:ℝ)≤12),Real.sqrt_nonneg 12]
      have rate:directional (deriv γ t) F.axial (γ t)≤4*F.axial (γ t)/(d-t):=by
        have E:directional (deriv γ t) (logRadius F) (γ t)=(F.axial (γ t))⁻¹*directional (deriv γ t) F.axial (γ t):=
          dir_chain Vd (Real.hasDerivAt_log V0.ne')
        have H:directional (deriv γ t) (logRadius F) (γ t)≤4/(d-t):=
          (le_abs_self _).trans (L.trans (div_le_div_of_nonneg_right four dt.le))
        rw [E,←div_eq_inv_mul] at H
        have H':directional (deriv γ t) F.axial (γ t)≤4/(d-t)*F.axial (γ t):=(div_le_iff₀ V0).mp H
        convert H' using 1 <;> ring
      have Dp:HasDerivAt (fun t:ℝ=>(d-t)^4) (-4*(d-t)^3) t:=by
        convert (((hasDerivAt_const t d).sub (hasDerivAt_id t)).pow 4) using 1
        · rfl
        · simp only [Pi.sub_apply,id_eq]
          ring
      have DW:HasDerivAt W (directional (deriv γ t) F.axial (γ t)*(d-t)^4+F.axial (γ t)*(-4*(d-t)^3)) t:=
        Dv.mul Dp
      rw [DW.deriv]
      have H:=mul_le_mul_of_nonneg_right rate (pow_nonneg dt.le 4)
      have E:4*F.axial (γ t)/(d-t)*(d-t)^4=4*F.axial (γ t)*(d-t)^3:=by field_simp [dt.ne']
      rw [E] at H
      linarith only [H]
  have H:=Wanti (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,rp.le⟩) (show r∈Icc 0 r from ⟨rp.le,le_rfl⟩) rp.le
  unfold W at H
  rw [g0,gr,sub_zero] at H
  have vp:0≤F.axial q:=(pos _ ⟨hq.1,gr ▸ height _ ⟨rp.le,le_rfl⟩⟩).le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr Rd.le) (by linarith only [near]) 4) vp).trans H

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

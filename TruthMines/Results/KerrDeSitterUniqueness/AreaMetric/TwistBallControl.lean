module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaBallGrowth
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeTwistVoronoi
import Mathlib.Tactic

/-! # Twist bound throughout a Bernstein ball, including a crossed distance bisector.
Only triangle inequalities are used at the bisector; no differentiability or
geodesic projection to the bisector is required. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

private theorem opposite_cell_lower {m ap bp aq bq r:ℝ}
    (sum:m≤ap+bp)(near:r≤(3/50:ℝ)*ap)(pa:ap≤bp)(qb:bq≤aq)
    (L:aq≤ap+r)(U:bp≤bq+r):
    (47/53:ℝ)*(m/2)≤bq:=by linarith only [sum,near,pa,qb,L,U]

private theorem twist_fourth_to_second {k m J W T:ℝ}(k0:0<k)(m0:0<m)(W0:0<W)
    (H:|T/W^4|≤8*|J|/(k*(m/2))^4):
    |T/W^2|≤8*|J|/(k*(m/2))^4*(53/47:ℝ)^4*W^2:=by
  have B0:0≤8*|J|/(k*(m/2))^4:=by positivity
  have eq:|T/W^2|=|T/W^4| * W^2:=by
    rw [abs_div,abs_div,abs_of_nonneg (pow_nonneg W0.le 2),abs_of_nonneg (pow_nonneg W0.le 4)]
    field_simp [W0.ne']
  rw [eq]
  exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg B0 (by norm_num:(0:ℝ)≤(53/47:ℝ)^4-1)]) (sq_nonneg _))

private theorem opposite_twist_to_second {k m J W T:ℝ}(k0:0<k)(m0:0<m)(W0:0<W)
    (H:|T|≤8*|J|)(V:k*((47/53:ℝ)*(m/2))≤W):
    |T/W^2|≤8*|J|/(k*(m/2))^4*(53/47:ℝ)^4*W^2:=by
  have P:0<k*((47/53:ℝ)*(m/2)):=by positivity
  have A:|T/W^4|≤8*|J|/(k*((47/53:ℝ)*(m/2)))^4:=by
    rw [abs_div,abs_of_nonneg (pow_nonneg W0.le 4)]
    exact (div_le_div_of_nonneg_right H (pow_nonneg W0.le _)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos P _) (pow_le_pow_left₀ P.le V _))
  have E:|T/W^2|=|T/W^4| * W^2:=by
    rw [abs_div,abs_div,abs_of_nonneg (pow_nonneg W0.le 2),abs_of_nonneg (pow_nonneg W0.le 4)]
    field_simp [W0.ne']
  rw [E]
  apply (mul_le_mul_of_nonneg_right A (sq_nonneg _)).trans
  apply le_of_eq
  field_simp [k0.ne',m0.ne']

theorem twist_control_on_area_ball {μ J m k:ℝ}{F:Fields}(m0:0<m)(k0:0<k)
    (hF:ContinuousOn (completionDensity F) Dπ)
    (area:m≤finiteAreaDistance μ F Dπ (0,0) (0,Real.pi))
    (Vp:∀q∈Dπ,q.2∈Ioo 0 Real.pi→0<F.axial q)
    (Vl:∀q∈Dπ,k*nearestRodDistance μ F q≤F.axial q)
    (Yr:∀q∈Dπ,|F.twist q|≤4*|J|)
    (Q:∀q∈Dπ,q.2∈Ioo 0 Real.pi→
      (lowerRodDistance μ F q≤upperRodDistance μ F q→
        |normalizedTwist F (-4*J) (-4) q|≤8*|J|/(k*(m/2))^4)∧
      (upperRodDistance μ F q≤lowerRodDistance μ F q→
        |normalizedTwist F (4*J) (-4) q|≤8*|J|/(k*(m/2))^4))
    {p:Plane}(pD:p∈Dπ):
    ∃c₀:ℝ, (c₀= -4*J∨c₀=4*J) ∧ ∀q∈Dπ,q.2∈Ioo 0 Real.pi→
      finiteAreaDistance μ F Dπ p q≤(3/50:ℝ)*nearestRodDistance μ F p→
      |normalizedTwist F c₀ (-2) q|≤8*|J|/(k*(m/2))^4*(53/47:ℝ)^4*(F.axial q)^2:=by
  let dl:=lowerRodDistance μ F
  let du:=upperRodDistance μ F
  have cv:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  have aD:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have bD:((0,Real.pi):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  have sum:m≤dl p+du p:=by
    have H:=finiteAreaDistance_triangle (μ:=μ) cv cp hF aD pD bD
    rw [rod_distance_symmetric μ F p (0,Real.pi)] at H
    exact area.trans H
  have W(q:Plane)(hq:q∈Dπ)(c₀:ℝ)(hc:c₀= -4*J∨c₀=4*J):|F.twist q-c₀|≤8*|J|:=by
    have H:=abs_sub_le (F.twist q) 0 c₀
    have C:|c₀|=4*|J|:=by rcases hc with h|h <;> rw [h,abs_mul] <;> norm_num
    rw [sub_zero,zero_sub,abs_neg,C] at H
    linarith only [H,Yr q hq]
  by_cases side:dl p≤du p
  · refine ⟨-4*J,Or.inl rfl,?_⟩
    intro q qD hy near
    have V0:=Vp q qD hy
    have two:normalizedTwist F (-4*J) (-2) q=(F.twist q-(-4*J))/(F.axial q)^2:=by
      simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F (-4*J) 2 V0
    rw [two]
    by_cases a:dl q≤du q
    · have four:normalizedTwist F (-4*J) (-4) q=(F.twist q-(-4*J))/(F.axial q)^4:=by
        simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F (-4*J) 4 V0
      have H:=(Q q qD hy).1 a;rw [four] at H
      exact twist_fourth_to_second k0 m0 V0 H
    · have b:du q≤dl q:=(lt_of_not_ge a).le
      have H:=rod_distances_ball (μ:=μ) hF pD qD
      change finiteAreaDistance μ F Dπ p q≤(3/50:ℝ)*min (dl p) (du p) at near
      rw [min_eq_left side] at near
      have D:=opposite_cell_lower sum near side b H.2.1 H.2.2.1
      have V':k*((47/53:ℝ)*(m/2))≤F.axial q:=by
        have L:=Vl q qD
        change k*min (dl q) (du q)≤_ at L
        rw [min_eq_right b] at L
        exact (mul_le_mul_of_nonneg_left D k0.le).trans L
      exact opposite_twist_to_second k0 m0 V0 (W q qD _ (Or.inl rfl)) V'
  · have side':du p≤dl p:=(lt_of_not_ge side).le
    refine ⟨4*J,Or.inr rfl,?_⟩
    intro q qD hy near
    have V0:=Vp q qD hy
    have two:normalizedTwist F (4*J) (-2) q=(F.twist q-4*J)/(F.axial q)^2:=by
      simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F (4*J) 2 V0
    rw [two]
    by_cases b:du q≤dl q
    · have four:normalizedTwist F (4*J) (-4) q=(F.twist q-4*J)/(F.axial q)^4:=by
        simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F (4*J) 4 V0
      have H:=(Q q qD hy).2 b;rw [four] at H
      exact twist_fourth_to_second k0 m0 V0 H
    · have a:dl q≤du q:=(lt_of_not_ge b).le
      have H:=rod_distances_ball (μ:=μ) hF pD qD
      change finiteAreaDistance μ F Dπ p q≤(3/50:ℝ)*min (dl p) (du p) at near
      rw [min_eq_right side'] at near
      have sum':m≤du p+dl p:=by simpa only [add_comm] using sum
      have D:=opposite_cell_lower sum' near side' a H.2.2.2 H.1
      have V':k*((47/53:ℝ)*(m/2))≤F.axial q:=by
        have L:=Vl q qD
        change k*min (dl q) (du q)≤_ at L
        rw [min_eq_left a] at L
        exact (mul_le_mul_of_nonneg_left D k0.le).trans L
      exact opposite_twist_to_second k0 m0 V0 (W q qD _ (Or.inr rfl)) V'

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

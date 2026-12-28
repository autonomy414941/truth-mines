/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDScalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The actual reflected two-axis boundary conditions force the
angular separation constant to vanish. The remaining angular norm
is exactly sin(y), with both endpoint slopes fixed by regularity. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
open TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)(hJ:P.J=0)(hlam:P.lam=(fun _=>0))

include hJ hlam in
theorem angular_rigidity (T:Transport S P){c d k:ℝ}(k0:k≠0)
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 (R S) p= -c*R S p*S.U p ∧
      orbD 1 (R S) p= -d*R S p*S.V p)
    (e:∀p∈Exterior,(E S P p).re=k*(R S p)^3):
    d=0 ∧ ∀y∈Icc 0 Real.pi,g S y=Real.sin y:=by
  let K:=fun y=>6*k*R S (Real.pi/2,y)-K1 S (Real.pi/2)
  have Ks:ContDiff ℝ ∞ K:=(contDiff_const.mul ((R_smooth S).comp (contDiff_const.prodMk contDiff_id))).sub contDiff_const
  have K_eq(y:ℝ)(hy:y∈Ioo 0 Real.pi):K y=K2 S y:=by
    unfold K
    linarith [curvature_sum S P hJ hlam T h e (Real.pi/2,y) ⟨mid_in.1,hy⟩]
  have g2(y:ℝ)(hy:y∈Ioo 0 Real.pi):deriv (deriv (g S)) y= -K y*g S y:=by
    rw [K_eq y hy]
    unfold K2
    field_simp [(g_pos S hy).ne']
  have Kd(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt K (-6*k*d*g S y) y:=by
    have p:(Real.pi/2,y)∈Exterior:=⟨mid_in.1,hy⟩
    have D:=((sliceY_hasDeriv (R_smooth S) (Real.pi/2) y).const_mul (6*k)).sub_const (K1 S (Real.pi/2))
    have H:6*k*orbD 1 (R S) (Real.pi/2,y)= -6*k*d*g S y:=by
      rw [(h _ p).2,←(norm_separation S P hJ hlam T _ p).2]
      ring
    rwa [H] at D
  let W:=fun y=>deriv (g S) y^2+K y*(g S y)^2
  have ds:ContDiff ℝ ∞ (deriv (g S)):=(contDiff_infty_iff_deriv.mp (g_smooth S)).2
  have Wc:Continuous W:=(ds.continuous.pow 2).add (Ks.continuous.mul ((g_smooth S).continuous.pow 2))
  have Wd(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt W (-6*k*d*(g S y)^3) y:=by
    have a:HasDerivAt (g S) (deriv (g S) y) y:=((g_smooth S).differentiable (by simp) y).hasDerivAt
    have b:HasDerivAt (deriv (g S)) (-K y*g S y) y:=by
      rw [←g2 y hy]
      exact (ds.differentiable (by simp) y).hasDerivAt
    have f:HasDerivAt W _ y:=(b.pow 2).add ((Kd y hy).mul (a.pow 2))
    convert f using 1; ring
  have W0:W 0=1:=by unfold W;rw [(g_ends S).1,(g_end_rates S).1];norm_num
  have Wπ:W Real.pi=1:=by unfold W;rw [(g_ends S).2,(g_end_rates S).2];norm_num
  have hc:Continuous (fun y=>-6*k*d*(g S y)^3):=continuous_const.mul ((g_smooth S).continuous.pow 3)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le Wc.continuousOn Wd
    (hc.intervalIntegrable 0 Real.pi)
  rw [W0,Wπ,sub_self,intervalIntegral.integral_const_mul] at H
  have ip:0<∫y in (0:ℝ)..Real.pi,(g S y)^3:=by
    apply intervalIntegral.integral_pos Real.pi_pos
    · exact ((g_smooth S).continuous.pow 3).continuousOn
    · intro y hy
      rcases eq_or_lt_of_le hy.2 with e|e
      · rw [e,(g_ends S).2];norm_num
      · exact (pow_pos (g_pos S ⟨hy.1,e⟩) _).le
    · exact ⟨Real.pi/2,Ioo_subset_Icc_self mid_in.2,pow_pos (g_pos S mid_in.2) _⟩
  have d0:d=0:=by
    have H':(-6*k)*d=0:=(mul_eq_zero.mp H).resolve_right ip.ne'
    exact (mul_eq_zero.mp H').resolve_left (mul_ne_zero (by norm_num) k0)
  have dz(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt K 0 y:=by simpa [d0] using Kd y hy
  obtain ⟨κ,hκ⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun y hy=>(dz y hy).differentiableAt.differentiableWithinAt) (fun y hy=>(dz y hy).deriv)
  have gODE(y:ℝ)(hy:y∈Ioo 0 Real.pi):deriv (deriv (g S)) y= (-κ)*g S y:=by rw [g2 y hy,hκ y hy]
  obtain ⟨_,A,A0,hA⟩:=positive_dirichlet_sine (g_smooth S) (g_ends S).1 (g_ends S).2 (fun y hy=>g_pos S hy) gODE
  have hd:EqOn (deriv (g S)) (fun y=>A*Real.cos y) (Ioo 0 Real.pi):=by
    intro y hy
    have ev:g S=ᶠ[𝓝 y] fun z=>A*Real.sin z:=by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hA z (Ioo_subset_Icc_self hz)
    rw [ev.deriv_eq,((Real.hasDerivAt_sin y).const_mul A).deriv]
  have hdc:EqOn (deriv (g S)) (fun y=>A*Real.cos y) (Icc 0 Real.pi):=
    hd.of_subset_closure ds.continuous.continuousOn (continuous_const.mul Real.continuous_cos).continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
  have A1:A=1:=by
    have E:=hdc (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    change deriv (g S) 0=A*Real.cos 0 at E
    rw [(g_end_rates S).1,Real.cos_zero,mul_one] at E
    exact E.symm
  exact ⟨d0,fun y hy=>by simpa [A1] using hA y hy⟩

def radius (x:ℝ):ℝ:=Real.exp (S.a (x,Real.pi/2))
theorem radius_smooth:ContDiff ℝ ∞ (radius S):=
  (Real.contDiff_exp.comp S.a_smooth).comp (contDiff_id.prodMk contDiff_const)
theorem radius_pos(x:ℝ):0<radius S x:=Real.exp_pos _

theorem a_separated {c d:ℝ}
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 (R S) p= -c*R S p*S.U p ∧
      orbD 1 (R S) p= -d*R S p*S.V p)(d0:d=0)
    (p:OrbitPlane)(hp:p∈Exterior):S.a p=S.a (p.1,Real.pi/2):=by
  have Z(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt (fun y=>S.a (p.1,y)) 0 y:=by
    have dz:orbD 1 S.a (p.1,y)=0:=by rw [(R_to_a_gradient S h (p.1,y) ⟨hp.1,hy⟩).2,d0,zero_mul]
    simpa [dz] using sliceY_hasDeriv S.a_smooth p.1 y
  obtain ⟨k,hk⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun y hy=>(Z y hy).differentiableAt.differentiableWithinAt) (fun y hy=>(Z y hy).deriv)
  exact (hk p.2 hp.2).trans (hk (Real.pi/2) mid_in.2).symm

include hJ hlam in
theorem separated_metric (T:Transport S P){c d:ℝ}
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 (R S) p= -c*R S p*S.U p ∧
      orbD 1 (R S) p= -d*R S p*S.V p)(d0:d=0)
    (gSin:∀y∈Icc 0 Real.pi,g S y=Real.sin y)(p:OrbitPlane)(hp:p∈Exterior):
    Real.exp (S.a p)=radius S p.1 ∧
      S.U p=radius S p.1*f S p.1 ∧ S.V p=radius S p.1*Real.sin p.2:=by
  have a:=a_separated S h d0 p hp
  have es:Real.exp (S.a p)=radius S p.1:=by unfold radius; rw [a]
  obtain ⟨u,v⟩:=norm_separation S P hJ hlam T p hp
  refine ⟨es,?_,?_⟩
  · rw [←es,←u]
    unfold R
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  · rw [←es,←gSin p.2 (Ioo_subset_Icc_self hp.2),←v]
    unfold R
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD

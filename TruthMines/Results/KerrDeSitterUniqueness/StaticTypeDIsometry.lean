/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDCoordinateMap
import Mathlib.Tactic

/-! The actual static source metric equals the pullback of the
appropriate frozen metric by an equivariant global isometry.
All horizon invariants are evaluated from the original fields. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
open TypeD

variable (S:Space){c:ℝ}(A:StaticData S c)
variable (P:ReducedConformalRouthianPackage S)(hJ:P.J=0)

def shift:ℝ:=S.drag mid

include A in
theorem source_metric (q:Vec4)(hq:q∈exteriorRectDomain4):
    S.metric4 q=circularMetricSqMat4 ((lapse S (q 2))^2)
      ((radius S (q 2)*Real.sin (q 3))^2) (shift S) ((radius S (q 2))^2*S.μ^2)
      ((radius S (q 2))^2):=by
  let p:OrbitPlane:=(q 2,q 3)
  have hp:p∈Exterior:=hq
  change circularMetricSqMat4 ((S.U p)^2) ((S.V p)^2) (S.drag p)
    (Real.exp (2*S.a p)*S.μ^2) (Real.exp (2*S.a p))=_
  rw [A.U_eq p hp,A.V_eq p hp,A.shift_eq p hp,two_mul,Real.exp_add,A.exp_a p hp,←sq]
  rfl

include A in
theorem closed_area_density (p:OrbitPlane)(hp:p∈closedOrbitRect2):
    S.V p*Real.exp (S.a p)=(radius S p.1)^2*Real.sin p.2:=by
  have lhs:Continuous (fun p:OrbitPlane=>S.V p*Real.exp (S.a p)):=
    (V_smooth S).continuous.mul (Real.continuous_exp.comp S.a_smooth.continuous)
  have rhs:Continuous (fun p:OrbitPlane=>(radius S p.1)^2*Real.sin p.2):=
    (((radius_smooth S).continuous.comp continuous_fst).pow 2).mul (Real.continuous_sin.comp continuous_snd)
  have e:EqOn (fun p:OrbitPlane=>S.V p*Real.exp (S.a p))
      (fun p:OrbitPlane=>(radius S p.1)^2*Real.sin p.2) Exterior:=by
    intro p hp
    change S.V p*Real.exp (S.a p)=(radius S p.1)^2*Real.sin p.2
    rw [A.V_eq p hp,A.exp_a p hp]
    ring
  have cl:closure Exterior=closedOrbitRect2:=by unfold Exterior closedOrbitRect2; rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact e.of_subset_closure lhs.continuousOn rhs.continuousOn (cl ▸ subset_closure) (cl ▸ subset_rfl) hp

include A in
theorem areas : S.horizonAreaLeft=4*Real.pi*(radius S 0)^2 ∧
    S.horizonAreaRight=4*Real.pi*(radius S Real.pi)^2:=by
  have eval(x:ℝ)(hx:x∈Icc 0 Real.pi):
      2*Real.pi*∫y in (0:ℝ)..Real.pi,S.V (x,y)*Real.exp (S.a (x,y))=4*Real.pi*(radius S x)^2:=by
    have eq:EqOn (fun y=>S.V (x,y)*Real.exp (S.a (x,y))) (fun y=>(radius S x)^2*Real.sin y)
        (Icc 0 Real.pi):=fun y hy=>closed_area_density S A (x,y) ⟨hx,hy⟩
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le Real.pi_pos.le]; exact eq)]
    rw [intervalIntegral.integral_const_mul,integral_sin,Real.cos_zero,Real.cos_pi]
    ring
  exact ⟨eval 0 ⟨le_rfl,Real.pi_pos.le⟩,eval Real.pi ⟨Real.pi_pos.le,le_rfl⟩⟩

include A hJ in
theorem sds_area_invariants(c0:c≠0):
    S.horizonAreaLeft≠S.horizonAreaRight ∧
    min S.horizonAreaLeft S.horizonAreaRight=(sdsModel S A P hJ c0).blackHoleArea ∧
    max S.horizonAreaLeft S.horizonAreaRight=(sdsModel S A P hJ c0).cosmologicalArea:=by
  obtain ⟨L,R⟩:=areas S A
  have n:radius S 0≠radius S Real.pi:=radius_end_ne S A c0
  have px:=radius_pos S 0
  have py:=radius_pos S Real.pi
  have ne0:4*Real.pi*(radius S 0)^2≠4*Real.pi*(radius S Real.pi)^2:=by
    intro e
    apply n
    have e':(radius S 0)^2=(radius S Real.pi)^2:=mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_pos.ne') e
    nlinarith
  rw [L,R]
  refine ⟨ne0,?_,?_⟩
  · change min (4*Real.pi*(radius S 0)^2) (4*Real.pi*(radius S Real.pi)^2)=4*Real.pi*((rb S)^2+0^2)/kdsXiScalar S.Λ 0
    unfold rb kdsXiScalar
    rcases le_total (radius S 0) (radius S Real.pi) with h|h
    · have e:4*Real.pi*(radius S 0)^2≤4*Real.pi*(radius S Real.pi)^2:=mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      rw [min_eq_left h,min_eq_left e];ring
    · have e:4*Real.pi*(radius S Real.pi)^2≤4*Real.pi*(radius S 0)^2:=mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      rw [min_eq_right h,min_eq_right e];ring
  · change max (4*Real.pi*(radius S 0)^2) (4*Real.pi*(radius S Real.pi)^2)=4*Real.pi*((rc S)^2+0^2)/kdsXiScalar S.Λ 0
    unfold rc kdsXiScalar
    rcases le_total (radius S 0) (radius S Real.pi) with h|h
    · have e:4*Real.pi*(radius S 0)^2≤4*Real.pi*(radius S Real.pi)^2:=mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      rw [max_eq_right h,max_eq_right e];ring
    · have e:4*Real.pi*(radius S Real.pi)^2≤4*Real.pi*(radius S 0)^2:=mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      rw [max_eq_left h,max_eq_left e];ring

include A hJ in
theorem sds_target (c0:c≠0)(q:Vec4)(hq:q∈exteriorRectDomain4):
    kerrDeSitterMetric4 (sdsModel S A P hJ c0)
      (coordMap |c|⁻¹ (shift S) (radius S) Real.cos q)=
      circularMetricSqMat4 (c^2*(lapse S (q 2))^2) ((radius S (q 2)*Real.sin (q 3))^2) 0
        ((c^2*(lapse S (q 2))^2)⁻¹) ((radius S (q 2))^2/(Real.sin (q 3))^2):=by
  let r:=radius S (q 2)
  let L:=lapse S (q 2)
  let co:=Real.cos (q 3)
  let si:=Real.sin (q 3)
  have r0:r≠0:=(radius_pos S _).ne'
  have l0:L≠0:=(lapse_pos S hq.1).ne'
  have si0:si≠0:=(Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne'
  have trig:1-co^2=si^2:=by dsimp [co,si];linarith [Real.sin_sq_add_cos_sq (q 3)]
  have hd:=sds_delta S A P hJ c0 (q 2) hq.1
  have D:kdsDeltaRScalar S.Λ (mass S c 0) 0 r=r^2*c^2*L^2:=hd
  change circularMetricSqMat4
    (kdsDeltaRScalar S.Λ (mass S c 0) 0 r*(1+S.Λ/3*0^2*co^2)*(r^2+0^2*co^2)/
      (kdsXiScalar S.Λ 0^2*((r^2+0^2)^2*(1+S.Λ/3*0^2*co^2)-0^2*(1-co^2)*kdsDeltaRScalar S.Λ (mass S c 0) 0 r)))
    ((1-co^2)*((r^2+0^2)^2*(1+S.Λ/3*0^2*co^2)-0^2*(1-co^2)*kdsDeltaRScalar S.Λ (mass S c 0) 0 r)/
      (kdsXiScalar S.Λ 0^2*(r^2+0^2*co^2)))
    (0*((S.Λ/3)*(r^2+0^2)*(r^2+0^2*co^2)+2*mass S c 0*r)/
      ((r^2+0^2)^2*(1+S.Λ/3*0^2*co^2)-0^2*(1-co^2)*kdsDeltaRScalar S.Λ (mass S c 0) 0 r))
    ((r^2+0^2*co^2)/kdsDeltaRScalar S.Λ (mass S c 0) 0 r)
    ((r^2+0^2*co^2)/((1-co^2)*(1+S.Λ/3*0^2*co^2)))=_
  rw [D,trig]
  norm_num [kdsXiScalar]
  congr 1 <;> field_simp [r0,l0,c0,si0] <;> try ring
  change 1=L^2*L⁻¹^2
  field_simp [l0]

include A hJ in
theorem sds_pullback(c0:c≠0)(q:Vec4)(hq:q∈exteriorRectDomain4):
    pullbackSym2_4 (coordMap |c|⁻¹ (shift S) (radius S) Real.cos)
      (kerrDeSitterMetric4 (sdsModel S A P hJ c0)) q=S.metric4 q:=by
  rw [source_metric S A q hq]
  unfold pullbackSym2_4
  rw [coordMap_jacobian _ _ (radius_smooth S) Real.contDiff_cos,
    sds_target S A P hJ c0 q hq]
  unfold circularMetricSqMat4
  simp only [mul_zero,zero_pow (by decide: (2:ℕ)≠0),add_zero,neg_zero]
  rw [cyclic_diagonal_matrix_pullback,radius_rate S A (q 2) hq.1,Real.deriv_cos]
  have l0: lapse S (q 2)≠0:=(lapse_pos S hq.1).ne'
  have s0:(Real.sin (q 3))≠0:=(Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne'
  have abs0:|c|≠0:=abs_ne_zero.mpr c0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two] <;>
    field_simp [c0,abs0,l0,s0]; nlinarith [sq_abs c]

include A hJ in
theorem sds_isometry(c0:c≠0):
    Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S (sdsModel S A P hJ c0)):=by
  have H:=static_isometry S |c|⁻¹ (shift S) (rb S) (rc S) (inv_pos.mpr (abs_pos.mpr c0))
    (radius_smooth S) Real.contDiff_cos (radius_bijOn S A c0) cos_bijOn
    (radius_deriv_ne S A c0) (fun x hx=>by rw [Real.deriv_cos];exact (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)).ne)
    _ (sds_pullback S A P hJ c0)
  have e:targetRect (rb S) (rc S)=kdsBLDomain4 (sdsModel S A P hJ c0):=by
    ext q; simp [targetRect,kdsBLDomain4,sdsModel,and_assoc]
  rw [e] at H
  exact H

include A hJ in
theorem nariai_area_invariants(c0:c=0):
    S.horizonAreaLeft=(staticNariaiModel S).horizonArea ∧ S.horizonAreaRight=(staticNariaiModel S).horizonArea:=by
  obtain ⟨L,R⟩:=areas S A
  rw [L,R,radius_constant_zero S A c0 Real.pi ⟨Real.pi_pos.le,le_rfl⟩]
  simp only [KerrNariaiParams.horizonArea,staticNariaiModel]
  have e:=zero_radius_scale S A P hJ c0
  constructor <;> norm_num <;> field_simp [S.Λ_pos.ne'] <;> nlinarith

include A hJ in
theorem nariai_target (c0:c=0) (s B:ℝ)(q:Vec4)(hq:q∈exteriorRectDomain4):
    kerrNariaiMetric4 (staticNariaiModel S) (coordMap s B id Real.cos q)=
      circularMetricSqMat4 (S.Λ*(Real.sin (q 2))^2)
        ((radius S 0*Real.sin (q 3))^2) 0 ((radius S 0)^2) ((radius S 0)^2/(Real.sin (q 3))^2):=by
  have trig:1-(Real.cos (q 3))^2=(Real.sin (q 3))^2:=by linarith [Real.sin_sq_add_cos_sq (q 3)]
  have hr: (radius S 0)^2=1/S.Λ:=by
    apply (eq_div_iff S.Λ_pos.ne').mpr
    linarith [zero_radius_scale S A P hJ c0]
  have hs:Real.sin (q 3)≠0:=(Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne'
  unfold kerrNariaiMetric4
  norm_num [staticNariaiModel,coordMap,trig,hr]
  congr 1 <;> field_simp [S.Λ_pos.ne',hs]
  exact (zero_radius_scale S A P hJ c0).symm

include A hJ in
theorem nariai_pullback(c0:c=0){L:ℝ}(hL:∀x∈Icc 0 Real.pi,lapse S x=L*Real.sin x)
    (q:Vec4)(hq:q∈exteriorRectDomain4):
    pullbackSym2_4 (coordMap (L*radius S 0) (shift S) id Real.cos)
      (kerrNariaiMetric4 (staticNariaiModel S)) q=S.metric4 q:=by
  have hr:=zero_radius_scale S A P hJ c0
  have hμ: S.μ=1 := (zero_lapse_sine S A P hJ c0).1
  have hc:=radius_constant_zero S A c0 (q 2) (Ioo_subset_Icc_self hq.1)
  have hs:Real.sin (q 3)≠0:=(Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne'
  rw [source_metric S A q hq,hL _ (Ioo_subset_Icc_self hq.1),hc,hμ]
  unfold pullbackSym2_4
  rw [coordMap_jacobian _ _ contDiff_id Real.contDiff_cos,nariai_target S A P hJ c0 _ _ q hq]
  unfold circularMetricSqMat4
  simp only [mul_zero,zero_pow (by decide: (2:ℕ)≠0),add_zero,neg_zero]
  rw [cyclic_diagonal_matrix_pullback,Real.deriv_cos,deriv_id]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two] <;> field_simp [hs]
  linear_combination -(L^2*(Real.sin (q 2))^2)*hr

include A hJ in
theorem nariai_isometry(c0:c=0):
    Nonempty (IsEquivariantlyIsometricToKerrNariai4 S (staticNariaiModel S)):=by
  obtain ⟨_,L,L0,hL⟩:=zero_lapse_sine S A P hJ c0
  have br:BijOn id (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi):=bijOn_id _
  exact static_isometry S (L*radius S 0) (shift S) 0 Real.pi (mul_pos L0 (radius_pos S 0))
    contDiff_id Real.contDiff_cos br cos_bijOn (fun x _=>by simp)
    (fun x hx=>by rw [Real.deriv_cos];exact (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)).ne)
    _ (nariai_pullback S A P hJ c0 hL)

theorem static_classification (S:Space)(P:ReducedConformalRouthianPackage S)(hJ:P.J=0):
    (∃ M:SubextremalKerrDeSitterParams,M.a=0 ∧ Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M) ∧
      M.Λ=S.Λ ∧ min S.horizonAreaLeft S.horizonAreaRight=M.blackHoleArea ∧
      max S.horizonAreaLeft S.horizonAreaRight=M.cosmologicalArea ∧ M.komarAngularMomentum=P.J ∧
      S.horizonAreaLeft≠S.horizonAreaRight) ∨
    (∃ N:KerrNariaiParams,N.s_p=0 ∧ Nonempty (IsEquivariantlyIsometricToKerrNariai4 S N) ∧
      N.Λ=S.Λ ∧ S.horizonAreaLeft=N.horizonArea ∧ S.horizonAreaRight=N.horizonArea ∧
      N.komarAngularMomentum=|P.J|):=by
  obtain ⟨c,A⟩:=static_data S P hJ
  by_cases c0:c=0
  · right
    obtain ⟨l,r⟩:=nariai_area_invariants S A P hJ c0
    exact ⟨staticNariaiModel S,rfl,nariai_isometry S A P hJ c0,rfl,l,r,by simp [staticNariaiModel,KerrNariaiParams.komarAngularMomentum,hJ]⟩
  · left
    obtain ⟨ne,l,r⟩:=sds_area_invariants S A P hJ c0
    exact ⟨sdsModel S A P hJ c0,rfl,sds_isometry S A P hJ c0,rfl,l,r,
      by simp [sdsModel,SubextremalKerrDeSitterParams.komarAngularMomentum,hJ],ne⟩

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD

/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDRadial
public import TruthMines.Results.KerrDeSitterUniqueness.SmoothCarterCoordinateInverse
import Mathlib.Tactic

/-! The actual static radial first integral has exactly the two
required positive horizon roots if the radius is nonconstant.
At constant radius the genuine positive lapse is a sine and the
metric parameter is the static Nariai member. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
open TypeD
variable (S:Space){c:ℝ}(A:StaticData S c)

include A in
theorem radius_deriv_ne (c0:c≠0)(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    deriv (radius S) x≠0:=by
  rw [radius_rate S A x hx]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero S.μ_pos.ne' c0) (radius_pos S x).ne') (lapse_pos S hx).ne'

include A in
theorem radius_order (c0:c≠0):
    StrictMonoOn (radius S) (Icc 0 Real.pi) ∨ StrictAntiOn (radius S) (Icc 0 Real.pi):=by
  rcases lt_or_gt_of_ne c0 with cn|cp
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) Real.pi) (radius_smooth S).continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [radius_rate S A x hx]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg S.μ_pos cn)
      (radius_pos S x)) (lapse_pos S hx)
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) Real.pi) (radius_smooth S).continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [radius_rate S A x hx]
    exact mul_pos (mul_pos (mul_pos S.μ_pos cp) (radius_pos S x)) (lapse_pos S hx)

include A in
theorem radius_end_ne (c0:c≠0):radius S 0≠radius S Real.pi:=by
  have x0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have xπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  rcases radius_order S A c0 with h|h
  · exact (h x0 xπ Real.pi_pos).ne
  · exact (h x0 xπ Real.pi_pos).ne'

def rb : ℝ:=min (radius S 0) (radius S Real.pi)
def rc : ℝ:=max (radius S 0) (radius S Real.pi)
theorem rb_pos:0<rb S:=lt_min (radius_pos S 0) (radius_pos S Real.pi)
include A in
theorem rb_lt_rc (c0:c≠0):rb S<rc S:=by
  unfold rb rc
  rcases lt_or_gt_of_ne (radius_end_ne S A c0) with h|h
  · rw [min_eq_left h.le,max_eq_right h.le];exact h
  · rw [min_eq_right h.le,max_eq_left h.le];exact h

include A in
theorem radius_bijOn (c0:c≠0):BijOn (radius S) (Ioo 0 Real.pi) (Ioo (rb S) (rc S)):=by
  have x0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have xπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  rcases radius_order S A c0 with h|h
  · have hlt:=h x0 xπ Real.pi_pos
    have img:radius S '' Ioo 0 Real.pi=Ioo (rb S) (rc S):=by
      unfold rb rc
      rw [(radius_smooth S).continuous.continuousOn.image_Ioo_of_strictMonoOn Real.pi_pos.le h,
        min_eq_left hlt.le,max_eq_right hlt.le]
    exact ⟨fun x hx=>img ▸ mem_image_of_mem _ hx,h.injOn.mono Ioo_subset_Icc_self,fun y hy=>img.symm ▸ hy⟩
  · have hlt:=h x0 xπ Real.pi_pos
    have img:radius S '' Ioo 0 Real.pi=Ioo (rb S) (rc S):=by
      unfold rb rc
      rw [(radius_smooth S).continuous.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le h,
        min_eq_right hlt.le,max_eq_left hlt.le]
    exact ⟨fun x hx=>img ▸ mem_image_of_mem _ hx,h.injOn.mono Ioo_subset_Icc_self,fun y hy=>img.symm ▸ hy⟩

variable (P:ReducedConformalRouthianPackage S)(hJ:P.J=0)

include A hJ in
theorem mass_ends:
    mass S c 0=rb S/2*(1-S.Λ*(rb S)^2/3) ∧
      mass S c 0=rc S/2*(1-S.Λ*(rc S)^2/3):=by
  have eq:=mass_constant S A P hJ Real.pi (show Real.pi∈Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩)
  have e0:mass S c 0=radius S 0/2*(1-S.Λ*(radius S 0)^2/3):=by
    unfold mass; rw [(lapse_ends S).1]; ring
  have eπ:mass S c 0=radius S Real.pi/2*(1-S.Λ*(radius S Real.pi)^2/3):=by
    rw [←eq]; unfold mass; rw [(lapse_ends S).2];ring
  unfold rb rc
  rcases le_total (radius S 0) (radius S Real.pi) with h|h
  · rw [min_eq_left h,max_eq_right h]; exact ⟨e0,eπ⟩
  · rw [min_eq_right h,max_eq_left h]; exact ⟨eπ,e0⟩

include A hJ in
theorem mass_pos (c0:c≠0):0<mass S c 0:=by
  obtain ⟨e,f⟩:=mass_ends S A P hJ
  have b0:=rb_pos S
  have bc:=rb_lt_rc S A c0
  have cpos:0<rc S:=b0.trans bc
  have H:(rc S-rb S)*(1-S.Λ/3*((rb S)^2+rb S*rc S+(rc S)^2))=0:=by
    linear_combination -2*(f-e)
  have K:1-S.Λ/3*((rb S)^2+rb S*rc S+(rc S)^2)=0:=
    (mul_eq_zero.mp H).resolve_left (sub_pos.mpr bc).ne'
  have E:mass S c 0=S.Λ*rb S*rc S*(rb S+rc S)/6:=by
    linear_combination e+(rb S/2)*K
  rw [E]
  exact div_pos (mul_pos (mul_pos (mul_pos S.Λ_pos b0) cpos) (add_pos b0 cpos)) (by norm_num)

include A hJ in
def sdsModel (c0:c≠0):SubextremalKerrDeSitterParams where
  Λ:=S.Λ
  M:=mass S c 0
  a:=0
  r_m:=0
  r_b:=rb S
  r_c:=rc S
  Λ_pos:=S.Λ_pos
  M_pos:=mass_pos S A P hJ c0
  r_m_nonneg:=le_rfl
  r_m_lt_r_b:=rb_pos S
  r_b_lt_r_c:=rb_lt_rc S A c0
  root_m:=by simp [kdsDeltaRScalar]
  root_b:=by
    unfold kdsDeltaRScalar
    linear_combination -2*rb S*(mass_ends S A P hJ).1
  root_c:=by
    unfold kdsDeltaRScalar
    linear_combination -2*rc S*(mass_ends S A P hJ).2

include A hJ in
theorem sds_delta (c0:c≠0)(x:ℝ)(hx:x∈Ioo 0 Real.pi):
    kdsDeltaRScalar (sdsModel S A P hJ c0).Λ (sdsModel S A P hJ c0).M
      (sdsModel S A P hJ c0).a (radius S x)=
      (radius S x)^2*c^2*(lapse S x)^2:=by
  have E:=mass_constant S A P hJ x (Ioo_subset_Icc_self hx)
  unfold mass at E
  change kdsDeltaRScalar S.Λ (mass S c 0) 0 (radius S x)=_
  unfold kdsDeltaRScalar mass
  linear_combination 2*radius S x*E

include A in
theorem radius_constant_zero (c0:c=0):
    ∀x∈Icc 0 Real.pi,radius S x=radius S 0:=by
  have d(x:ℝ)(hx:x∈Ioo 0 Real.pi):deriv (radius S) x=0:=by rw [radius_rate S A x hx,c0,mul_zero,zero_mul,zero_mul]
  obtain ⟨k,hk⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun x _=>((radius_smooth S).differentiable (by simp) x).differentiableWithinAt) d
  have hk':EqOn (radius S) (fun _=>k) (Ioo 0 Real.pi):=fun x hx=>hk x hx
  have e:EqOn (radius S) (fun _=>k) (Icc 0 Real.pi):=hk'.of_subset_closure
    (radius_smooth S).continuous.continuousOn continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo Real.pi_pos.ne])
  intro x hx
  exact (e hx).trans (e ⟨le_rfl,Real.pi_pos.le⟩).symm

include A hJ in
theorem zero_radius_scale(c0:c=0):S.Λ*(radius S 0)^2=1:=by
  have h:=radial_first_order S A P hJ (Real.pi/2) mid_in.1
  rw [c0,radius_constant_zero S A c0 (Real.pi/2) (Ioo_subset_Icc_self mid_in.1)] at h
  simpa using h

include A hJ in
theorem zero_lapse_sine(c0:c=0):
    S.μ=1 ∧ ∃L:ℝ,0<L ∧ ∀x∈Icc 0 Real.pi,lapse S x=L*Real.sin x:=by
  have ode(x:ℝ)(hx:x∈Ioo 0 Real.pi):deriv (deriv (lapse S)) x= -(S.μ^2)*lapse S x:=by
    have e:=radial_eqU S A P hJ x hx
    have r:=radius_constant_zero S A c0 x (Ioo_subset_Icc_self hx)
    have d:=radius_rate S A x hx
    rw [c0,mul_zero,zero_mul,zero_mul] at d
    rw [d,r,zero_radius_scale S A P hJ c0] at e
    simp only [mul_zero,zero_div,add_zero,one_mul] at e
    apply mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero S.μ_pos.ne'))
    have e':S.μ⁻¹^2*deriv (deriv (lapse S)) x= -lapse S x:=by linarith
    rw [e']
    field_simp [S.μ_pos.ne']

  obtain ⟨h,L,L0,hL⟩:=positive_dirichlet_sine (lapse_smooth S) (lapse_ends S).1 (lapse_ends S).2
    (fun x hx=>lapse_pos S hx) ode
  have e:(S.μ-1)*(S.μ+1)=0:=by nlinarith [h]
  have k:= (mul_eq_zero.mp e).resolve_right (by linarith [S.μ_pos] : S.μ+1≠0)
  exact ⟨by linarith,L,L0,hL⟩

def staticNariaiModel:KerrNariaiParams where
  Λ:=S.Λ
  s_p:=0
  Λ_pos:=S.Λ_pos
  s_p_nonneg:=le_rfl
  sub_ultracold:=by
    have e:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have h:=Real.sqrt_nonneg 3
    norm_num
    nlinarith

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSignedSourceSup
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! # Weighted flat half-plane Green kernel on a half-disk

Only the explicit scalar kernel and its actual restricted area
integrals are used here. Its ratio-weighted logarithmic bound
gives the uniform conjugate moment estimate and the small-radius
Hölder factor. No Green representation for a geometric density
or comparison theorem for such a density is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def flatUpperHalfDisk (R:ℝ) : Set Plane := ball 0 R ∩ {z|0<z 1}

def flatHalfPlaneGreen (z ζ:Plane) : ℝ :=
  (1/(4*Real.pi))*Real.log (1+4*(z 1)*(ζ 1)/‖z-ζ‖^2)

def flatHalfPlaneGreenRatio (z ζ:Plane) : ℝ :=
  (ζ 1/z 1)*flatHalfPlaneGreen z ζ

theorem flatUpperHalfDisk_measurable (R:ℝ):
    MeasurableSet (flatUpperHalfDisk R):=
  measurableSet_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).measurableSet

theorem flatHalfPlaneGreenRatio_measurable (z:Plane):
    Measurable (flatHalfPlaneGreenRatio z):=by
  unfold flatHalfPlaneGreenRatio flatHalfPlaneGreen
  fun_prop

private theorem flatUpperHalfDisk_pos {R:ℝ}{z:Plane}(hz:z∈flatUpperHalfDisk R):0<z 1:=hz.2

private theorem flatUpperHalfDisk_coord_le {R:ℝ}{z:Plane}(hz:z∈flatUpperHalfDisk R):z 1≤R:=by
  have H:|z 1|≤‖z‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (1:Fin 2)
  exact (le_abs_self _).trans (H.trans (mem_ball_zero_iff.mp hz.1).le)

private theorem flatUpperHalfDisk_sub_ball {R:ℝ}{z:Plane}(hz:z∈flatUpperHalfDisk R):
    flatUpperHalfDisk R⊆ball z (2*R):=by
  intro y hy
  apply mem_ball.mpr
  have H:=dist_triangle y (0:Plane) z
  rw [dist_comm (0:Plane) z] at H
  have h1:=mem_ball.mp hy.1
  have h2:=mem_ball.mp hz.1
  linarith

/-- The actual weighted kernel bound (4.17). The native real value
on the diagonal is zero, a harmless choice of representative at
that single point. -/
theorem flatHalfPlaneGreenRatio_bound {R:ℝ}(hR:0<R)
    {z ζ:Plane}(hz:z∈flatUpperHalfDisk R)(hζ:ζ∈flatUpperHalfDisk R):
    0≤flatHalfPlaneGreenRatio z ζ ∧
      flatHalfPlaneGreenRatio z ζ≤(4/Real.pi)*(1+diskLog (2*R) (ζ-z)):=by
  let a:=z 1
  let b:=ζ 1
  let t:=‖z-ζ‖
  have ha:0<a:=hz.2
  have hb:0<b:=hζ.2
  have haR:a≤R:=flatUpperHalfDisk_coord_le hz
  have hbR:b≤R:=flatUpperHalfDisk_coord_le hζ
  have hd:ζ∈ball z (2*R):=flatUpperHalfDisk_sub_ball hz hζ
  have hlog0:0≤diskLog (2*R) (ζ-z):=diskLog_nonneg (by positivity)
    (by simpa [mem_ball,dist_eq_norm] using hd)
  have hπ:=Real.pi_pos
  have hG:0≤Real.log (1+4*a*b/t^2):=Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hK0:0≤flatHalfPlaneGreenRatio z ζ:=by
    change 0≤(b/a)*(1/(4*Real.pi)*Real.log (1+4*a*b/t^2))
    positivity
  refine ⟨hK0,?_⟩
  by_cases hzζ:z=ζ
  · subst ζ
    simp [flatHalfPlaneGreenRatio,flatHalfPlaneGreen,diskLog]
    positivity
  have ht:0<t:=norm_pos_iff.mpr (sub_ne_zero.mpr hzζ)
  have htR:t≤2*R:=by
    have H:=mem_ball.mp hd
    rw [dist_comm,dist_eq_norm] at H
    exact H.le
  have hlog:diskLog (2*R) (ζ-z)=Real.log (2*R/t):=by
    unfold diskLog t
    rw [norm_sub_rev]
  change (b/a)*(1/(4*Real.pi)*Real.log (1+4*a*b/t^2))≤_
  rw [hlog]
  let u:=2*R/t
  have hu:1≤u:=(le_div_iff₀ ht).mpr (by simpa using htR)
  have hu0:0<u:=lt_of_lt_of_le zero_lt_one hu
  have hlogu:0≤Real.log u:=Real.log_nonneg hu
  by_cases hba:b≤2*a
  · have hratio:b/a≤2:=(div_le_iff₀ ha).mpr hba
    have hab:a*b≤R*R:=mul_le_mul haR hbR hb.le hR.le
    have hfrac:4*a*b/t^2≤u^2:=by
      calc
        _≤4*R^2/t^2:=div_le_div_of_nonneg_right (by nlinarith only [hab]) (sq_nonneg _)
        _=u^2:=by dsimp [u]; ring
    have h1:1+4*a*b/t^2≤2*u^2:=by
      nlinarith only [hfrac,one_le_pow₀ hu (n:=2)]
    have hL:Real.log (1+4*a*b/t^2)≤1+2*Real.log u:=by
      calc
        _≤Real.log (2*u^2):=Real.log_le_log (by positivity) h1
        _=Real.log 2+2*Real.log u:=by
          rw [Real.log_mul (by norm_num) (pow_ne_zero _ hu0.ne'),Real.log_pow]
          norm_num
        _≤_:=by linarith [Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)]
    calc
      _≤2*(1/(4*Real.pi)*Real.log (1+4*a*b/t^2)):=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _≤2*(1/(4*Real.pi)*(1+2*Real.log u)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) (by norm_num)
      _=(1+2*Real.log u)/(2*Real.pi):=by ring
      _≤(8*(1+Real.log u))/(2*Real.pi):=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _=(4/Real.pi)*(1+Real.log u):=by ring
  · have habs:|a-b|≤t:=by
      simpa only [a,b,t,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-ζ) (1:Fin 2)
    have hbt:b≤2*t:=by linarith [neg_abs_le (a-b)]
    have hb2:b^2≤(2*t)^2:=(sq_le_sq₀ hb.le (by positivity)).mpr hbt
    have hfrac:b^2/t^2≤4:=(div_le_iff₀ (sq_pos_of_pos ht)).mpr (by nlinarith only [hb2])
    have hL:Real.log (1+4*a*b/t^2)≤4*a*b/t^2:=by
      have H:=Real.log_le_sub_one_of_pos (show 0<1+4*a*b/t^2 by positivity)
      linarith
    calc
      _≤(b/a)*(1/(4*Real.pi)*(4*a*b/t^2)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)
      _=(b^2/t^2)/Real.pi:=by field_simp [ha.ne',ht.ne',hπ.ne']
      _≤4/Real.pi:=div_le_div_of_nonneg_right hfrac hπ.le
      _≤(4/Real.pi)*(1+Real.log u):=by
        exact le_mul_of_one_le_right (by positivity) (by linarith)

/-- Explicit moment constant, independent of the half-disk radius
and the position of the evaluation point. -/
def flatHalfPlaneGreenMomentConstant (q:ℝ):ℝ :=
  (8/Real.pi)^q*(surfaceMass*(2+4*q^q))

theorem flatHalfPlaneGreenMomentConstant_nonneg {q:ℝ}(hq:0<q):
    0≤flatHalfPlaneGreenMomentConstant q:=by
  have H:=surfaceMass_pos
  have hπ:=Real.pi_pos
  unfold flatHalfPlaneGreenMomentConstant
  positivity

private theorem flatHalfPlaneGreenRatio_power_bound {R q:ℝ}(hR:0<R)(hq:0<q)
    {z ζ:Plane}(hz:z∈flatUpperHalfDisk R)(hζ:ζ∈flatUpperHalfDisk R):
    (flatHalfPlaneGreenRatio z ζ)^q≤(8/Real.pi)^q*(1+(diskLog (2*R) (ζ-z))^q):=by
  let k:=flatHalfPlaneGreenRatio z ζ
  let l:=diskLog (2*R) (ζ-z)
  have hπ:=Real.pi_pos
  have hl:0≤l:=diskLog_nonneg (by positivity)
    (by simpa [mem_ball,dist_eq_norm] using flatUpperHalfDisk_sub_ball hz hζ)
  obtain ⟨hk,hkle⟩:=flatHalfPlaneGreenRatio_bound hR hz hζ
  change k^q≤_
  by_cases h:l≤1
  · have H:k≤8/Real.pi:=hkle.trans (by
      calc (4/Real.pi)*(1+l)≤(4/Real.pi)*2:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _=8/Real.pi:=by ring)
    exact (Real.rpow_le_rpow hk H hq.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _)
        (le_add_of_nonneg_right (Real.rpow_nonneg hl _)))
  · have H:k≤(8/Real.pi)*l:=hkle.trans (by
      calc (4/Real.pi)*(1+l)≤(4/Real.pi)*(2*l):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _=(8/Real.pi)*l:=by ring)
    refine (Real.rpow_le_rpow hk H hq.le).trans ?_
    rw [Real.mul_rpow (by positivity) hl]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)

/-- Every finite positive moment of the ratio-weighted logarithmic
kernel is integrable in actual area measure, with an explicit
uniform O(R²) bound. -/
theorem flatHalfPlaneGreenRatio_power_integral {R q:ℝ}(hR:0<R)(hq:0<q)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    IntegrableOn (fun ζ=>flatHalfPlaneGreenRatio z ζ^q) (flatUpperHalfDisk R) ∧
      (∫ ζ in flatUpperHalfDisk R,flatHalfPlaneGreenRatio z ζ^q)≤
        flatHalfPlaneGreenMomentConstant q*R^2:=by
  let D:=flatUpperHalfDisk R
  let K:=fun ζ=>flatHalfPlaneGreenRatio z ζ^q
  let l:=fun ζ=>diskLog (2*R) (ζ-z)^q
  let A:=(8/Real.pi)^q
  let F:=fun ζ=>A*(1+l ζ)
  have hπ:=Real.pi_pos
  have hA:0≤A:=by dsimp [A]; positivity
  have hDm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hsub:D⊆ball z (2*R):=flatUpperHalfDisk_sub_ball hz
  have hlog(ζ:Plane)(hζ:ζ∈ball z (2*R)):0≤diskLog (2*R) (ζ-z):=
    diskLog_nonneg (by positivity) (by simpa [mem_ball,dist_eq_norm] using hζ)
  have hli:IntegrableOn l (ball z (2*R)):=
    integrableOn_ball_translate (diskLog_power_integrableOn (by positivity) hq)
  have h1i:IntegrableOn (fun _:Plane=>(1:ℝ)) (ball z (2*R)):=
    integrableOn_const measure_ball_lt_top.ne
  have hFi:IntegrableOn F (ball z (2*R)):=(h1i.add hli).const_mul A
  have hFn:0≤ᵐ[volume.restrict (ball z (2*R))] F:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    exact mul_nonneg hA (add_nonneg zero_le_one (Real.rpow_nonneg (hlog ζ hζ) _))
  have hKn:0≤ᵐ[volume.restrict D] K:=by
    filter_upwards [ae_restrict_mem hDm] with ζ hζ
    exact Real.rpow_nonneg (flatHalfPlaneGreenRatio_bound hR hz hζ).1 _
  have hle(ζ:Plane)(hζ:ζ∈D):K ζ≤F ζ:=flatHalfPlaneGreenRatio_power_bound hR hq hz hζ
  have hKi:IntegrableOn K D:=by
    apply (hFi.mono_set hsub).mono' ((flatHalfPlaneGreenRatio_measurable z).pow_const q).aestronglyMeasurable
    filter_upwards [hKn,ae_restrict_mem hDm] with ζ hn hζ
    rw [Real.norm_of_nonneg hn]
    exact hle ζ hζ
  have hvol:volume.real (ball z (2*R))=surfaceMass*(2*R)^2/2:=by
    rw [surfaceMass_eq_two_pi,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=1)
      (show Module.finrank ℝ Plane=2*1 by simp)]
    simp [ENNReal.toReal_ofReal,hR.le,Real.pi_nonneg]
    ring
  have hliBound:(∫ ζ in ball z (2*R),l ζ)≤q^q*(surfaceMass*(2*R)^2):=by
    dsimp [l]
    rw [integral_ball_sub_translate (fun y=>diskLog (2*R) y^q)]
    exact diskLog_power_integral_le (by positivity) hq
  refine ⟨hKi,?_⟩
  calc
    _≤∫ ζ in D,F ζ:=setIntegral_mono_on hKi (hFi.mono_set hsub) hDm hle
    _≤∫ ζ in ball z (2*R),F ζ:=setIntegral_mono_set hFi hFn hsub.eventuallySubset
    _=A*(volume.real (ball z (2*R))+∫ ζ in ball z (2*R),l ζ):=by
      dsimp only [F]
      rw [integral_const_mul,integral_add h1i hli,integral_const]
      simp
    _≤A*(surfaceMass*(2*R)^2/2+q^q*(surfaceMass*(2*R)^2)):=
      mul_le_mul_of_nonneg_left (by rw [hvol]; linarith only [hliBound]) hA
    _=flatHalfPlaneGreenMomentConstant q*R^2:=by
      unfold flatHalfPlaneGreenMomentConstant A
      ring

theorem flatHalfPlaneGreenRatio_memLp {R q:ℝ}(hR:0<R)(hq:0<q)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    MemLp (flatHalfPlaneGreenRatio z) (ENNReal.ofReal q) (volume.restrict (flatUpperHalfDisk R)):=by
  apply (integrable_norm_rpow_iff (flatHalfPlaneGreenRatio_measurable z).aestronglyMeasurable
    (by simp [hq]) ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hq.le]
  refine (flatHalfPlaneGreenRatio_power_integral hR hq hz).1.congr ?_
  filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable R)] with ζ hζ
  rw [Real.norm_of_nonneg (flatHalfPlaneGreenRatio_bound hR hz hζ).1]

/-- The actual restricted Lq norm, including the radius factor
which tends to zero at every finite positive q. -/
theorem flatHalfPlaneGreenRatio_lpNorm_bound {R q:ℝ}(hR:0<R)(hq:0<q)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    lpNorm (flatHalfPlaneGreenRatio z) (ENNReal.ofReal q) (volume.restrict (flatUpperHalfDisk R))≤
      (flatHalfPlaneGreenMomentConstant q)^(1/q:ℝ)*R^(2/q:ℝ):=by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hq]) ENNReal.ofReal_ne_top
    (flatHalfPlaneGreenRatio_measurable z).aestronglyMeasurable,ENNReal.toReal_ofReal hq.le]
  have H:(∫ ζ in flatUpperHalfDisk R,‖flatHalfPlaneGreenRatio z ζ‖^q)=
    ∫ ζ in flatUpperHalfDisk R,flatHalfPlaneGreenRatio z ζ^q:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable R)] with ζ hζ
    rw [Real.norm_of_nonneg (flatHalfPlaneGreenRatio_bound hR hz hζ).1]
  rw [H]
  calc
    _≤(flatHalfPlaneGreenMomentConstant q*R^2)^q⁻¹:=
      Real.rpow_le_rpow (setIntegral_nonneg (flatUpperHalfDisk_measurable R) (fun ζ hζ=>
        Real.rpow_nonneg (flatHalfPlaneGreenRatio_bound hR hz hζ).1 _))
        (flatHalfPlaneGreenRatio_power_integral hR hq hz).2 (inv_nonneg.mpr hq.le)
    _=(flatHalfPlaneGreenMomentConstant q)^(1/q:ℝ)*R^(2/q:ℝ):=by
      rw [Real.mul_rpow (flatHalfPlaneGreenMomentConstant_nonneg hq) (sq_nonneg _),
        ←Real.rpow_natCast_mul hR.le 2]
      simp [div_eq_mul_inv]

/-- Conditional Hölder pairing used in the flat half-disc comparison.
The kernel and source are the actual functions on the indicated
half-disc and the measure is restricted planar area. -/
theorem flatHalfPlaneGreenRatio_holder {R p q:ℝ}(hR:0<R)(hpq:p.HolderConjugate q)
    {z:Plane}(hz:z∈flatUpperHalfDisk R)(f:Plane→ℝ)
    (hf:MemLp f (ENNReal.ofReal p) (volume.restrict (flatUpperHalfDisk R)))
    (hf0:0≤ᵐ[volume.restrict (flatUpperHalfDisk R)] f):
    IntegrableOn (fun ζ=>flatHalfPlaneGreenRatio z ζ*f ζ) (flatUpperHalfDisk R) ∧
      (∫ ζ in flatUpperHalfDisk R,flatHalfPlaneGreenRatio z ζ*f ζ)≤
       (flatHalfPlaneGreenMomentConstant q)^(1/q:ℝ)*R^(2/q:ℝ)*
         lpNorm f (ENNReal.ofReal p) (volume.restrict (flatUpperHalfDisk R)):=by
  let μ:=volume.restrict (flatUpperHalfDisk R)
  let k:=flatHalfPlaneGreenRatio z
  have hk:MemLp k (ENNReal.ofReal q) μ:=flatHalfPlaneGreenRatio_memLp hR hpq.symm.pos hz
  have hk0:0≤ᵐ[μ] k:=by
    filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable R)] with ζ hζ
    exact (flatHalfPlaneGreenRatio_bound hR hz hζ).1
  let : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p):=hpq.symm.ennrealOfReal
  have hi:Integrable (fun ζ=>k ζ*f ζ) μ:=hk.integrable_mul hf
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq.symm hk0 hf0 hk hf
  have hfNorm:lpNorm f (ENNReal.ofReal p) μ=(∫ ζ,f ζ^p ∂μ)^(1/p:ℝ):=by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hpq.pos]) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.pos.le,one_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf0] with ζ hζ
    rw [Real.norm_of_nonneg hζ]
  have hkNorm:lpNorm k (ENNReal.ofReal q) μ=(∫ ζ,k ζ^q ∂μ)^(1/q:ℝ):=by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hpq.symm.pos]) ENNReal.ofReal_ne_top hk.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.symm.pos.le,one_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [hk0] with ζ hζ
    rw [Real.norm_of_nonneg hζ]
  rw [← hkNorm,← hfNorm] at H
  exact ⟨hi,H.trans (mul_le_mul_of_nonneg_right
    (flatHalfPlaneGreenRatio_lpNorm_bound hR hpq.symm.pos hz) lpNorm_nonneg)⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end

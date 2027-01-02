/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCutoffIdentity
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneRegularMassLimit
import Mathlib.Tactic

/-! # Unweighted Hölder pairings for the half-plane Green cancellation

The height-divided kernel has the actual inverse-distance
L^q bound for q<2, while the ordinary Green logarithm has
all finite positive moments. Thus no weighted singular-integral
theory is needed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def flatHalfPlaneHeightKernel (z y:Plane):ℝ := flatHalfPlaneGreen z y/y 1

def halfPlaneHeightMoment (R q:ℝ):ℝ :=
  (1/Real.pi)^q*(surfaceMass*((2*R)^(2-q)/(2-q)))

def halfPlaneLogMoment (R q:ℝ):ℝ :=
  (1/Real.pi)^q*((surfaceMass/2)*(2*R)^2+q^q*(surfaceMass*(2*R)^2))

theorem halfPlaneHeightMoment_nonneg {R q:ℝ}(hR:0<R)(_hq:0<q)(hq₂:q<2):
    0≤halfPlaneHeightMoment R q:=by
  unfold halfPlaneHeightMoment
  have H:=surfaceMass_pos
  have J:=sub_pos.mpr hq₂
  positivity

theorem halfPlaneLogMoment_nonneg {R q:ℝ}(hR:0<R)(hq:0<q):
    0≤halfPlaneLogMoment R q:=by
  unfold halfPlaneLogMoment
  have H:=surfaceMass_pos
  positivity

private theorem flatGreen_measurable (z:Plane):Measurable (flatHalfPlaneGreen z):=by
  unfold flatHalfPlaneGreen
  fun_prop

private theorem flatHeight_measurable (z:Plane):Measurable (flatHalfPlaneHeightKernel z):=
  (flatGreen_measurable z).div (PiLp.continuous_apply 2 _ (1:Fin 2)).measurable

theorem flatHalfPlaneHeightKernel_bound {z y:Plane}(hz:0≤z 1)(hy:0<y 1):
    0≤flatHalfPlaneHeightKernel z y ∧ flatHalfPlaneHeightKernel z y≤(1/Real.pi)*‖y-z‖⁻¹:=by
  obtain ⟨h0,h1⟩:=flatHalfPlaneGreen_height_bound hz hy.le
  refine ⟨div_nonneg h0 hy.le,?_⟩
  unfold flatHalfPlaneHeightKernel
  calc
    _≤(y 1/(Real.pi*‖z-y‖))/y 1:=div_le_div_of_nonneg_right h1 hy.le
    _=(1/Real.pi)*‖y-z‖⁻¹:=by
      rw [norm_sub_rev y z]
      by_cases h:z=y
      · subst y;simp
      · field_simp [hy.ne',Real.pi_ne_zero,norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)]

theorem flatHalfPlaneHeightKernel_power_bound {R q:ℝ}(hR:0<R)(hq:0<q)(hq₂:q<2)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    IntegrableOn (fun y=>flatHalfPlaneHeightKernel z y^q) (flatUpperHalfDisk R) ∧
      (∫ y in flatUpperHalfDisk R,flatHalfPlaneHeightKernel z y^q)≤halfPlaneHeightMoment R q:=by
  let D:=flatUpperHalfDisk R
  let F:=fun y:Plane=>(1/Real.pi)^q*‖y-z‖^(-q)
  have hm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hFi:IntegrableOn F (ball z (2*R)):=
    (integrableOn_ball_translate (integrableOn_norm_rpow (show 0<2*R by positivity) hq₂)).const_mul _
  have hFn:∀y:Plane,0≤F y:=by intro y;unfold F;positivity
  have hK0(y:Plane)(hy:y∈D):0≤flatHalfPlaneHeightKernel z y:=
    (flatHalfPlaneHeightKernel_bound hz.2.le hy.2).1
  have hle(y:Plane)(hy:y∈D):flatHalfPlaneHeightKernel z y^q≤F y:=by
    have H:=Real.rpow_le_rpow (hK0 y hy) (flatHalfPlaneHeightKernel_bound hz.2.le hy.2).2 hq.le
    rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr (norm_nonneg _)),←Real.rpow_neg_one,
      ←Real.rpow_mul (norm_nonneg _),neg_one_mul] at H
    exact H
  have hsub:=upperHalfDisk_subset_center_ball hz
  have hKi:IntegrableOn (fun y=>flatHalfPlaneHeightKernel z y^q) D:=by
    apply (hFi.mono_set hsub).mono' ((flatHeight_measurable z).pow_const q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hK0 y hy) _)]
    exact hle y hy
  refine ⟨hKi,?_⟩
  calc
    _≤∫ y in D,F y:=setIntegral_mono_on hKi (hFi.mono_set hsub) hm hle
    _≤∫ y in ball z (2*R),F y:=setIntegral_mono_set hFi (Filter.Eventually.of_forall hFn) hsub.eventuallySubset
    _=halfPlaneHeightMoment R q:=by
      unfold F halfPlaneHeightMoment
      rw [integral_const_mul,integral_ball_sub_translate (fun y:Plane=>‖y‖^(-q)) z (2*R),
        integral_norm_rpow (by positivity) hq₂]

theorem flatHalfPlaneGreen_power_bound {R q:ℝ}(hR:0<R)(hq:0<q)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    IntegrableOn (fun y=>flatHalfPlaneGreen z y^q) (flatUpperHalfDisk R) ∧
      (∫ y in flatUpperHalfDisk R,flatHalfPlaneGreen z y^q)≤halfPlaneLogMoment R q:=by
  let D:=flatUpperHalfDisk R
  let l:=fun y:Plane=>diskLog (2*R) (y-z)^q
  let F:=fun y:Plane=>(1/Real.pi)^q*(1+l y)
  have hm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hsub:=upperHalfDisk_subset_center_ball hz
  have hLi:IntegrableOn l (ball z (2*R)):=
    integrableOn_ball_translate (diskLog_power_integrableOn (by positivity) hq)
  have h1i:IntegrableOn (fun _:Plane=>(1:ℝ)) (ball z (2*R)):=
    integrableOn_const measure_ball_lt_top.ne
  have hFi:IntegrableOn F (ball z (2*R)):=(h1i.add hLi).const_mul _
  have hFn:0≤ᵐ[volume.restrict (ball z (2*R))] F:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have h:0≤diskLog (2*R) (y-z):=diskLog_nonneg (by positivity) (by simpa [mem_ball,dist_eq_norm] using hy)
    unfold F l
    positivity
  have hK0(y:Plane)(hy:y∈D):0≤flatHalfPlaneGreen z y:=
    (flatHalfPlaneGreen_height_bound hz.2.le hy.2.le).1
  have hle(y:Plane)(hy:y∈D):flatHalfPlaneGreen z y^q≤F y:=by
    let x:=diskLog (2*R) (y-z)
    have hx:0≤x:=diskLog_nonneg (by positivity)
      (by simpa [mem_ball,dist_eq_norm] using hsub hy)
    have hG:=flatHalfPlaneGreen_log_bound hR hz hy
    by_cases h:x≤1
    · have H:flatHalfPlaneGreen z y≤1/Real.pi:=hG.trans (by
        change (1/(2*Real.pi))*(1+x)≤_
        calc _≤(1/(2*Real.pi))*2:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
             _=_:=by ring)
      exact (Real.rpow_le_rpow (hK0 y hy) H hq.le).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg hx _)))
    · have H:flatHalfPlaneGreen z y≤(1/Real.pi)*x:=hG.trans (by
        change (1/(2*Real.pi))*(1+x)≤_
        calc _≤(1/(2*Real.pi))*(2*x):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
             _=_:=by ring)
      have J:=Real.rpow_le_rpow (hK0 y hy) H hq.le
      rw [Real.mul_rpow (by positivity) hx] at J
      exact J.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hKi:IntegrableOn (fun y=>flatHalfPlaneGreen z y^q) D:=by
    apply (hFi.mono_set hsub).mono' ((flatGreen_measurable z).pow_const q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hK0 y hy) _)]
    exact hle y hy
  refine ⟨hKi,?_⟩
  calc
    _≤∫ y in D,F y:=setIntegral_mono_on hKi (hFi.mono_set hsub) hm hle
    _≤∫ y in ball z (2*R),F y:=setIntegral_mono_set hFi hFn hsub.eventuallySubset
    _=(1/Real.pi)^q*(volume.real (ball z (2*R))+∫ y in ball z (2*R),l y):=by
      unfold F
      rw [integral_const_mul,integral_add h1i hLi,integral_const]
      simp
    _≤halfPlaneLogMoment R q:=by
      unfold halfPlaneLogMoment
      rw [diskVolume_real z (by positivity)]
      apply mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
      unfold l
      rw [integral_ball_sub_translate (fun y=>diskLog (2*R) y^q) z (2*R)]
      exact diskLog_power_integral_le (by positivity) hq

private theorem kernel_pair_of_moment {D:Set Plane}{p q N:ℝ}(hpq:p.HolderConjugate q)
    {K f:Plane→ℝ}(hKm:Measurable K)(hK0:0≤ᵐ[volume.restrict D] K)
    (hKi:IntegrableOn (fun y=>K y^q) D)(hKbound:(∫y in D,K y^q)≤N)
    (hf:MemLp f (ENNReal.ofReal p) (volume.restrict D)):
    IntegrableOn (fun y=>K y*|f y|) D ∧
      (∫ y in D,K y*|f y|)≤N^(1/q:ℝ)*(∫y in D,|f y|^p)^(1/p:ℝ):=by
  let μ:=volume.restrict D
  have hk:MemLp K (ENNReal.ofReal q) μ:=by
    apply (integrable_norm_rpow_iff hKm.aestronglyMeasurable
      (by simp [hpq.symm.pos]) ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal hpq.symm.pos.le]
    refine hKi.congr ?_
    filter_upwards [hK0] with y hy
    rw [Real.norm_of_nonneg hy]
  have hF:MemLp (fun y=>|f y|) (ENNReal.ofReal p) μ:=by simpa [Real.norm_eq_abs] using hf.norm
  let : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p):=hpq.symm.ennrealOfReal
  refine ⟨hk.integrable_mul hF,?_⟩
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq.symm hK0
    (Filter.Eventually.of_forall fun y=>abs_nonneg (f y)) hk hF
  exact H.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg_of_ae (hK0.mono fun _ h=>Real.rpow_nonneg h _))
      hKbound (div_nonneg (by norm_num) hpq.symm.pos.le)) (Real.rpow_nonneg
      (integral_nonneg fun y=>Real.rpow_nonneg (abs_nonneg (f y)) _) _))

theorem flatHalfPlaneHeight_holder {R p q:ℝ}(hR:0<R)(hpq:p.HolderConjugate q)(hq₂:q<2)
    {z:Plane}(hz:z∈flatUpperHalfDisk R){f:Plane→ℝ}
    (hf:MemLp f (ENNReal.ofReal p) (volume.restrict (flatUpperHalfDisk R))):
    IntegrableOn (fun y=>flatHalfPlaneHeightKernel z y*|f y|) (flatUpperHalfDisk R) ∧
      (∫ y in flatUpperHalfDisk R,flatHalfPlaneHeightKernel z y*|f y|)≤
        (halfPlaneHeightMoment R q)^(1/q:ℝ)*(∫y in flatUpperHalfDisk R,|f y|^p)^(1/p:ℝ):=by
  obtain ⟨hi,hb⟩:=flatHalfPlaneHeightKernel_power_bound hR hpq.symm.pos hq₂ hz
  apply kernel_pair_of_moment hpq (flatHeight_measurable z) _ hi hb hf
  filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable R)] with y hy
  exact (flatHalfPlaneHeightKernel_bound hz.2.le hy.2).1

theorem flatHalfPlaneGreen_holder {R p q:ℝ}(hR:0<R)(hpq:p.HolderConjugate q)
    {z:Plane}(hz:z∈flatUpperHalfDisk R){f:Plane→ℝ}
    (hf:MemLp f (ENNReal.ofReal p) (volume.restrict (flatUpperHalfDisk R))):
    IntegrableOn (fun y=>flatHalfPlaneGreen z y*|f y|) (flatUpperHalfDisk R) ∧
      (∫ y in flatUpperHalfDisk R,flatHalfPlaneGreen z y*|f y|)≤
        (halfPlaneLogMoment R q)^(1/q:ℝ)*(∫y in flatUpperHalfDisk R,|f y|^p)^(1/p:ℝ):=by
  obtain ⟨hi,hb⟩:=flatHalfPlaneGreen_power_bound hR hpq.symm.pos hz
  apply kernel_pair_of_moment hpq (flatGreen_measurable z) _ hi hb hf
  filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable R)] with y hy
  exact (flatHalfPlaneGreen_height_bound hz.2.le hy.2.le).1

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end

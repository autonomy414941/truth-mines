/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialMeasure3
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRadialMeasure3
import Mathlib.Tactic

/-! # Thin cylindrical support for the genuine radial measure

The exact polar measure factor is bounded by the thickness of the
normal strip, independently of its longitudinal extent.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Actual Haar measure under the radial projection, with the
circular factor bounded by the normal thickness. -/
theorem radialFlatPoint3_thin_lintegral_le {g:E₂→ℝ≥0∞}
    (hg:Measurable g){ε:ℝ}(_hε:0<ε)
    (hsupp:∀z:E₂,ε<z 0→g z=0):
    (∫⁻ z,g (radialFlatPoint3 z))≤
      ENNReal.ofReal (2*Real.pi*ε)*(∫⁻ z,g z):=by
  let F:=fun p:E₂×ℝ=>g (microscopicEuclidean (‖p.1‖,p.2))
  have Fm:Measurable F:=hg.comp (microscopicMeasureEquiv.measurable.comp
    ((continuous_fst.norm.prodMk continuous_snd).measurable))
  change (∫⁻ z,F (radialSplit z))≤_
  rw [radialSplit_measurePreserving.lintegral_comp Fm,lintegral_prod_symm _ Fm.aemeasurable]
  let P:=fun p:ℝ×ℝ=>g (microscopicEuclidean p)
  have Pm:Measurable P:=hg.comp microscopicMeasureEquiv.measurable
  have hMass:(surfaceMeasure 2) univ=ENNReal.ofReal (2*Real.pi):=by
    rw [←surfaceMass_eq_two_pi]
    unfold surfaceMass Measure.real
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let C:=ENNReal.ofReal (2*Real.pi*ε)
  have hfin:(∫⁻ s,∫⁻ r,P (r,s))=∫⁻ z,g z:=by
    rw [←lintegral_prod_symm _ Pm.aemeasurable]
    change (∫⁻ z,g (microscopicMeasureEquiv z))=_
    rw [microscopicMeasureEquiv_preserving.lintegral_comp hg]
  change _≤C*_
  rw [←hfin,←lintegral_const_mul _ (Pm.lintegral_prod_left')]
  apply lintegral_mono
  intro s
  change (∫⁻ w:E₂,F (w,s))≤C*(∫⁻ r:ℝ,P (r,s))
  have hpol:=radial_lintegral_polar2 (f:=fun w=>F (w,s)) (Fm.comp measurable_prodMk_right)
  have hP:Measurable (fun r:ℝ=>P (r,s)):=Pm.comp measurable_prodMk_right
  rw [hpol,←lintegral_const_mul C hP]
  have hle:(∫⁻ r in Ioi (0:ℝ),C*P (r,s))≤∫⁻ r,C*P (r,s):=lintegral_mono' Measure.restrict_le_self le_rfl
  apply le_trans _ hle
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hnorm(w:UnitSphere 2):‖r•(w:E₂)‖=r:=by
    have hw:‖(w:E₂)‖=1:=by simp
    rw [norm_smul,hw,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have hInner:(∫⁻ w:UnitSphere 2,F (r•(w:E₂),s) ∂surfaceMeasure 2)=
      ENNReal.ofReal (2*Real.pi)*P (r,s):=by
    calc
      _=∫⁻ _w:UnitSphere 2,P (r,s) ∂surfaceMeasure 2:=by
        apply lintegral_congr
        intro w
        simp only [F,P,hnorm]
      _=_:=by rw [lintegral_const,hMass,mul_comm]
  rw [hInner]
  by_cases hrR:r≤ε
  · unfold C
    rw [ENNReal.ofReal_mul (by positivity : 0≤2*Real.pi)]
    calc
      _=(ENNReal.ofReal (2*Real.pi)*ENNReal.ofReal r)*P (r,s):=by ring
      _≤_:=by gcongr
  · have hP:P (r,s)=0:=hsupp _ (lt_of_not_ge hrR)
    rw [hP,mul_zero,mul_zero,mul_zero]

/-- Normal-first coordinates of the planar strip. -/
def radialThinStrip (ε a b:ℝ):Set E₂:=
  {z|z 0∈Ico 0 ε ∧ z 1∈Icc a b}

/-- The true radial cylinder, not a two-dimensional rectangle. -/
def radialThinCylinder (ε a b:ℝ):Set E₃:=
  radialFlatPoint3 ⁻¹' radialThinStrip ε a b

theorem radialThinStrip_measurable (ε a b:ℝ):
    MeasurableSet (radialThinStrip ε a b):=
  (measurableSet_Ico.preimage (EuclideanSpace.proj (0:Fin 2)).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj (1:Fin 2)).continuous.measurable)

theorem radialThinCylinder_eq (ε a b:ℝ):
    radialThinCylinder ε a b=radialSplit ⁻¹' (ball (0:E₂) ε ×ˢ Icc a b):=by
  ext z
  change (‖radialProj z‖∈Ico 0 ε ∧ z 2∈Icc a b) ↔
    (radialProj z∈ball (0:E₂) ε ∧ z 2∈Icc a b)
  simp [mem_Ico,norm_nonneg,mem_ball,dist_zero_right]

theorem radialThinCylinder_measurable (ε a b:ℝ):
    MeasurableSet (radialThinCylinder ε a b):=
  (radialThinStrip_measurable ε a b).preimage radialFlatPoint3_measurable

theorem radialThinCylinder_volume {ε a b:ℝ}(hε:0<ε)(hab:a≤b):
    volume.real (radialThinCylinder ε a b)=Real.pi*ε^2*(b-a):=by
  rw [radialThinCylinder_eq,measureReal_def,
    radialSplit_measurePreserving.measure_preimage (measurableSet_ball.prod measurableSet_Icc).nullMeasurableSet]
  rw [←measureReal_def,measureReal_prod_prod,plane_ball_real_volume _ hε.le,
    Real.volume_real_Icc_of_le hab]

/-- Ordinary integral version on the actual cylinder. Finiteness
is derived from the measured strip integral and genuine radial
factor, rather than assumed for the three-dimensional lift. -/
theorem radialThinCylinder_integral_le {ε a b:ℝ}(hε:0<ε)
    {f:E₂→ℝ}(hfm:Measurable f)(hf0:∀z,0≤f z)
    (hfi:IntegrableOn f (radialThinStrip ε a b) volume):
    IntegrableOn (fun z=>f (radialFlatPoint3 z)) (radialThinCylinder ε a b) volume ∧
    (∫z in radialThinCylinder ε a b,f (radialFlatPoint3 z))≤
      2*Real.pi*ε*(∫z in radialThinStrip ε a b,f z):=by
  let D:=radialThinStrip ε a b
  let K:=radialThinCylinder ε a b
  have hD:MeasurableSet D:=radialThinStrip_measurable _ _ _
  have hK:MeasurableSet K:=radialThinCylinder_measurable _ _ _
  let g:E₂→ℝ≥0∞:=D.indicator (fun z=>ENNReal.ofReal (f z))
  have hg:Measurable g:=(hfm.ennreal_ofReal).indicator hD
  have hsupp(z:E₂)(hz:ε<z 0):g z=0:=by
    apply indicator_of_notMem
    intro h
    exact (not_lt_of_ge hz.le) h.1.2
  have H:=radialFlatPoint3_thin_lintegral_le hg hε hsupp
  have E:(fun z:E₃=>g (radialFlatPoint3 z))=K.indicator (fun z=>ENNReal.ofReal (f (radialFlatPoint3 z))):=by
    funext z
    by_cases hz:z∈K
    · have hz' : radialFlatPoint3 z∈D := hz
      rw [indicator_of_mem hz]
      exact indicator_of_mem hz' (fun z=>ENNReal.ofReal (f z))
    · have hz' : radialFlatPoint3 z∉D := hz
      rw [indicator_of_notMem hz]
      exact indicator_of_notMem hz' (fun z=>ENNReal.ofReal (f z))
  rw [E,lintegral_indicator hK,show g=D.indicator (fun z=>ENNReal.ofReal (f z)) from rfl,
    lintegral_indicator hD,←ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0),
    ←ENNReal.ofReal_mul (by positivity : 0≤2*Real.pi*ε)] at H
  have hi:IntegrableOn (fun z=>f (radialFlatPoint3 z)) K volume:=by
    refine ⟨(hfm.comp radialFlatPoint3_measurable).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hf0 _)]
    exact H.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z=>hf0 (radialFlatPoint3 z))] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg_of_ae (Eventually.of_forall hf0)))).mp H

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

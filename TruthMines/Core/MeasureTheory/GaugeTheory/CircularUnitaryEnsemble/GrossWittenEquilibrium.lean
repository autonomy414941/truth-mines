/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.GrossWittenPotential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Equilibrium variational equality and inequality

The true singular potential of the arc pushforward has a continuous
explicit formula everywhere on the circle. The external field plus
twice the potential is constant on the support and no larger outside.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

def circleHalfSine (u : UN 1) : ℝ := Real.sqrt ((1-(un1Entry u).re)/2)

theorem circleHalfSine_nonneg (u : UN 1) : 0≤circleHalfSine u := Real.sqrt_nonneg _

theorem circleHalfSine_sq (u : UN 1) : circleHalfSine u^2=(1-(un1Entry u).re)/2 := by
  have h := le_abs_self (un1Entry u).re |>.trans (Complex.abs_re_le_norm _)
  rw [un1Entry_norm] at h
  exact Real.sq_sqrt (by linarith)

theorem circleHalfSine_Re (u : UN 1) : (un1Entry u).re=1-2*circleHalfSine u^2 := by
  rw [circleHalfSine_sq]
  ring

theorem continuous_circleHalfSine : Continuous circleHalfSine :=
  Real.continuous_sqrt.comp ((continuous_const.sub
    (Complex.continuous_re.comp continuous_un1Entry)).div_const _)

theorem circleHalfSine_arcMap (R : ℝ) (hR : 0≤R) (hR1 : R≤1) (v : UN 1) :
    circleHalfSine (arcMap R hR hR1 v)=|R*(un1Entry v).re| := by
  unfold circleHalfSine
  rw [arcMap_re,show (1-(1-2*(R*(un1Entry v).re)^2))/2=(R*(un1Entry v).re)^2 by ring,
    Real.sqrt_sq_eq_abs]

theorem circleHalfSine_arcMap_le (R : ℝ) (hR : 0≤R) (hR1 : R≤1) (v : UN 1) :
    circleHalfSine (arcMap R hR hR1 v)≤R := by
  rw [circleHalfSine_arcMap,abs_mul,abs_of_nonneg hR]
  have hb := Complex.abs_re_le_norm (un1Entry v)
  rw [un1Entry_norm] at hb
  exact (mul_le_mul_of_nonneg_left hb hR).trans_eq (mul_one _)

private theorem arcLog_pair_ae {R : ℝ} (hR : 0<R) (hR1 : R≤1) (u : UN 1) :
    let x := circleHalfSine u
    (fun v => circleLogKernel u (arcMap R hR.le hR1 v)+
      circleLogKernel u (arcMap R hR.le hR1 (unitNegative*v))) =ᵐ[semicircleHaar]
      fun v => Real.log 4+semicircleLog R x v+semicircleLog R (-x) v := by
  let x := circleHalfSine u
  filter_upwards [ae_realCoordinate_ne semicircleHaar (x/R),
    ae_realCoordinate_ne semicircleHaar (-x/R)] with v hv1 hv2
  change circleLogKernel u (arcMap R hR.le hR1 v)+
    circleLogKernel u (arcMap R hR.le hR1 (unitNegative*v)) =
      Real.log 4+semicircleLog R x v+semicircleLog R (-x) v
  let w := arcMap R hR.le hR1 v
  let y := R*(un1Entry v).re
  have hp := norm_sub_mul_norm_sub_star (un1Entry_norm u) (un1Entry_norm w)
  rw [← unitConjugate_entry] at hp
  have h1 : x-y≠0 := by
    intro h
    apply hv1
    apply (eq_div_iff hR.ne').2
    dsimp [y] at h
    nlinarith
  have h2 : -x-y≠0 := by
    intro h
    apply hv2
    apply (eq_div_iff hR.ne').2
    dsimp [y] at h
    nlinarith
  have hu : (un1Entry u).re=1-2*x^2 := circleHalfSine_Re u
  have hw : (un1Entry w).re=1-2*y^2 := arcMap_re R hR.le hR1 v
  have he : ‖un1Entry u-un1Entry w‖*‖un1Entry u-un1Entry (unitConjugate w)‖ =
      4*(|x-y| * |-x-y|) := by
    rw [hp,hu,hw,show (1-2*x^2)-(1-2*y^2)=2*((x-y)*(-x-y)) by ring,
      abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    ring
  have hn : ‖un1Entry u-un1Entry w‖*‖un1Entry u-un1Entry (unitConjugate w)‖≠0 := by
    rw [he]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2))
  have hl := congrArg Real.log he
  rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_mul (by norm_num) (mul_ne_zero (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)),
    Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)] at hl
  rw [arcMap_negative]
  change circleLogKernel u w+circleLogKernel u (unitConjugate w)=_
  simpa [circleLogKernel,semicircleLog,y,add_assoc] using hl

private theorem arcLog_integrable_pair {R : ℝ} (hR : 0<R) (hR1 : R≤1) (u : UN 1) :
    Integrable (fun v => circleLogKernel u (arcMap R hR.le hR1 v)) semicircleHaar ∧
    Integrable (fun v => circleLogKernel u (arcMap R hR.le hR1 (unitNegative*v))) semicircleHaar := by
  let x := circleHalfSine u
  let f := fun v => circleLogKernel u (arcMap R hR.le hR1 v)
  let g := fun v => circleLogKernel u (arcMap R hR.le hR1 (unitNegative*v))
  let F := fun v => Real.log 4+semicircleLog R x v+semicircleLog R (-x) v
  have hi : Integrable F semicircleHaar :=
    ((integrable_const _).add (integrable_semicircleLog hR)).add (integrable_semicircleLog hR)
  have he : (fun v => f v+g v)=ᵐ[semicircleHaar] F := arcLog_pair_ae hR hR1 u
  have hf : Measurable f := (measurable_circleLogKernel_left u).comp
    (continuous_arcMap R hR.le hR1).measurable
  have hg : Measurable g := hf.comp (measurable_const.mul measurable_id)
  have hb (v : UN 1) : f v≤Real.log 2 := circleLogKernel_le _ _
  have hb' (v : UN 1) : g v≤Real.log 2 := circleLogKernel_le _ _
  have hlowf : (fun v => F v-Real.log 2)≤ᵐ[semicircleHaar] f := by
    filter_upwards [he] with v hv
    linarith [hb' v]
  have hlowg : (fun v => F v-Real.log 2)≤ᵐ[semicircleHaar] g := by
    filter_upwards [he] with v hv
    linarith [hb v]
  exact ⟨integrable_of_le_of_le hf.aestronglyMeasurable hlowf (ae_of_all _ hb)
      (hi.sub (integrable_const _)) (integrable_const _),
    integrable_of_le_of_le hg.aestronglyMeasurable hlowg (ae_of_all _ hb')
      (hi.sub (integrable_const _)) (integrable_const _)⟩

theorem integrable_arcEquilibrium_log {R : ℝ} (hR : 0<R) (hR1 : R≤1) (u : UN 1) :
    Integrable (circleLogKernel u) (arcEquilibrium R hR.le hR1) :=
  (integrable_map_measure (measurable_circleLogKernel_left u).aestronglyMeasurable
    (continuous_arcMap R hR.le hR1).measurable.aemeasurable).2
      (arcLog_integrable_pair hR hR1 u).1

theorem arcEquilibrium_potential {R : ℝ} (hR : 0<R) (hR1 : R≤1) (u : UN 1) :
    logPotential (arcEquilibrium R hR.le hR1) u =
      Real.log 2+semicirclePotential R (circleHalfSine u) := by
  let x := circleHalfSine u
  have hi := arcLog_integrable_pair hR hR1 u
  have h := integral_congr_ae (arcLog_pair_ae hR hR1 u)
  have hF : Integrable (fun v => Real.log 4+semicircleLog R x v) semicircleHaar :=
    (integrable_const _).add (integrable_semicircleLog hR)
  change (∫ v, circleLogKernel u (arcMap R hR.le hR1 v)+
      circleLogKernel u (arcMap R hR.le hR1 (unitNegative*v)) ∂semicircleHaar) =
    (∫ v, Real.log 4+semicircleLog R x v+semicircleLog R (-x) v ∂semicircleHaar) at h
  rw [integral_add hi.1 hi.2,integral_semicircle_negative
    (fun v => circleLogKernel u (arcMap R hR.le hR1 v)),
    integral_add hF (integrable_semicircleLog hR),integral_add (integrable_const _) (integrable_semicircleLog hR)] at h
  change (∫ v, circleLogKernel u (arcMap R hR.le hR1 v) ∂semicircleHaar)+
    (∫ v, circleLogKernel u (arcMap R hR.le hR1 v) ∂semicircleHaar) =
      (∫ _ : UN 1, Real.log 4 ∂semicircleHaar)+semicirclePotential R x+
        semicirclePotential R (-x) at h
  rw [semicirclePotential_even] at h
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold logPotential
  rw [arcEquilibrium_integral R hR.le hR1 (measurable_circleLogKernel_left u)]
  change _=Real.log 2+semicirclePotential R x
  linarith

theorem arcPotential_inside {R : ℝ} (hR : 0<R) (hR1 : R≤1) {u : UN 1}
    (hu : circleHalfSine u≤R) :
    logPotential (arcEquilibrium R hR.le hR1) u =
      Real.log R+(circleHalfSine u/R)^2-1/2 := by
  have hx : |circleHalfSine u/R|≤1 := by
    rw [abs_of_nonneg (div_nonneg (circleHalfSine_nonneg u) hR.le),div_le_one hR]
    exact hu
  rw [arcEquilibrium_potential hR hR1,semicirclePotential_inside hR hx,Real.log_div hR.ne' (by norm_num)]
  ring

theorem arcPotential_outside {R : ℝ} (hR : 0<R) (hR1 : R≤1) {u : UN 1}
    (hu : R<circleHalfSine u) :
    logPotential (arcEquilibrium R hR.le hR1) u =
      Real.log R+Real.log (exteriorRoot (circleHalfSine u/R))+
        (exteriorRoot (circleHalfSine u/R))⁻¹^2/2 := by
  have ha : 0<exteriorRoot (circleHalfSine u/R) :=
    lt_trans zero_lt_one (exteriorRoot_gt_one ((lt_div_iff₀ hR).2 (by simpa using hu)))
  rw [arcEquilibrium_potential hR hR1,semicirclePotential_outside hR hu,
    Real.log_div (mul_ne_zero hR.ne' ha.ne') (by norm_num),Real.log_mul hR.ne' ha.ne']
  ring

private def clippedExteriorRoot (s : ℝ) : ℝ := exteriorRoot (max s 1)

private theorem clippedExteriorRoot_pos (s : ℝ) : 0<clippedExteriorRoot s := by
  unfold clippedExteriorRoot exteriorRoot
  linarith [le_max_right s 1,Real.sqrt_nonneg ((max s 1)^2-1)]

private theorem continuous_clippedExteriorRoot : Continuous clippedExteriorRoot := by
  unfold clippedExteriorRoot exteriorRoot
  fun_prop

theorem continuous_arcPotential {R : ℝ} (hR : 0<R) (hR1 : R≤1) :
    Continuous (logPotential (arcEquilibrium R hR.le hR1)) := by
  let f : UN 1 → ℝ := fun u => circleHalfSine u/R
  let a : UN 1 → ℝ := fun u => clippedExteriorRoot (f u)
  have hf : Continuous f := continuous_circleHalfSine.div_const _
  have ha : Continuous a := continuous_clippedExteriorRoot.comp hf
  have hl : Continuous (fun u => Real.log (a u)) := by
    apply continuous_iff_continuousAt.2
    intro u
    have hp : a u≠0 := (clippedExteriorRoot_pos (f u)).ne'
    exact (Real.continuousAt_log hp).comp (f:=a) ha.continuousAt
  have h_inv : Continuous (fun u => (a u)⁻¹) :=
    ha.inv₀ (fun u => (clippedExteriorRoot_pos (f u)).ne')
  have he : logPotential (arcEquilibrium R hR.le hR1) =
      fun u => Real.log R+(min (f u) 1)^2-1+Real.log (a u)+(a u)⁻¹^2/2 := by
    funext u
    by_cases hu : circleHalfSine u≤R
    · have hh : f u≤1 := (div_le_one hR).2 hu
      have ha1 : a u=1 := by
        unfold a clippedExteriorRoot
        rw [max_eq_right hh,exteriorRoot]
        norm_num
      rw [arcPotential_inside hR hR1 hu,min_eq_left hh,ha1]
      unfold f
      norm_num
      ring
    · have huu := lt_of_not_ge hu
      have hh : 1≤f u := (le_div_iff₀ hR).2 (by simpa using huu.le)
      have ha' : a u=exteriorRoot (circleHalfSine u/R) := by
        unfold a clippedExteriorRoot
        rw [max_eq_left hh]
      rw [arcPotential_outside hR hR1 huu,min_eq_right hh,ha']
      ring
  rw [he]
  exact (((continuous_const.add ((hf.min continuous_const).pow 2)).sub continuous_const).add hl).add
    ((h_inv.pow 2).div_const _)

theorem arcPotential_variational_inside {R t : ℝ} (hR : 0<R) (hR1 : R≤1)
    (htR : t*R^2=1) {u : UN 1} (hu : circleHalfSine u≤R) :
    t*(un1Entry u).re+2*logPotential (arcEquilibrium R hR.le hR1) u=t+2*Real.log R-1 := by
  rw [arcPotential_inside hR hR1 hu,circleHalfSine_Re]
  have he : (circleHalfSine u/R)^2=t*circleHalfSine u^2 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ hR.ne')]
    linear_combination -(circleHalfSine u^2)*htR
  rw [he]
  ring


private theorem log_le_exterior_bound {a : ℝ} (ha : 1≤a) :
    Real.log a≤(a^2-a⁻¹^2)/4 := by
  let F : ℝ → ℝ := fun x => (x^2-x⁻¹^2)/4-Real.log x
  have hd (x : ℝ) (hx : x≠0) : HasDerivAt F ((x-x⁻¹)^2/(2*x)) x := by
    have hh := (((hasDerivAt_pow 2 x).sub ((hasDerivAt_inv hx).pow 2)).div_const 4).sub
      (Real.hasDerivAt_log hx)
    convert hh using 1
    field_simp
    ring_nf
    rw [mul_inv_cancel₀ hx]
    ring
  have hmono : MonotoneOn F (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (hd x (by have h : (1:ℝ)≤x := hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      have hh : (1:ℝ)≤x := interior_subset hx
      exact (hd x (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh : (1:ℝ)≤x := interior_subset hx
      rw [(hd x (by linarith)).deriv]
      positivity
  have hh := hmono (show (1:ℝ)∈Set.Ici 1 by simp)
    (show a∈Set.Ici 1 from ha) ha
  dsimp [F] at hh
  norm_num at hh
  simpa [inv_pow] using hh

theorem arcPotential_variational {R t : ℝ} (hR : 0<R) (hR1 : R≤1)
    (htR : t*R^2=1) (u : UN 1) :
    t*(un1Entry u).re+2*logPotential (arcEquilibrium R hR.le hR1) u≤t+2*Real.log R-1 := by
  by_cases hu : circleHalfSine u≤R
  · exact (arcPotential_variational_inside hR hR1 htR hu).le
  have huu := lt_of_not_ge hu
  let s := circleHalfSine u/R
  let a := exteriorRoot s
  have ha : 1<a := exteriorRoot_gt_one ((lt_div_iff₀ hR).2 (by simpa using huu))
  have hsum := exteriorRoot_add_inv ((lt_div_iff₀ hR).2 (by simpa using huu))
  change a+a⁻¹=2*s at hsum
  have hmul : a*a⁻¹=1 := mul_inv_cancel₀ (lt_trans zero_lt_one ha).ne'
  have hsq : 4*s^2 = a^2+2+a⁻¹^2 := by
    have hh := congrArg (fun x : ℝ => x^2) hsum
    nlinarith
  have he : s^2=t*circleHalfSine u^2 := by
    dsimp [s]
    rw [div_pow,div_eq_iff (pow_ne_zero _ hR.ne')]
    linear_combination -(circleHalfSine u^2)*htR
  rw [arcPotential_outside hR hR1 huu,circleHalfSine_Re]
  change t*(1-2*circleHalfSine u^2)+2*(Real.log R+Real.log a+a⁻¹^2/2)≤_
  linarith [log_le_exterior_bound ha.le]

theorem arcPotential_variational_support {R t : ℝ} (hR : 0<R) (hR1 : R≤1)
    (htR : t*R^2=1) :
    ∀ᵐ u ∂arcEquilibrium R hR.le hR1,
      t*(un1Entry u).re+2*logPotential (arcEquilibrium R hR.le hR1) u=t+2*Real.log R-1 := by
  rw [ae_iff,arcEquilibrium]
  have hm : MeasurableSet {u : UN 1 | ¬ t*(un1Entry u).re+
      2*logPotential (arcEquilibrium R hR.le hR1) u=t+2*Real.log R-1} :=
    (isClosed_eq ((continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry)).add
      (continuous_const.mul (continuous_arcPotential hR hR1))) continuous_const).measurableSet.compl
  -- The map is supported on the set where the variational equality holds.
  rw [Measure.map_apply (continuous_arcMap R hR.le hR1).measurable (by
    simpa [arcEquilibrium] using hm)]
  have he : arcMap R hR.le hR1 ⁻¹'
      {u : UN 1 | ¬ t*(un1Entry u).re+
        2*logPotential (arcEquilibrium R hR.le hR1) u=t+2*Real.log R-1}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hv (arcPotential_variational_inside hR hR1 htR
      (circleHalfSine_arcMap_le R hR.le hR1 v))
  simpa [arcEquilibrium] using congrArg semicircleHaar he

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisherBessel
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.BesselLaurent
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# SU(2) Bessel ratio and logarithmic free-energy estimate

The Riccati equation is the existing four-dimensional vMF identity.
A strict differential subsolution proves the needed lower Bessel ratio;
the established integer-order Haar normalizer is used without a new
special-function convention.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.Core.Analysis.ModifiedBessel

namespace TruthMines.Results.YangMills4DMassGap.BesselEnergy

private theorem resultant_four_differentiable (x : ℝ) :
    DifferentiableAt ℝ (resultant 4) x := by
  rw [show resultant 4 = fun t => deriv (partition 4) t / partition 4 t from
    funext (resultant_eq_partition_deriv 4)]
  exact ((partition_analytic 4 x).deriv.differentiableAt.div
    (partition_analytic 4 x).differentiableAt (partition_pos 4 x).ne')

private theorem resultant_four_pos {x : ℝ} (hx : 0 < x) : 0 < resultant 4 x := by
  rw [resultant_eq_modifiedBesselI_ratio 4 (by decide) hx]
  exact div_pos (modifiedBesselIReal_pos (by norm_num) hx)
    (modifiedBesselIReal_pos (by norm_num) hx)

private def barrier (x : ℝ) : ℝ := 1-(3/2:ℝ)/x

private theorem barrier_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt barrier (3/(2*x^2)) x := by
  have h := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_inv hx.ne').const_mul (3/2:ℝ))
  convert h using 1
  · rfl
  · field_simp
    ring

/-- Strict subsolution to the true Riccati equation, including the behavior
near zero via positivity of the Bessel functions. -/
theorem resultant_four_lower {x : ℝ} (hx : 0 < x) :
    1-3/(2*x) ≤ resultant 4 x := by
  have h : barrier x = 1-3/(2*x) := by unfold barrier; field_simp
  rw [← h]
  by_cases hsmall : x ≤ 3/2
  · apply le_trans _ (resultant_four_pos hx).le
    unfold barrier
    have hdiv : (1:ℝ) ≤ (3/2)/x := (le_div_iff₀ hx).2 (by linarith)
    linarith
  let a := (3/2:ℝ)
  have ha : 0<a := by norm_num [a]
  let w := resultant 4
  have hB : ContinuousOn w (Icc a x) := fun t _ =>
    (resultant_four_differentiable t).continuousAt.continuousWithinAt
  have hBd : ∀ t ∈ Ico a x, HasDerivWithinAt w (deriv w t) (Ici t) t := fun t _ =>
    (resultant_four_differentiable t).hasDerivAt.hasDerivWithinAt
  have hf : ContinuousOn barrier (Icc a x) := fun t ht =>
    (barrier_deriv (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hfd : ∀ t ∈ Ico a x, HasDerivWithinAt barrier (3/(2*t^2)) (Ici t) t := fun t ht =>
    (barrier_deriv (ha.trans_le ht.1)).hasDerivWithinAt
  have hinit : barrier a ≤ w a := by
    have hp := resultant_four_pos ha
    have hzero : barrier a = 0 := by norm_num [a,barrier]
    rw [hzero]
    exact hp.le
  have hcmp (t : ℝ) (ht : t ∈ Ico a x) (he : barrier t=w t) :
      3/(2*t^2) < deriv w t := by
    have ht0 : 0<t := ha.trans_le ht.1
    have hR := resultant_riccati 4 (e0 4) (norm_e0 4) ht0
    have hR' : deriv w t + 3*w t/t = 1-w t^2 := by
      simpa only [Nat.cast_ofNat, show (4:ℝ)-1=3 by norm_num] using hR
    rw [← he] at hR'
    unfold barrier at hR'
    have hder : deriv w t = 9/(4*t^2) := by
      apply (eq_div_iff (by positivity : (4*t^2) ≠ 0)).2
      field_simp [ht0.ne'] at hR'
      nlinarith
    rw [hder]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  exact image_le_of_deriv_right_lt_deriv_boundary' hf hfd hinit hB hBd hcmp
    ⟨le_of_not_ge hsmall,le_rfl⟩

/-- The integer-order Bessel ratio in the established Wilson convention. -/
theorem bessel_ratio_lower {x : ℝ} (hx : 0<x) :
    1-3/(2*x) ≤ modifiedBesselI 2 x / modifiedBesselI 1 x := by
  have h := resultant_four_lower hx
  rw [resultant_eq_modifiedBesselI_ratio 4 (by decide) hx,
    show ((4:ℕ):ℝ)/2=2 by norm_num,show (2:ℝ)-1=1 by norm_num] at h
  rw [show modifiedBesselIReal 2 x = modifiedBesselI 2 x from modifiedBesselIReal_nat 2 x,
    show modifiedBesselIReal 1 x = modifiedBesselI 1 x from by simpa only [Nat.cast_one] using modifiedBesselIReal_nat 1 x] at h
  exact h

/-- Actual one-plaquette normalizer. -/
def I (b : ℝ) : ℝ := wilsonCharacterCoeff 0 b

theorem I_eq (b : ℝ) : I b = ∫ U,wilsonPlaquetteKernel b U ∂sunHaar 2 := by
  simp [I,wilsonCharacterCoeff]

theorem I_pos {b : ℝ} (hb : 0<b) : 0<I b :=
  wilsonCharacterCoeff_pos 0 hb

theorem I_bessel {b : ℝ} (hb : 0<b) :
    I b = 2*Real.exp (-b)*modifiedBesselI 1 b/b := by
  rw [I,wilsonCharacterCoeff_eq_bessel 0 hb]
  push_cast
  ring

theorem I_eq_spherical {b : ℝ} (hb : 0<b) :
    I b = Real.exp (-b)*partition 4 b := by
  rw [I_bessel hb,partition_eq_modifiedBesselI 4 (by decide) hb]
  norm_num [Real.rpow_one]
  rw [show modifiedBesselIReal 1 b = modifiedBesselI 1 b from by simpa only [Nat.cast_one] using modifiedBesselIReal_nat 1 b]
  ring

/-- The log-normalizer derivative is at least `-3/(2b)`. -/
theorem hasDerivAt_logI {b : ℝ} (hb : 0<b) :
    HasDerivAt (fun x => Real.log (I x)) (resultant 4 b-1) b := by
  have hEq : (fun x => Real.log (I x)) =ᶠ[nhds b]
      fun x => -x + Real.log (partition 4 x) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    rw [I_eq_spherical hx,Real.log_mul (Real.exp_pos _).ne' (partition_pos 4 x).ne',
      Real.log_exp]
  have h := (hasDerivAt_id b).neg.add
    ((partition_analytic 4 b).differentiableAt.hasDerivAt.log (partition_pos 4 b).ne')
  apply (h.congr_of_eventuallyEq hEq).congr_deriv
  rw [resultant_eq_partition_deriv]
  ring

theorem logI_difference_le {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    Real.log (I x)-Real.log (I y) ≤ (3/2:ℝ)*Real.log (y/x) := by
  let f (t : ℝ) := Real.log (I t)+(3/2:ℝ)*Real.log t
  have hder (t : ℝ) (ht : 0<t) :
      HasDerivAt f (resultant 4 t-1+3/(2*t)) t := by
    convert (hasDerivAt_logI ht).add ((Real.hasDerivAt_log ht.ne').const_mul (3/2:ℝ)) using 1
    ring
  have hmono : MonotoneOn f (Ioi (0:ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (by simpa only [interior_Ioi,mem_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : 0<t := by simpa only [interior_Ioi,mem_Ioi] using ht
        rw [(hder t ht').deriv]
        linarith [resultant_four_lower ht'])
  have h := hmono hx (hx.trans_le hxy) hxy
  unfold f at h
  rw [Real.log_div (hx.trans_le hxy).ne' hx.ne']
  linarith

theorem logI_energy_window {b : ℝ} (hb : 0<b) :
    Real.log (I (b/4))-Real.log (I (6*b)) ≤ (3/2:ℝ)*Real.log 24 := by
  have h := logI_difference_le (show 0<b/4 by positivity) (show b/4≤6*b by linarith)
  have he : 6*b/(b/4)=24 := by field_simp; norm_num
  rwa [he] at h

end TruthMines.Results.YangMills4DMassGap.BesselEnergy

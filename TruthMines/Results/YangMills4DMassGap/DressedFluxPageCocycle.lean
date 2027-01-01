/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-! # Actual independent-page cocycle comparison

For a fixed slice-pair's probability law, the three-page main term is
a positive square. The exceptional three-page probability is an explicit
input: no comparison between the glued graph law and an ordinary torus
law, or existence of a consistent dressed-class filling, is inferred.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open MeasureTheory Set
open scoped ComplexConjugate

variable {Y : Type*} [MeasurableSpace Y]

def pageMoment (ν : Measure Y) (J : Y × Y → ℂ) : ℂ :=
  ∫ z, J z ∂ν.prod ν

def threePageMoment (ν : Measure Y) (J : Y × Y → ℂ) : ℂ :=
  ∫ z : Y × (Y × Y), J (z.2.1,z.1)*conj (J (z.2.2,z.1)) ∂ν.prod (ν.prod ν)

/-- Exact three independent page integral as a conditional mean square. -/
theorem threePageMoment_eq_square (ν : Measure Y) [IsProbabilityMeasure ν]
    (J : Y × Y → ℂ) (hJ : Measurable J) (hB : ∀ z, ‖J z‖ ≤ 1) :
    threePageMoment ν J =
      ((∫ e : Y, ‖∫ a : Y, J (a,e) ∂ν‖^2 ∂ν : ℝ) : ℂ) := by
  unfold threePageMoment
  have hF : Measurable (fun z : Y × (Y × Y) =>
      J (z.2.1,z.1)*conj (J (z.2.2,z.1))) := by fun_prop
  have hI : Integrable (fun z : Y × (Y × Y) =>
      J (z.2.1,z.1)*conj (J (z.2.2,z.1))) (ν.prod (ν.prod ν)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul,Complex.norm_conj]
    calc
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using hB _
  rw [integral_prod _ hI,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with e
  rw [integral_prod_mul (fun a => J (a,e)) (fun a => conj (J (a,e))),
    integral_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The norm of the difference from the ordinary two-page moment is at
most twice the actual exceptional probability. -/
theorem threePageMoment_error (ν : Measure Y) [IsProbabilityMeasure ν]
    (J : Y × Y → ℂ) (hJ : Measurable J) (hB : ∀ z, ‖J z‖ ≤ 1)
    (bad : Set (Y × (Y × Y))) (hb : MeasurableSet bad)
    (hc : ∀ z ∉ bad, J (z.2.1,z.1)*conj (J (z.2.2,z.1)) = J z.2) :
    ‖threePageMoment ν J-pageMoment ν J‖ ≤ 2*(ν.prod (ν.prod ν)).real bad := by
  let μ := ν.prod (ν.prod ν)
  let F : Y × (Y × Y) → ℂ := fun z => J (z.2.1,z.1)*conj (J (z.2.2,z.1))
  let G : Y × (Y × Y) → ℂ := fun z => J z.2
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hFb (z) : ‖F z‖ ≤ 1 := by
    dsimp [F]; rw [norm_mul,Complex.norm_conj]
    calc
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using hB _
  have hFi : Integrable F μ :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hFb)
  have hGi : Integrable G μ :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => hB _)
  have hGint : (∫ z, G z ∂μ) = pageMoment ν J := by
    unfold G μ pageMoment
    rw [integral_fun_snd]
    simp
  have hdiff := hFi.sub hGi
  have hind : Integrable (bad.indicator (fun _ => (2:ℝ))) μ := (integrable_const _).indicator hb
  unfold threePageMoment
  change ‖(∫ z, F z ∂μ)-pageMoment ν J‖ ≤ _
  rw [← hGint,← integral_sub hFi hGi]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, bad.indicator (fun _ => (2:ℝ)) z ∂μ := by
      apply integral_mono hdiff.norm hind
      intro z
      by_cases hz : z ∈ bad
      · rw [indicator_of_mem hz]
        exact (norm_sub_le _ _).trans (by dsimp [G]; linarith [hFb z,hB z.2])
      · rw [indicator_of_notMem hz]
        change ‖F z-G z‖ ≤ 0
        rw [show F z=G z from hc z hz,sub_self,norm_zero]
    _ = 2*μ.real bad := by rw [integral_indicator hb]; simp [mul_comm]
    _ = _ := rfl

/-- The ordinary two-page coefficient has a nonnegative real main term,
up to the stated probability error. -/
theorem pageMoment_real_lower (ν : Measure Y) [IsProbabilityMeasure ν]
    (J : Y × Y → ℂ) (hJ : Measurable J) (hB : ∀ z, ‖J z‖ ≤ 1)
    (bad : Set (Y × (Y × Y))) (hb : MeasurableSet bad)
    (hc : ∀ z ∉ bad, J (z.2.1,z.1)*conj (J (z.2.2,z.1)) = J z.2) :
    -2*(ν.prod (ν.prod ν)).real bad ≤ (pageMoment ν J).re := by
  have he := threePageMoment_error ν J hJ hB bad hb hc
  have hs := threePageMoment_eq_square ν J hJ hB
  have hnorm := Complex.abs_re_le_norm (threePageMoment ν J-pageMoment ν J)
  have hn : 0 ≤ (∫ e : Y, ‖∫ a : Y, J (a,e) ∂ν‖^2 ∂ν : ℝ) :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [hs,Complex.sub_re,Complex.ofReal_re] at hnorm
  rw [hs] at he
  linarith [le_abs_self ((∫ e : Y, ‖∫ a : Y, J (a,e) ∂ν‖^2 ∂ν) - (pageMoment ν J).re)]

/-- The final scalar page lemma, once the actual positive main term and
the actual doubled-page upper bound have been established. -/
theorem pageCoefficient_bounds {c c' main e e' : ℝ} (hmain : 0 ≤ main)
    (hc : |c-main| ≤ e)
    (hc' : |c'| ≤ main^2+e') :
    -e ≤ c ∧ |c'| ≤ (c+e)^2+e' := by
  have hh := (abs_le.mp hc).1
  have hm : main ≤ c+e := by linarith
  exact ⟨by linarith, hc'.trans (add_le_add_left (pow_le_pow_left₀ hmain hm 2) _)⟩

end TruthMines.Results.YangMills4DMassGap.DressedFlux

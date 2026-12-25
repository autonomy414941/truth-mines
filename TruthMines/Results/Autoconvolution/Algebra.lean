module

public import TruthMines.Results.Autoconvolution.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open scoped Convolution

lemma Good.pair (hf : Good f) (hg : Good g) (x : ℝ) :
    Integrable (fun y => f y * g (x-y)) := by
  obtain ⟨k, _, hk⟩ := hg.bd
  refine (hf.abs.int.const_mul k).mono'
    (hf.meas.mul (hg.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, mul_comm k]
  exact mul_le_mul_of_nonneg_left (hk _) (abs_nonneg _)

lemma Within.convolve (hf : Within f R) (hg : Within g S) :
    Within (conv f g) (R+S) := by
  intro x hx
  have hh : ∀ y, f y * g (x-y) = 0 := by
    intro y
    by_cases h : R < |y|
    · rw [hf y h, zero_mul]
    have h' : S < |x-y| := by
      have h₀ := abs_add_le y (x-y)
      rw [add_sub_cancel] at h₀
      linarith
    rw [hg _ h', mul_zero]
  simp [conv, hh]

lemma conv_nonneg (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (x : ℝ) : 0 ≤ conv f g x :=
  integral_nonneg (fun _ => mul_nonneg (hf _) (hg _))

lemma conv_comm (f g : ℝ → ℝ) : conv f g = conv g f := by
  funext x
  change (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x = _
  rw [convolution_mul_swap, conv]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun _ => mul_comm _ _))

lemma conv_mass (hf : Good f) (hg : Good g) :
    (∫ x, conv f g x) = (∫ x, f x) * ∫ x, g x :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.int hg.int

lemma Good.convolve (hf : Good f) (hg : Good g) : Good (conv f g) := by
  obtain ⟨k, hk, gk⟩ := hg.bd
  obtain ⟨r, hr⟩ := hf.rad
  obtain ⟨s, hs⟩ := hg.rad
  refine ⟨?_, ⟨k * ∫ t, |f t|, mul_nonneg hk (integral_nonneg (fun _ => abs_nonneg _)),
    fun x => ?_⟩, r+s, hr.convolve hs⟩
  · have hm : Measurable (Function.uncurry (fun x y => f y * g (x - y))) :=
      (hf.meas.comp measurable_snd).mul (hg.meas.comp (measurable_fst.sub measurable_snd))
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right hm.stronglyMeasurable).measurable
  · rw [conv, ← integral_const_mul]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono (hf.pair hg x).abs (hf.abs.int.const_mul k)
    intro t
    dsimp
    rw [abs_mul, mul_comm k]
    exact mul_le_mul_of_nonneg_left (gk _) (abs_nonneg _)

lemma Good.self (hf : Good f) : Good (selfConv f) := hf.convolve hf

lemma Prob.sc (hf : Prob f R) (x : ℝ) : 0 ≤ selfConv f x :=
  conv_nonneg hf.nn hf.nn x

lemma Prob.powInt (hf : Prob f R) (hp : 0 < p) :
    Integrable (fun x => selfConv f x ^ p) := (hf.self.rp hf.sc hp).int

lemma Prob.convolve (hf : Prob f R) (hg : Prob g S) :
    Prob (conv f g) (R+S) where
  toGood := hf.toGood.convolve hg.toGood
  nn := conv_nonneg hf.nn hg.nn
  supp := hf.supp.convolve hg.supp
  mass := by rw [conv_mass hf.toGood hg.toGood, hf.mass, hg.mass, one_mul]

lemma conv_even (hf : Function.Even f) (hg : Function.Even g) :
    Function.Even (conv f g) :=
  fun _ => convolution_neg_of_neg_eq (ContinuousLinearMap.mul ℝ ℝ)
    (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hg)

lemma conv_assoc (hf : Good f) (hg : Good g) (hh : Good h) :
    conv (conv f g) h = conv f (conv g h) := by
  funext x
  let L := ContinuousLinearMap.mul ℝ ℝ
  apply convolution_assoc L L L L (fun x y z => mul_assoc x y z)
    hf.meas.aestronglyMeasurable hg.meas.aestronglyMeasurable hh.meas.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (hf.pair hg)
  · simp only [Real.norm_eq_abs]
    exact Filter.Eventually.of_forall (hg.abs.pair hh.abs)
  · simp only [Real.norm_eq_abs]
    exact hf.abs.pair (hg.abs.convolve hh.abs) x

end TruthMines.Results.Autoconvolution

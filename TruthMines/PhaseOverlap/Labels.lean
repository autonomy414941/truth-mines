module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# A two-measure inequality for labelled mass

If the mass of either side can be spent at costs l and r, then the
unpaid part of a common mass is controlled by the product average of
the *squared* shortfall (1 − l − r)₊². Large asymmetry of the two
masses is harmless.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable cost between zero and one per unit mass. -/
structure Label (X : Type*) [MeasurableSpace X] where
  val : X → ℝ≥0∞
  meas : Measurable val
  bound : ∀ x, val x ≤ 1

instance : CoeFun (Label X) (fun _ => X → ℝ≥0∞) := ⟨Label.val⟩

instance : Zero (Label X) := ⟨⟨fun _ => 0, measurable_const, fun _ => zero_le⟩⟩

@[simp] lemma zero_apply (x : X) : (0 : Label X) x = 0 := rfl

variable (l : Label X) (r : Label Y)

def shortfall (p : X × Y) : ℝ≥0∞ := 1 - (l p.1 + r p.2)

lemma measurable_shortfall : Measurable (shortfall l r) :=
  measurable_const.sub ((l.meas.comp measurable_fst).add (r.meas.comp measurable_snd))

instance weighted_finite (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.withDensity l) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ]
  exact (lintegral_mono (fun x => l.bound x)).trans_lt (by simp [measure_lt_top])

lemma integral_sq_le (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (show Measurable (1 : X → ℝ≥0∞) from measurable_one).aemeasurable hf.aemeasurable
  have he (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_mul_natCast]; norm_num
  have hs := pow_le_pow_left₀ zero_le h 2
  simpa only [one_mul, Pi.one_apply, ENNReal.rpow_two, one_pow, lintegral_const, mul_pow, he]
    using hs

private lemma algebra {a b L R U W : ℝ≥0∞} (ha : a < ∞) (hb : b < ∞)
    (hu : a * b ≤ b * L + a * R + U) (hw : U ^ 2 ≤ a * b * W) :
    (min a b - (L + R)) ^ 2 ≤ W := by
  have ht := max_lt ha hb
  by_cases hz : max a b = 0
  · have h₀ : a = 0 := nonpos_iff_eq_zero.mp ((le_max_left a b).trans_eq hz)
    simp [h₀]
  have h : max a b * (min a b - (L + R)) ≤ U := by
    rw [ENNReal.mul_sub (fun _ _ => ht.ne), max_mul_min, mul_add, tsub_le_iff_right,
      add_comm U]
    exact hu.trans (add_le_add_left (add_le_add (mul_le_mul_left (le_max_right _ _) _)
      (mul_le_mul_left (le_max_left _ _) _)) _)
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hz) (by finiteness)).mp
  rw [← mul_pow]
  exact (pow_le_pow_left₀ zero_le h _).trans <| hw.trans <| mul_le_mul_left
    (by rw [sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)) _

theorem label_inequality (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    (min (μ univ) (ν univ) - ((∫⁻ x, l x ∂μ) + ∫⁻ y, r y ∂ν)) ^ 2 ≤
      ∫⁻ p, shortfall l r p ^ 2 ∂μ.prod ν := by
  have hu : (μ.prod ν) univ ≤ ∫⁻ p, (l p.1 + r p.2) + shortfall l r p ∂μ.prod ν := by
    rw [← one_mul ((μ.prod ν) univ), ← lintegral_const]
    exact lintegral_mono (fun p => le_add_tsub)
  have hl : Measurable (fun p : X × Y => l p.1) := l.meas.comp measurable_fst
  have hr : Measurable (fun p : X × Y => r p.2) := r.meas.comp measurable_snd
  have hlr : Measurable (fun p : X × Y => l p.1 + r p.2) := hl.add hr
  rw [lintegral_add_left hlr,
    lintegral_add_left hl,
    lintegral_prod _ hl.aemeasurable,
    lintegral_prod _ hr.aemeasurable] at hu
  have hv : (μ.prod ν) univ = μ univ * ν univ := by rw [← univ_prod_univ, Measure.prod_prod]
  simp only [hv, lintegral_const,
    lintegral_mul_const _ l.meas] at hu
  have hw := integral_sq_le (μ.prod ν) _ (measurable_shortfall l r)
  rw [hv] at hw
  apply algebra (measure_lt_top _ _) (measure_lt_top _ _) _ hw
  simpa only [mul_comm] using hu

end TruthMines.PhaseOverlap

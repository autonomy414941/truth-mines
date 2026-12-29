/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak power tails and strong moments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Core.MeasureTheory.WeakMoment

/-- The coefficient `A` includes the power of the weak norm. This is a real-valued
tail bound for finite measures, or measures whose relevant superlevel sets have
finite mass. The inherited definition uses `Measure.real`, which sends infinite
mass to zero; it is not a weak-Lp predicate for arbitrary infinite measures.
All integration and zero-tail results below requiring finite tail mass use the
stated finite-measure hypotheses. -/
def Weak {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (a A : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t^a * μ.real {x | t ≤ f x} ≤ A

section LayerBounds

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
  {a b p A B r : ℝ}

omit [IsFiniteMeasure μ] in
lemma Weak.nonneg (h : Weak μ f a A) : 0 ≤ A :=
  (mul_nonneg (Real.rpow_nonneg zero_le_one _) measureReal_nonneg).trans (h 1 one_pos)

lemma Weak.trivial (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) :
    Weak μ f 0 1 := by
  intro t _
  rw [Real.rpow_zero,one_mul]
  exact measureReal_le_one

omit [IsFiniteMeasure μ] in
lemma Weak.mono (h : Weak μ f a A) (he : A ≤ B) : Weak μ f a B :=
  fun t ht => (h t ht).trans he

omit [IsFiniteMeasure μ] in
lemma Weak.power (h : Weak μ f a A) (hf : ∀ x, 0 ≤ f x) (hp : 0 < p) :
    Weak μ (fun x => f x ^ p) (a/p) A := by
  intro t ht
  have he := h (t ^ p⁻¹) (by positivity)
  have heq : {x | t ^ p⁻¹ ≤ f x} = {x | t ≤ f x ^ p} :=
    Set.ext fun x => Real.rpow_inv_le_iff_of_pos ht.le (hf x) hp
  rw [heq,← Real.rpow_mul ht.le,inv_mul_eq_div] at he
  exact he

private lemma layer_le (h : Weak μ f a A) (t : ℝ) (ht : 0 < t) :
    μ {x | t ≤ f x} ≤ ENNReal.ofReal (A * t^(-a)) := by
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
  refine (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact (le_div_iff₀' (by positivity)).mpr (h t ht)

private lemma lower_layers (h : Weak μ f a A) (ha : a < 1) (hr : 0 < r) :
    (∫⁻ t in Ioc (0:ℝ) r, μ {x | t ≤ f x}) ≤ ENNReal.ofReal (A * r^(1-a) / (1-a)) := by
  have h' : -1 < -a := by linarith
  have hi := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) h').const_mul A).1
  refine (setLIntegral_mono' measurableSet_Ioc (fun t ht => layer_le h t ht.1)).trans ?_
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] fun t : ℝ => A * t^(-a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg h.nonneg (Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ← intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl h'),Real.zero_rpow (by linarith : -a+1 ≠ 0),
    sub_zero,show -a+1 = 1-a by ring,mul_div_assoc]

private lemma upper_layers (h : Weak μ f b B) (hb : 1 < b) (hr : 0 < r) :
    (∫⁻ t in Ioi r, μ {x | t ≤ f x}) ≤ ENNReal.ofReal (B * r^(1-b) / (b-1)) := by
  have h' : -b < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt h' hr).const_mul B
  refine (setLIntegral_mono' measurableSet_Ioi (fun t ht => layer_le h t (hr.trans ht))).trans ?_
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi r)] fun t : ℝ => B * t^(-b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg h.nonneg (Real.rpow_nonneg (hr.trans ht).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,integral_const_mul,
    integral_Ioi_rpow_of_lt h' hr,show -b+1 = 1-b by ring]
  exact le_of_eq (congrArg ENNReal.ofReal (by rw [show 1-b = -(b-1) by ring,neg_div_neg_eq,mul_div_assoc]))

lemma two_bounds (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (ha : a < 1) (hb : 1 < b)
    (hA : Weak μ f a A) (hB : Weak μ f b B) (hr : 0 < r) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ A * r^(1-a) / (1-a) + B * r^(1-b) / (b-1) := by
  have hnn : 0 ≤ᵐ[μ] f := ae_of_all _ hn
  have hp := hA.nonneg
  have hq := hB.nonneg
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr hb
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (A * r^(1-a) / (1-a) + B * r^(1-b) / (b-1)) := by
    rw [lintegral_eq_lintegral_meas_le μ hnn hf.aemeasurable,← Ioc_union_Ioi_eq_Ioi hr.le,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (lintegral_union_le ..).trans (add_le_add (lower_layers hA ha hr) (upper_layers hB hb hr))
  refine ⟨⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr
    (he.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem interpolate (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hp : 0 < p) (ha : a < p) (hb : p < b)
    (hA : Weak μ f a A) (hB : Weak μ f b B) (hr : 0 < r) :
    Integrable (fun x => f x ^ p) μ ∧ ∫ x, f x ^ p ∂μ ≤
      p/(p-a) * A * r^(p-a) + p/(b-p) * B * r^(p-b) := by
  have he := two_bounds (by fun_prop) (fun x => Real.rpow_nonneg (hn x) p)
    ((div_lt_one hp).mpr ha) ((one_lt_div hp).mpr hb) (hA.power hn hp) (hB.power hn hp)
    (by positivity : 0 < r^p)
  refine ⟨he.1,he.2.trans_eq ?_⟩
  rw [← Real.rpow_mul hr.le,← Real.rpow_mul hr.le,show p*(1-a/p) = p-a by field_simp,
    show p*(1-b/p) = p-b by field_simp]
  have hpa := sub_pos.mpr ha
  have hbp := sub_pos.mpr hb
  rw [show 1-a/p = (p-a)/p by field_simp,show b/p-1 = (b-p)/p by field_simp]
  field_simp

end LayerBounds

section ZeroTail

variable {q : ℝ}

lemma Weak.zero {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Weak μ f q 0) (hn : ∀ x, 0 ≤ f x) : f =ᵐ[μ] 0 := by
  have he (n : ℕ) : ∀ᵐ x ∂μ, f x < 1 / (n+1 : ℝ) := by
    rw [ae_iff]
    simp only [not_lt]
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    exact nonpos_of_mul_nonpos_right (h _ (by positivity)) (by positivity)
  filter_upwards [ae_all_iff.mpr he] with x hx
  refine le_antisymm (le_of_not_gt fun h' => ?_) (hn x)
  obtain ⟨n,hlt⟩ := exists_nat_one_div_lt h'
  exact (hx n).not_ge hlt.le

end ZeroTail

section Interpolation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
  {a b p A B : ℝ}

lemma scale_interpolation (ha : a < p) (hb : p < b) (hA : 0 < A) (hB : 0 < B) :
    let r := (B/A)^((b-a)⁻¹)
    p/(p-a) * A * r^(p-a) + p/(b-p) * B * r^(p-b) =
      (p/(p-a) + p/(b-p)) * A^((b-p)/(b-a)) * B^((p-a)/(b-a)) := by
  intro r
  have he : b-a ≠ 0 := by linarith
  have h₁ : 1 - (p-a)/(b-a) = (b-p)/(b-a) := by field_simp; ring
  have h₂ : (p-b)/(b-a) = (p-a)/(b-a)-1 := by field_simp; ring
  have h₃ : A * r^(p-a) = A^((b-p)/(b-a)) * B^((p-a)/(b-a)) := by
    rw [← h₁,Real.rpow_sub hA,Real.rpow_one]
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity),inv_mul_eq_div,Real.div_rpow hB.le hA.le]
    ring
  have h₄ : B * r^(p-b) = A * r^(p-a) := by
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
      inv_mul_eq_div,inv_mul_eq_div,h₂,Real.rpow_sub (by positivity),Real.rpow_one]
    field_simp
  rw [mul_assoc,mul_assoc (p/(b-p)),h₄,h₃]
  ring

lemma interpolate_powers (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hp : 0 < p) (ha : a < p) (hb : p < b) (hA : Weak μ f a A) (hB : Weak μ f b B) :
    Integrable (fun x => f x ^ p) μ ∧ ∫ x, f x ^ p ∂μ ≤
      (p/(p-a) + p/(b-p)) * A^((b-p)/(b-a)) * B^((p-a)/(b-a)) := by
  have hz (h : f =ᵐ[μ] 0) : ∫ x, f x ^ p ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with x hx
    simp [hx,Real.zero_rpow hp.ne']
  have hu := sub_pos.mpr ha
  have hv := sub_pos.mpr hb
  have h₁ := hA.nonneg
  have h₂ := hB.nonneg
  refine ⟨(interpolate hf hn hp ha hb hA hB one_pos).1,?_⟩
  rcases h₁.eq_or_lt with h|h
  · subst A
    rw [hz (hA.zero hn)]
    positivity
  rcases h₂.eq_or_lt with h'|h'
  · subst B
    rw [hz (hB.zero hn)]
    positivity
  exact (interpolate hf hn hp ha hb hA hB (by positivity : 0 < (B/A)^((b-a)⁻¹))).2.trans_eq
    (scale_interpolation ha hb h h')

lemma small_powers {μ : Measure X} [IsProbabilityMeasure μ] (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hp : 0 < p) (hb : p < b) (hB : Weak μ f b B) :
    Integrable (fun x => f x ^ p) μ ∧ ∫ x, f x ^ p ∂μ ≤ b/(b-p) * B^(p/b) := by
  have h := interpolate_powers hf hn hp hp hb (Weak.trivial μ f) hB
  have he : 1 + p/(b-p) = b/(b-p) := by
    have := sub_pos.mpr hb
    field_simp
    ring
  simpa only [sub_zero,div_self hp.ne',Real.one_rpow,mul_one,he] using h

end Interpolation

end TruthMines.Core.MeasureTheory.WeakMoment

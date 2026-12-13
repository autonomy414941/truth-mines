module

public import TruthMines.MomentSlicing.Passage
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integration between two weak power bounds
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
  {a b p A B r : ℝ}

/-- The coefficient A includes the power of the weak norm. -/
def Weak (μ : Measure X) (f : X → ℝ) (a A : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t^a * μ.real {x | t ≤ f x} ≤ A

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

variable {d : ℕ} {q M : ℝ}

/-- The tail coefficient bounds each marginal. -/
def Tails (μ : Measure (Space d)) (q M : ℝ) : Prop :=
  Weak μ (fun x => ‖x‖) q M

lemma Tails.first {ρ : Measure (Space d)} [IsProbabilityMeasure ρ]
    (h : Tails ρ q M) (hq : 1 < q) : First ρ :=
  (two_bounds (by fun_prop) (fun _ => norm_nonneg _) zero_lt_one hq
    (Weak.trivial ρ _) h (by norm_num : (0:ℝ) < 1)).1

end TruthMines.MomentSlicing

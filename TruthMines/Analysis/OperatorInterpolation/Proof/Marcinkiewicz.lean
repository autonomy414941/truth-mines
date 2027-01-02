module

public import TruthMines.Analysis.OperatorInterpolation.Statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Proof of the Marcinkiewicz Interpolation Theorem

Proves `marcinkiewicz_interpolation_proof` (Marcinkiewicz 1939; Zygmund 1956; Folland 1999,
Section 6.5, Theorem 6.28) for arbitrary measure spaces `(X, μ)` and `(Y, ν)` and exponents
`1 ≤ p₀ < p < p₁ ≤ ∞` (covering both `p₁ < ∞` and `p₁ = ∞`), using the layer-cake representation
formula (`MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`) and Tonelli's theorem on the
automatically `σ`-finite support of `f ∈ L^p(μ)`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace TruthMines.Analysis.OperatorInterpolation.Proof

universe u v w₁ w₂

private lemma interp_exponents_lt {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₀₁ : p₀ < p₁) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    p₀ ≠ 0 ∧ p₀ ≠ ∞ ∧ p ≠ 0 ∧ p ≠ ∞ ∧ p₀ < p ∧ p < p₁ ∧
      0 < p₀.toReal ∧ p₀.toReal < p.toReal ∧
      (p₁ ≠ ∞ → p.toReal < p₁.toReal) := by
  have hp₀_ne0 : p₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp₀)
  have hp₀_ne_top : p₀ ≠ ∞ := ne_top_of_lt hp₀₁
  have hp₁_inv_lt : p₁⁻¹ < p₀⁻¹ := ENNReal.inv_lt_inv.mpr hp₀₁
  have hp₀_inv_pos : 0 < p₀⁻¹ := ENNReal.inv_pos.mpr hp₀_ne_top
  have hp₀_inv_ne_top : p₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp₀_ne0
  have hp₁_inv_ne_top : p₁⁻¹ ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hp₁_inv_lt (le_top))
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hp_inv_pos : 0 < p⁻¹ := by
    rw [hp]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1θ_pos).ne' hp₀_inv_pos.ne')
      le_self_add
  have hp_ne_top : p ≠ ∞ := ENNReal.inv_pos.mp hp_inv_pos
  have hp_inv_lt : p⁻¹ < p₀⁻¹ := by
    rw [hp]
    have hmul : ENNReal.ofReal θ * p₁⁻¹ < ENNReal.ofReal θ * p₀⁻¹ :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hθ₀).ne' ENNReal.ofReal_ne_top hp₁_inv_lt
    calc ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹
        < ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₀⁻¹ :=
          ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₀_inv_ne_top) hmul
      _ = (ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ) * p₀⁻¹ := (add_mul _ _ _).symm
      _ = p₀⁻¹ := by
          rw [← ENNReal.ofReal_add (le_of_lt h1θ_pos) (le_of_lt hθ₀), sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
  have hp₁_inv_lt_p : p₁⁻¹ < p⁻¹ := by
    rw [hp]
    have hmul : ENNReal.ofReal (1 - θ) * p₁⁻¹ < ENNReal.ofReal (1 - θ) * p₀⁻¹ :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr h1θ_pos).ne' ENNReal.ofReal_ne_top hp₁_inv_lt
    calc p₁⁻¹ = (ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ) * p₁⁻¹ := by
          rw [← ENNReal.ofReal_add (le_of_lt h1θ_pos) (le_of_lt hθ₀), sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (1 - θ) * p₁⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := add_mul _ _ _
      _ < ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ :=
          ENNReal.add_lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₁_inv_ne_top) hmul
  have hp₀_lt_p : p₀ < p := ENNReal.inv_lt_inv.mp hp_inv_lt
  have hp_lt_p₁ : p < p₁ := ENNReal.inv_lt_inv.mp hp₁_inv_lt_p
  have hp_ne0 : p ≠ 0 := ne_of_gt (lt_trans (lt_of_lt_of_le zero_lt_one hp₀) hp₀_lt_p)
  have hp₀_toReal_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_ne0 hp₀_ne_top
  have hp₀_toReal_lt : p₀.toReal < p.toReal :=
    (ENNReal.toReal_lt_toReal hp₀_ne_top hp_ne_top).mpr hp₀_lt_p
  refine ⟨hp₀_ne0, hp₀_ne_top, hp_ne0, hp_ne_top, hp₀_lt_p, hp_lt_p₁,
    hp₀_toReal_pos, hp₀_toReal_lt, fun hp₁_ne_top =>
      (ENNReal.toReal_lt_toReal hp_ne_top hp₁_ne_top).mpr hp_lt_p₁⟩

private lemma interp_inv_toReal {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hp₀_ne0 : p₀ ≠ 0) (hp₀_ne_top : p₀ ≠ ∞) (hp_ne0 : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    (p₁ = ∞ → 1 - θ = p₀.toReal / p.toReal) ∧
    (p₁ ≠ ∞ → p₁ ≠ 0 →
      (p.toReal : ℝ)⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hp_inv_ne_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp_ne0
  have hp₀_inv_ne_top : p₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp₀_ne0
  constructor
  · intro hp₁_top
    rw [hp₁_top, ENNReal.inv_top, mul_zero, add_zero] at hp
    have hto := congrArg ENNReal.toReal hp
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1θ,
      ENNReal.toReal_inv] at hto
    have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_ne0 hp₀_ne_top
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_ne_top
    field_simp at hto ⊢
    linarith
  · intro hp₁_ne_top hp₁_ne0
    have hto := congrArg ENNReal.toReal hp
    have hp₁_inv_ne_top : p₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hp₁_ne0
    rw [ENNReal.toReal_inv,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₀_inv_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp₁_inv_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h1θ, ENNReal.toReal_ofReal (le_of_lt hθ₀),
      ENNReal.toReal_inv, ENNReal.toReal_inv] at hto
    exact hto

private lemma lintegral_enorm_rpow_eq_layercake {α : Type*} {G : Type*}
    [MeasurableSpace α] [NormedAddCommGroup G] {μ : Measure α}
    {f : α → G} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖f x‖ₑ ^ r ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        μ {x | ENNReal.ofReal t < ‖f x‖ₑ} * ENNReal.ofReal (r * t ^ (r - 1)) := by
  have hnorm_nn : 0 ≤ᵐ[μ] fun x => ‖f x‖ := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hnorm_meas : AEMeasurable (fun x => ‖f x‖) μ := hf.norm.aemeasurable
  have hg_int : ∀ t > 0, IntervalIntegrable (fun s : ℝ => r * s ^ (r - 1)) volume 0 t := by
    intro t _
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < r - 1)).const_mul r
  have hg_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ r * t ^ (r - 1) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    exact mul_nonneg (le_of_lt hr) (Real.rpow_nonneg (le_of_lt ht) _)
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ hnorm_nn hnorm_meas hg_int hg_nn
  have hlhs : ∫⁻ x, ENNReal.ofReal (∫ s in (0 : ℝ)..‖f x‖, r * s ^ (r - 1)) ∂μ =
      ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < r - 1)), sub_add_cancel,
      Real.zero_rpow (ne_of_gt hr), sub_zero, mul_div_cancel₀ _ (ne_of_gt hr),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hr), ofReal_norm]
  rw [hlhs] at hlc
  rw [hlc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]

private lemma lintegral_Ioo_rpow {a α : ℝ} (ha : 0 < a) (hα : -1 < α) :
    ∫⁻ t in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ α) =
      ENNReal.ofReal (a ^ (α + 1) / (α + 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ α) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have hint_Ioc : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ha)).mp hint
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) a)] fun t : ℝ => t ^ α :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg (le_of_lt ht.1) _
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn,
    ← intervalIntegral.integral_of_le (le_of_lt ha),
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ioi_rpow {a α : ℝ} (ha : 0 < a) (hα : α < -1) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (t ^ α) =
      ENNReal.ofReal (-(a ^ (α + 1) / (α + 1))) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hα ha
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] fun t : ℝ => t ^ α :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      Real.rpow_nonneg (le_of_lt (lt_trans ha ht)) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_rpow_of_lt hα ha]
  congr 1; ring

private lemma sigmaFinite_restrict_support_of_memLp {X : Type u} {E : Type w₁}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {g : X → E} (hg_sm : StronglyMeasurable g)
    (hg : MemLp g p μ) :
    SigmaFinite (μ.restrict {x | g x ≠ 0}) := by
  let S : Set X := {x | g x ≠ 0}
  let s : ℕ → Set X := fun n => {x | (1 / ((n : ℝ) + 1)) ≤ ‖g x‖} ∪ {x | g x = 0}
  refine ⟨⟨{
    set := s
    set_mem := fun _ => trivial
    finite := fun n => by
      have hsub : s n ∩ S ⊆ {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖g x‖ₑ} := by
        intro x ⟨hxs, hxS⟩
        rcases hxs with hge | h0
        · simp only [Set.mem_ofPred_eq] at hge ⊢
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hge
        · exact absurd h0 hxS
      have hle : (μ.restrict S) (s n) ≤ μ {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖g x‖ₑ} := by
        rw [Measure.restrict_apply']
        · exact measure_mono hsub
        · exact (by simpa only [norm_pos_iff] using measurableSet_lt (measurable_const (a := (0 : ℝ))) hg_sm.norm.measurable : MeasurableSet {x | g x ≠ 0})
      refine lt_of_le_of_lt hle ?_
      have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hcheb := meas_ge_le_mul_pow_eLpNorm_enorm μ hp0 hp_top (f := g)
        (ne_of_gt hc_pos) (fun h => absurd h ENNReal.ofReal_ne_top)
      exact lt_of_le_of_lt hcheb
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.mpr hc_pos.ne'))
          (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hg.eLpNorm_lt_top.ne))
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, s, Set.mem_union, Set.mem_ofPred_eq]
      by_cases hx : g x = 0
      · exact ⟨0, Or.inr hx⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
        exact ⟨n, Or.inl (le_of_lt hn)⟩ }⟩⟩

private lemma aestronglyMeasurable_truncHigh {X : Type u} {E : Type w₁}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {f : X → E} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable ({x | c < ‖f x‖}.indicator f) μ := by
  let g := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hset : MeasurableSet {x | c < ‖g x‖} :=
    measurableSet_lt measurable_const hg_sm.norm.measurable
  refine (hg_sm.indicator hset).aestronglyMeasurable.congr ?_
  filter_upwards [hfg] with x hx
  simp only [Set.indicator, Set.mem_ofPred_eq, hx]

private lemma aestronglyMeasurable_truncLow {X : Type u} {E : Type w₁}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {f : X → E} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable ({x | ‖f x‖ ≤ c}.indicator f) μ := by
  let g := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hset : MeasurableSet {x | ‖g x‖ ≤ c} :=
    measurableSet_le hg_sm.norm.measurable measurable_const
  refine (hg_sm.indicator hset).aestronglyMeasurable.congr ?_
  filter_upwards [hfg] with x hx
  simp only [Set.indicator, Set.mem_ofPred_eq, hx]

private lemma memLp_truncHigh {X : Type u} {E : Type w₁}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {p₀ p : ℝ≥0∞} (hp₀0 : p₀ ≠ 0) (hp₀_top : p₀ ≠ ∞) (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hp₀p : p₀.toReal < p.toReal) {f : X → E} (hf : MemLp f p μ) {c : ℝ} (hc : 0 < c) :
    MemLp ({x | c < ‖f x‖}.indicator f) p₀ μ := by
  have hsm := aestronglyMeasurable_truncHigh hf.aestronglyMeasurable c
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀0 hp₀_top hsm]
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀_top
  have hlt : ∫⁻ x, ‖{x | c < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ < ∞ := by
    have hpt : ∀ x, ‖{x | c < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ≤
        ENNReal.ofReal (c ^ (p₀.toReal - p.toReal)) * ‖f x‖ₑ ^ p.toReal := by
      intro x
      by_cases hx : c < ‖f x‖
      · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp₀_pos),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt (lt_trans hp₀_pos hp₀p)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hc) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfx_pos : 0 < ‖f x‖ := lt_trans hc hx
        calc ‖f x‖ ^ p₀.toReal
            = ‖f x‖ ^ (p₀.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
              rw [← Real.rpow_add hfx_pos, sub_add_cancel]
          _ ≤ c ^ (p₀.toReal - p.toReal) * ‖f x‖ ^ p.toReal :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hc (le_of_lt hx) (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _)
      · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, enorm_zero,
          ENNReal.zero_rpow_of_pos hp₀_pos, zero_le]
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hfp : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ∞ := by
      have h := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf.aestronglyMeasurable] at h
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 hp_top))] at h
      exact lt_irrefl ∞ h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma memLp_truncLow {X : Type u} {E : Type w₁}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {p p₁ : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hp_lt : p < p₁)
    {f : X → E} (hf : MemLp f p μ) {c : ℝ} (hc : 0 < c) :
    MemLp ({x | ‖f x‖ ≤ c}.indicator f) p₁ μ := by
  have hsm := aestronglyMeasurable_truncLow hf.aestronglyMeasurable c
  rw [memLp_iff]
  by_cases hp₁_top : p₁ = ∞
  · subst hp₁_top
    rw [eLpNorm_exponent_top hsm]
    have hle : eLpNormEssSup ({x | ‖f x‖ ≤ c}.indicator f) μ ≤ ENNReal.ofReal c := by
      refine eLpNormEssSup_le_of_ae_bound (C := c) (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : ‖f x‖ ≤ c
      · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true]
      · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, norm_zero]; exact le_of_lt hc
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  · have hp₁0 : p₁ ≠ 0 := ne_of_gt (lt_trans (pos_iff_ne_zero.mpr hp0) hp_lt)
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hpp₁ : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁_top).mpr hp_lt
    have hp₁_pos : 0 < p₁.toReal := lt_trans hp_pos hpp₁
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₁0 hp₁_top hsm]
    have hlt : ∫⁻ x, ‖{x | ‖f x‖ ≤ c}.indicator f x‖ₑ ^ p₁.toReal ∂μ < ∞ := by
      have hpt : ∀ x, ‖{x | ‖f x‖ ≤ c}.indicator f x‖ₑ ^ p₁.toReal ≤
          ENNReal.ofReal (c ^ (p₁.toReal - p.toReal)) * ‖f x‖ₑ ^ p.toReal := by
        intro x
        by_cases hx : ‖f x‖ ≤ c
        · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp₁_pos),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp_pos),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hc) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hfx0 : ‖f x‖ = 0
          · simp [hfx0, Real.zero_rpow (ne_of_gt hp₁_pos), Real.zero_rpow (ne_of_gt hp_pos)]
          · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
            calc ‖f x‖ ^ p₁.toReal
                = ‖f x‖ ^ (p₁.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
                  rw [← Real.rpow_add hfx_pos, sub_add_cancel]
              _ ≤ c ^ (p₁.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
                  gcongr
        · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, enorm_zero,
            ENNReal.zero_rpow_of_pos hp₁_pos, zero_le]
      refine lt_of_le_of_lt (lintegral_mono hpt) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hfp : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ∞ := by
        have h := hf.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf.aestronglyMeasurable] at h
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 hp_top))] at h
        exact lt_irrefl ∞ h
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma truncHigh_add_truncLow {X : Type u} {E : Type w₁} [NormedAddCommGroup E]
    (f : X → E) (c : ℝ) :
    {x | c < ‖f x‖}.indicator f + {x | ‖f x‖ ≤ c}.indicator f = f := by
  funext x
  simp only [Pi.add_apply]
  by_cases hx : c < ‖f x‖
  · simp [Set.indicator, hx, not_le.mpr hx]
  · simp [Set.indicator, hx, le_of_not_gt hx]

private lemma weakType_meas_bound {X : Type u} {Y : Type v} {E : Type w₁} {F : Type w₂}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞) {M : ℝ≥0}
    (hT : HasWeakType T q q M μ ν) {g : X → E} (hg : MemLp g q μ) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal t < ‖T g y‖ₑ} ≤
      ENNReal.ofReal ((M : ℝ) / t) ^ q.toReal * ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hw := (hT g hg).2
  rw [ite_eq_right hq_top] at hw
  have hwt := hw t ht
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top hg.aestronglyMeasurable] at hwt
  have hpow := ENNReal.rpow_le_rpow hwt (le_of_lt hq_pos)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hq_pos),
    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hq_pos),
    ← ENNReal.rpow_mul, inv_mul_cancel₀ (ne_of_gt hq_pos), ENNReal.rpow_one,
    ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one] at hpow
  have ht_pow_ne0 : ENNReal.ofReal t ^ q.toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top).ne'
  have ht_pow_ne_top : ENNReal.ofReal t ^ q.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (le_of_lt hq_pos) ENNReal.ofReal_ne_top
  have hdiv : ν {y | ENNReal.ofReal t < ‖T g y‖ₑ} ≤
      (ENNReal.ofReal t ^ q.toReal)⁻¹ * ((M : ℝ≥0∞) ^ q.toReal * ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ) := by
    calc ν {y | ENNReal.ofReal t < ‖T g y‖ₑ}
        = (ENNReal.ofReal t ^ q.toReal)⁻¹ * (ENNReal.ofReal t ^ q.toReal * ν {y | ENNReal.ofReal t < ‖T g y‖ₑ}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ht_pow_ne0 ht_pow_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal t ^ q.toReal)⁻¹ * ((M : ℝ≥0∞) ^ q.toReal * ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ) := by
            gcongr
  refine hdiv.trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg M) (le_of_lt hq_pos),
    ENNReal.ofReal_rpow_of_nonneg (le_of_lt ht) (le_of_lt hq_pos),
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg (NNReal.coe_nonneg M) (le_of_lt ht))
      (le_of_lt hq_pos),
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg (le_of_lt ht) _)),
    Real.div_rpow (NNReal.coe_nonneg M) (le_of_lt ht), div_eq_inv_mul]

private lemma ae_zero_of_forall_meas_lt_zero {Y : Type v} {F : Type w₂}
    [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {h : Y → F} (hzero : ∀ t : ℝ, 0 < t → ν {y | ENNReal.ofReal t < ‖h y‖ₑ} = 0) :
    h =ᵐ[ν] 0 := by
  have hsub : {y | h y ≠ 0} ⊆ ⋃ n : ℕ, {y | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ‖h y‖ₑ} := by
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hy)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [Set.mem_ofPred_eq, ← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hy) |>.mpr hn
  have hnull : ν {y | h y ≠ 0} = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun n => hzero _ (by positivity))
  exact ae_iff.mpr hnull

private lemma meas_sublinear_split {Y : Type v} {F : Type w₂}
    [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {K : ℝ≥0} (hK : 1 ≤ K) {h h₁ h₂ : Y → F}
    (hsub : ∀ᵐ y ∂ν, ‖h y‖ₑ ≤ K * (‖h₁ y‖ₑ + ‖h₂ y‖ₑ)) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal t < ‖h y‖ₑ} ≤
      ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) < ‖h₁ y‖ₑ} +
        ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) < ‖h₂ y‖ₑ} := by
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hK)
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have hle_ae : {y | ENNReal.ofReal t < ‖h y‖ₑ} ≤ᵐ[ν]
      ({y | ENNReal.ofReal (t / (2 * (K : ℝ))) < ‖h₁ y‖ₑ} ∪
        {y | ENNReal.ofReal (t / (2 * (K : ℝ))) < ‖h₂ y‖ₑ} : Set Y) := by
    filter_upwards [hsub] with y hy hyt
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hyt ⊢
    by_contra hboth
    push Not at hboth
    have hsum : ‖h₁ y‖ₑ + ‖h₂ y‖ₑ ≤ ENNReal.ofReal (t / (K : ℝ)) := by
      calc ‖h₁ y‖ₑ + ‖h₂ y‖ₑ
          ≤ ENNReal.ofReal (t / (2 * (K : ℝ))) + ENNReal.ofReal (t / (2 * (K : ℝ))) :=
            add_le_add hboth.1 hboth.2
        _ = ENNReal.ofReal (t / (2 * (K : ℝ)) + t / (2 * (K : ℝ))) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ = ENNReal.ofReal (t / (K : ℝ)) := by congr 1; ring
    have hbound : ‖h y‖ₑ ≤ ENNReal.ofReal t := by
      calc ‖h y‖ₑ ≤ K * (‖h₁ y‖ₑ + ‖h₂ y‖ₑ) := hy
        _ ≤ K * ENNReal.ofReal (t / (K : ℝ)) := by gcongr
        _ = ENNReal.ofReal ((K : ℝ) * (t / (K : ℝ))) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (le_of_lt hK_pos)]
        _ = ENNReal.ofReal t := by rw [mul_div_cancel₀ _ (ne_of_gt hK_pos)]
    exact not_lt_of_ge hbound hyt
  exact (measure_mono_ae hle_ae).trans (measure_union_le _ _)

private lemma lintegral_truncHigh_tonelli {X : Type u} {E : Type w₁}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {p₀ p : ℝ≥0∞} (hp₀0 : p₀ ≠ 0) (hp₀_top : p₀ ≠ ∞) (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hp₀p : p₀.toReal < p.toReal) {f : X → E} (hf : MemLp f p μ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal)) =
      ENNReal.ofReal (p.toReal / (p.toReal - p₀.toReal) * c ^ (-(p.toReal - p₀.toReal))) *
        ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀_top
  have hp_pos : 0 < p.toReal := lt_trans hp₀_pos hp₀p
  let g := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_memLp : MemLp g p μ := hf.ae_eq hfg
  let S : Set X := {x | g x ≠ 0}
  have hS_meas : MeasurableSet S := (by simpa only [norm_pos_iff] using measurableSet_lt (measurable_const (a := (0 : ℝ))) hg_sm.norm.measurable : MeasurableSet {x | g x ≠ 0})
  have : SigmaFinite (μ.restrict S) :=
    sigmaFinite_restrict_support_of_memLp hp0 hp_top hg_sm hg_memLp
  have hlhs_eq :
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in S,
        ({q : ℝ × X | c * q.1 < ‖g q.2‖}.indicator
          (fun q : ℝ × X =>
            ‖g q.2‖ₑ ^ p₀.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₀.toReal)))
          (t, x)) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hcongr : ∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal)) ∂μ =
        ∫⁻ x, ‖{x | c * t < ‖g x‖}.indicator g x‖ₑ ^ p₀.toReal *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfg] with x hx
      simp only [Set.indicator, Set.mem_ofPred_eq, hx]
    rw [hcongr, ← lintegral_indicator hS_meas]
    refine lintegral_congr fun x => ?_
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      by_cases hct : c * t < ‖g x‖
      · simp only [Set.indicator, Set.mem_ofPred_eq, hct, ite_true]
      · simp only [Set.indicator, Set.mem_ofPred_eq, hct, ite_false, enorm_zero,
          ENNReal.zero_rpow_of_pos hp₀_pos, zero_mul]
    · rw [Set.indicator_of_notMem hxS]
      have hgx0 : g x = 0 := not_not.mp hxS
      have hnot : ¬ c * t < ‖g x‖ := by rw [hgx0, norm_zero]; linarith [mul_pos hc ht]
      simp only [Set.indicator, Set.mem_ofPred_eq, hnot, ite_false, enorm_zero,
        ENNReal.zero_rpow_of_pos hp₀_pos, zero_mul]
  rw [hlhs_eq]
  have hmeas_pair : Measurable (fun z : ℝ × X =>
      ({q : ℝ × X | c * q.1 < ‖g q.2‖}.indicator
        (fun q : ℝ × X =>
          ‖g q.2‖ₑ ^ p₀.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₀.toReal))) z)) := by
    refine Measurable.indicator ?_ ?_
    · exact ((hg_sm.enorm.comp measurable_snd).pow_const _).mul
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((measurable_fst.pow_const _))))
    · exact measurableSet_lt (measurable_const.mul measurable_fst)
        (hg_sm.norm.measurable.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hinner : ∀ x ∈ S,
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ({q : ℝ × X | c * q.1 < ‖g q.2‖}.indicator
          (fun q : ℝ × X =>
            ‖g q.2‖ₑ ^ p₀.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₀.toReal)))
          (t, x))) =
      ENNReal.ofReal (p.toReal / (p.toReal - p₀.toReal) * c ^ (-(p.toReal - p₀.toReal))) *
        ‖g x‖ₑ ^ p.toReal := by
    intro x hxS
    have hgx_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hxS
    have ha_pos : 0 < ‖g x‖ / c := div_pos hgx_pos hc
    have heq_Ioo :
        (∫⁻ t in Set.Ioi (0 : ℝ),
          ({q : ℝ × X | c * q.1 < ‖g q.2‖}.indicator
            (fun q : ℝ × X =>
              ‖g q.2‖ₑ ^ p₀.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₀.toReal)))
            (t, x))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) (‖g x‖ / c),
          ‖g x‖ₑ ^ p₀.toReal * ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases ht0 : 0 < t
      · by_cases hlt : t < ‖g x‖ / c
        · have hct : c * t < ‖g x‖ := by rwa [lt_div_iff₀' hc] at hlt
          simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, Set.mem_ofPred_eq, ht0, hlt, hct,
            and_self, ite_true]
        · have hct : ¬ c * t < ‖g x‖ := by rwa [lt_div_iff₀' hc] at hlt
          simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, Set.mem_ofPred_eq, ht0, hlt, hct,
            and_false, ite_true, ite_false]
      · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, ht0, false_and, ite_false]
    rw [heq_Ioo]
    have hsplit : (fun t : ℝ =>
        ‖g x‖ₑ ^ p₀.toReal * ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal))) =
      fun t => (‖g x‖ₑ ^ p₀.toReal * ENNReal.ofReal p.toReal) *
        ENNReal.ofReal (t ^ (p.toReal - 1 - p₀.toReal)) := by
      funext t
      rw [ENNReal.ofReal_mul (le_of_lt hp_pos), mul_assoc]
    rw [hsplit, lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp₀_pos) enorm_ne_top) ENNReal.ofReal_ne_top),
      lintegral_Ioo_rpow ha_pos (by linarith)]
    have hexp : p.toReal - 1 - p₀.toReal + 1 = p.toReal - p₀.toReal := by ring
    rw [hexp, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (le_of_lt hgx_pos) (le_of_lt hp₀_pos),
      ENNReal.ofReal_rpow_of_nonneg (le_of_lt hgx_pos) (le_of_lt hp_pos),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hgx_pos) _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt hgx_pos) _) (le_of_lt hp_pos)),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (le_of_lt hp_pos) (by linarith))
        (Real.rpow_nonneg (le_of_lt hc) _))]
    congr 1
    rw [Real.div_rpow (le_of_lt hgx_pos) (le_of_lt hc), Real.rpow_neg (le_of_lt hc)]
    have hadd : ‖g x‖ ^ p₀.toReal * ‖g x‖ ^ (p.toReal - p₀.toReal) = ‖g x‖ ^ p.toReal := by
      rw [← Real.rpow_add hgx_pos, add_sub_cancel]
    have hsub_ne : p.toReal - p₀.toReal ≠ 0 := by linarith
    have hc_pow_ne : c ^ (p.toReal - p₀.toReal) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    calc ‖g x‖ ^ p₀.toReal * p.toReal * (‖g x‖ ^ (p.toReal - p₀.toReal) / c ^ (p.toReal - p₀.toReal) / (p.toReal - p₀.toReal))
        = (p.toReal / (p.toReal - p₀.toReal) * (c ^ (p.toReal - p₀.toReal))⁻¹) *
            (‖g x‖ ^ p₀.toReal * ‖g x‖ ^ (p.toReal - p₀.toReal)) := by ring
      _ = p.toReal / (p.toReal - p₀.toReal) * (c ^ (p.toReal - p₀.toReal))⁻¹ * ‖g x‖ ^ p.toReal := by
          rw [hadd]
  rw [setLIntegral_congr_fun hS_meas hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [← lintegral_indicator hS_meas]
  have hge_f : ∫⁻ x, S.indicator (fun x => ‖g x‖ₑ ^ p.toReal) x ∂μ =
      ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
    refine lintegral_congr fun x => ?_
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
    · have hgx0 : g x = 0 := not_not.mp hxS
      rw [Set.indicator_of_notMem hxS, hgx0, enorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
  rw [hge_f]
  exact lintegral_congr_ae (hfg.symm.mono fun x hx => by dsimp only; rw [hx])

private lemma lintegral_truncLow_tonelli {X : Type u} {E : Type w₁}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {p p₁ : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hpp₁ : p.toReal < p₁.toReal) {f : X → E} (hf : MemLp f p μ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal ∂μ) *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal)) =
      ENNReal.ofReal (p.toReal / (p₁.toReal - p.toReal) * c ^ (p₁.toReal - p.toReal)) *
        ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp₁_pos : 0 < p₁.toReal := lt_trans hp_pos hpp₁
  let g := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_memLp : MemLp g p μ := hf.ae_eq hfg
  let S : Set X := {x | g x ≠ 0}
  have hS_meas : MeasurableSet S := (by simpa only [norm_pos_iff] using measurableSet_lt (measurable_const (a := (0 : ℝ))) hg_sm.norm.measurable : MeasurableSet {x | g x ≠ 0})
  have : SigmaFinite (μ.restrict S) :=
    sigmaFinite_restrict_support_of_memLp hp0 hp_top hg_sm hg_memLp
  have hlhs_eq :
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal ∂μ) *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in S,
        ({q : ℝ × X | ‖g q.2‖ ≤ c * q.1}.indicator
          (fun q : ℝ × X =>
            ‖g q.2‖ₑ ^ p₁.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₁.toReal)))
          (t, x)) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hcongr : ∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal)) ∂μ =
        ∫⁻ x, ‖{x | ‖g x‖ ≤ c * t}.indicator g x‖ₑ ^ p₁.toReal *
          ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfg] with x hx
      simp only [Set.indicator, Set.mem_ofPred_eq, hx]
    rw [hcongr, ← lintegral_indicator hS_meas]
    refine lintegral_congr fun x => ?_
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      by_cases hct : ‖g x‖ ≤ c * t
      · simp only [Set.indicator, Set.mem_ofPred_eq, hct, ite_true]
      · simp only [Set.indicator, Set.mem_ofPred_eq, hct, ite_false, enorm_zero,
          ENNReal.zero_rpow_of_pos hp₁_pos, zero_mul]
    · rw [Set.indicator_of_notMem hxS]
      have hgx0 : g x = 0 := not_not.mp hxS
      simp only [Set.indicator, Set.mem_ofPred_eq, hgx0, norm_zero, enorm_zero,
        ite_self, ENNReal.zero_rpow_of_pos hp₁_pos, zero_mul]
  rw [hlhs_eq]
  have hmeas_pair : Measurable (fun q : ℝ × X =>
      ({q : ℝ × X | ‖g q.2‖ ≤ c * q.1}.indicator
        (fun q : ℝ × X =>
          ‖g q.2‖ₑ ^ p₁.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₁.toReal))) q)) := by
    refine Measurable.indicator ?_ ?_
    · exact ((hg_sm.enorm.comp measurable_snd).pow_const _).mul
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((measurable_fst.pow_const _))))
    · exact measurableSet_le (hg_sm.norm.measurable.comp measurable_snd)
        (measurable_const.mul measurable_fst)
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hinner : ∀ x ∈ S,
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ({q : ℝ × X | ‖g q.2‖ ≤ c * q.1}.indicator
          (fun q : ℝ × X =>
            ‖g q.2‖ₑ ^ p₁.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₁.toReal)))
          (t, x))) =
      ENNReal.ofReal (p.toReal / (p₁.toReal - p.toReal) * c ^ (p₁.toReal - p.toReal)) *
        ‖g x‖ₑ ^ p.toReal := by
    intro x hxS
    have hgx_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hxS
    have ha_pos : 0 < ‖g x‖ / c := div_pos hgx_pos hc
    have heq_Ici :
        (∫⁻ t in Set.Ioi (0 : ℝ),
          ({q : ℝ × X | ‖g q.2‖ ≤ c * q.1}.indicator
            (fun q : ℝ × X =>
              ‖g q.2‖ₑ ^ p₁.toReal * ENNReal.ofReal (p.toReal * q.1 ^ (p.toReal - 1 - p₁.toReal)))
            (t, x))) =
        ∫⁻ t in Set.Ioi (‖g x‖ / c),
          ‖g x‖ₑ ^ p₁.toReal * ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal)) := by
      rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := ‖g x‖ / c)),
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases hge : ‖g x‖ / c ≤ t
      · have ht0 : 0 < t := lt_of_lt_of_le ha_pos hge
        have hct : ‖g x‖ ≤ c * t := by rwa [div_le_iff₀' hc] at hge
        simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ici, Set.mem_ofPred_eq, ht0, hge, hct, ite_true]
      · have hct : ¬ ‖g x‖ ≤ c * t := by rwa [div_le_iff₀' hc] at hge
        by_cases ht0 : 0 < t
        · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ici, Set.mem_ofPred_eq, ht0, hge, hct,
            ite_true, ite_false]
        · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ici, ht0, hge, ite_false]
    rw [heq_Ici]
    have hsplit : (fun t : ℝ =>
        ‖g x‖ₑ ^ p₁.toReal * ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal))) =
      fun t => (‖g x‖ₑ ^ p₁.toReal * ENNReal.ofReal p.toReal) *
        ENNReal.ofReal (t ^ (p.toReal - 1 - p₁.toReal)) := by
      funext t
      rw [ENNReal.ofReal_mul (le_of_lt hp_pos), mul_assoc]
    rw [hsplit, lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp₁_pos) enorm_ne_top) ENNReal.ofReal_ne_top),
      lintegral_Ioi_rpow ha_pos (by linarith)]
    have hexp : p.toReal - 1 - p₁.toReal + 1 = -(p₁.toReal - p.toReal) := by ring
    rw [hexp, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (le_of_lt hgx_pos) (le_of_lt hp₁_pos),
      ENNReal.ofReal_rpow_of_nonneg (le_of_lt hgx_pos) (le_of_lt hp_pos),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hgx_pos) _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt hgx_pos) _) (le_of_lt hp_pos)),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (le_of_lt hp_pos) (by linarith))
        (Real.rpow_nonneg (le_of_lt hc) _))]
    congr 1
    rw [Real.rpow_neg (le_of_lt ha_pos), Real.div_rpow (le_of_lt hgx_pos) (le_of_lt hc),
      inv_div, div_neg, neg_neg]
    have hadd : ‖g x‖ ^ p₁.toReal * (‖g x‖ ^ (p₁.toReal - p.toReal))⁻¹ = ‖g x‖ ^ p.toReal := by
      rw [← Real.rpow_neg (le_of_lt hgx_pos), ← Real.rpow_add hgx_pos]
      congr 1; ring
    calc ‖g x‖ ^ p₁.toReal * p.toReal * (c ^ (p₁.toReal - p.toReal) / ‖g x‖ ^ (p₁.toReal - p.toReal) / (p₁.toReal - p.toReal))
        = p.toReal / (p₁.toReal - p.toReal) * c ^ (p₁.toReal - p.toReal) *
            (‖g x‖ ^ p₁.toReal * (‖g x‖ ^ (p₁.toReal - p.toReal))⁻¹) := by ring
      _ = p.toReal / (p₁.toReal - p.toReal) * c ^ (p₁.toReal - p.toReal) * ‖g x‖ ^ p.toReal := by
          rw [hadd]
  rw [setLIntegral_congr_fun hS_meas hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [← lintegral_indicator hS_meas]
  have hge_f : ∫⁻ x, S.indicator (fun x => ‖g x‖ₑ ^ p.toReal) x ∂μ =
      ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
    refine lintegral_congr fun x => ?_
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
    · have hgx0 : g x = 0 := not_not.mp hxS
      rw [Set.indicator_of_notMem hxS, hgx0, enorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
  rw [hge_f]
  exact lintegral_congr_ae (hfg.symm.mono fun x hx => by dsimp only; rw [hx])

public theorem marcinkiewicz_interpolation_proof :
    Claim.marcinkiewicz_interpolation := by
  intro X Y E F _ _ _ _ μ ν p₀ p₁ p θ K M₀ M₁ hp₀ hp₀₁ hθ₀ hθ₁ hp hK T hT_meas hT_sub hT₀ hT₁ f hf
  obtain ⟨hp₀0, hp₀_top, hp0, hp_top, hp₀_lt_p, hp_lt_p₁, hp₀_pos, hp₀p, hpp₁_fn⟩ :=
    interp_exponents_lt hp₀ hp₀₁ hθ₀ hθ₁ hp
  have hp_pos : 0 < p.toReal := lt_trans hp₀_pos hp₀p
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hK)
  have hTf_sm : AEStronglyMeasurable (T f) ν := hT_meas f hf
  have hinv := interp_inv_toReal hp₀0 hp₀_top hp0 hp_top hθ₀ hθ₁ hp
  -- Degenerate case 1: eLpNorm f p μ = 0
  by_cases hf0 : eLpNorm f p μ = 0
  · have hfae0 : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hf0
    have hf_p₀ : MemLp f p₀ μ := (MemLp.zero (p := p₀) (μ := μ)).ae_eq hfae0.symm
    have hfp₀_zero : eLpNorm f p₀ μ = 0 :=
      (eLpNorm_eq_zero_iff hp₀0).mpr hfae0
    have hTf_zero : T f =ᵐ[ν] 0 := by
      refine ae_zero_of_forall_meas_lt_zero fun t ht => ?_
      have hwb := weakType_meas_bound hp₀0 hp₀_top hT₀ hf_p₀ ht
      have hint0 : ∫⁻ x, ‖f x‖ₑ ^ p₀.toReal ∂μ = 0 := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀0 hp₀_top hf_p₀.aestronglyMeasurable] at hfp₀_zero
        exact (ENNReal.rpow_eq_zero_iff.mp hfp₀_zero).resolve_right (fun h => not_lt.mpr (by positivity : (0 : ℝ) ≤ 1 / p₀.toReal) h.2) |>.1
      rw [hint0, mul_zero] at hwb
      exact le_antisymm hwb zero_le
    rw [(eLpNorm_eq_zero_iff hp0).mpr hTf_zero]
    exact zero_le
  -- Degenerate case 2: M₀ = 0
  by_cases hM₀ : M₀ = 0
  · have hTf_zero : T f =ᵐ[ν] 0 := by
      refine ae_zero_of_forall_meas_lt_zero fun t ht => ?_
      have hle_c : ∀ c : ℝ, 0 < c →
          ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤
            ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) < ‖T ({x | ‖f x‖ ≤ c}.indicator f) y‖ₑ} := by
        intro c hc
        have hfH := memLp_truncHigh hp₀0 hp₀_top hp0 hp_top hp₀p hf hc
        have hfL := memLp_truncLow hp0 hp_top hp_lt_p₁ hf hc
        have hsp := hT_sub _ _ hfH hfL
        rw [truncHigh_add_truncLow] at hsp
        have hms := meas_sublinear_split hK hsp ht
        have hH0 : ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) <
            ‖T ({x | c < ‖f x‖}.indicator f) y‖ₑ} = 0 := by
          have hw := weakType_meas_bound hp₀0 hp₀_top hT₀ hfH (by positivity : 0 < t / (2 * (K : ℝ)))
          rw [hM₀, NNReal.coe_zero, zero_div, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hp₀_pos, zero_mul] at hw
          exact le_antisymm hw zero_le
        rw [hH0, zero_add] at hms
        exact hms
      by_cases hp₁_top : p₁ = ∞
      · by_cases hM₁0 : M₁ = 0
        · have hc1 := hle_c 1 zero_lt_one
          have hfL := memLp_truncLow hp0 hp_top hp_lt_p₁ hf zero_lt_one
          have hw1 := (hT₁ _ hfL).2
          rw [ite_eq_left hp₁_top, hM₁0, ENNReal.coe_zero, zero_mul] at hw1
          have hL0 : T ({x | ‖f x‖ ≤ 1}.indicator f) =ᵐ[ν] 0 :=
            (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp (le_antisymm hw1 zero_le)
          have hmeas0 : ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) <
              ‖T ({x | ‖f x‖ ≤ 1}.indicator f) y‖ₑ} = 0 := by
            rw [measure_eq_zero_iff_ae_notMem]
            filter_upwards [hL0] with y hy
            simp only [hy, Pi.zero_apply, enorm_zero, not_lt, zero_le]
          rw [hmeas0] at hc1
          exact le_antisymm hc1 zero_le
        · have hM₁_pos : (0 : ℝ) < M₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hM₁0)
          let c := t / (2 * (K : ℝ) * (M₁ : ℝ))
          have hc_pos : 0 < c := by positivity
          have hcc := hle_c c hc_pos
          have hfL := memLp_truncLow hp0 hp_top hp_lt_p₁ hf hc_pos
          have hw1 := (hT₁ _ hfL).2
          rw [ite_eq_left hp₁_top, hp₁_top] at hw1
          have heLp_fL : eLpNorm ({x | ‖f x‖ ≤ c}.indicator f) ∞ μ ≤ ENNReal.ofReal c := by
            rw [eLpNorm_exponent_top hfL.aestronglyMeasurable]
            refine eLpNormEssSup_le_of_ae_bound (C := c) (Filter.Eventually.of_forall fun x => ?_)
            by_cases hx : ‖f x‖ ≤ c
            · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true]
            · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, norm_zero]; exact le_of_lt hc_pos
          have hbound : eLpNorm (T ({x | ‖f x‖ ≤ c}.indicator f)) ∞ ν ≤
              ENNReal.ofReal (t / (2 * (K : ℝ))) := by
            calc eLpNorm (T ({x | ‖f x‖ ≤ c}.indicator f)) ∞ ν
                ≤ M₁ * eLpNorm ({x | ‖f x‖ ≤ c}.indicator f) ∞ μ := hw1
              _ ≤ M₁ * ENNReal.ofReal c := by gcongr
              _ = ENNReal.ofReal ((M₁ : ℝ) * c) := by
                  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (le_of_lt hM₁_pos)]
              _ = ENNReal.ofReal (t / (2 * (K : ℝ))) := by
                  congr 1; simp only [c]; field_simp
          have hae_le : ∀ᵐ y ∂ν, ‖T ({x | ‖f x‖ ≤ c}.indicator f) y‖ₑ ≤
              ENNReal.ofReal (t / (2 * (K : ℝ))) := by
            rw [eLpNorm_exponent_top (hT₁ _ hfL).1] at hbound
            exact ae_le_eLpNormEssSup.mono fun y hy => hy.trans hbound
          have hmeas0 : ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) <
              ‖T ({x | ‖f x‖ ≤ c}.indicator f) y‖ₑ} = 0 := by
            rw [measure_eq_zero_iff_ae_notMem]
            filter_upwards [hae_le] with y hy
            exact not_lt.mpr hy
          rw [hmeas0] at hcc
          exact le_antisymm hcc zero_le
      · have hp₁0 : p₁ ≠ 0 := ne_of_gt (lt_trans (pos_iff_ne_zero.mpr hp0) hp_lt_p₁)
        have hpp₁ : p.toReal < p₁.toReal := hpp₁_fn hp₁_top
        have hp₁_pos : 0 < p₁.toReal := lt_trans hp_pos hpp₁
        have hfp_lt : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ∞ := by
          have h := hf.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf.aestronglyMeasurable] at h
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 hp_top))] at h
          exact lt_irrefl ∞ h
        have hle_all : ∀ c : ℝ, 0 < c →
            ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤
              ENNReal.ofReal ((M₁ : ℝ) / (t / (2 * (K : ℝ)))) ^ p₁.toReal *
                (ENNReal.ofReal (c ^ (p₁.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) := by
          intro c hc
          have hfL := memLp_truncLow hp0 hp_top hp_lt_p₁ hf hc
          refine (hle_c c hc).trans ?_
          refine (weakType_meas_bound hp₁0 hp₁_top hT₁ hfL (by positivity)).trans ?_
          have hint_le : ∫⁻ x, ‖{x | ‖f x‖ ≤ c}.indicator f x‖ₑ ^ p₁.toReal ∂μ ≤
              ENNReal.ofReal (c ^ (p₁.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun x => ?_
            by_cases hx : ‖f x‖ ≤ c
            · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true, ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp₁_pos),
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp_pos),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hc) _)]
              refine ENNReal.ofReal_le_ofReal ?_
              by_cases hfx0 : ‖f x‖ = 0
              · simp [hfx0, Real.zero_rpow (ne_of_gt hp₁_pos), Real.zero_rpow (ne_of_gt hp_pos)]
              · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
                calc ‖f x‖ ^ p₁.toReal
                    = ‖f x‖ ^ (p₁.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
                      rw [← Real.rpow_add hfx_pos, sub_add_cancel]
                  _ ≤ c ^ (p₁.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
                      gcongr
            · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, enorm_zero,
                ENNReal.zero_rpow_of_pos hp₁_pos, zero_le]
          gcongr
        have hle_zero : ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤ 0 := by
          refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
          rw [zero_add]
          let A : ℝ≥0∞ := ENNReal.ofReal ((M₁ : ℝ) / (t / (2 * (K : ℝ)))) ^ p₁.toReal *
            ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ
          have hA_ne_top : A ≠ ∞ :=
            ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp₁_pos) ENNReal.ofReal_ne_top) hfp_lt.ne
          by_cases hA0 : A = 0
          · have h1 := hle_all 1 zero_lt_one
            rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
            exact h1.trans (by rw [show _ * _ = A from rfl, hA0]; exact zero_le)
          · have hA_pos : 0 < A.toReal := ENNReal.toReal_pos hA0 hA_ne_top
            let c := ((ε : ℝ) / A.toReal) ^ (p₁.toReal - p.toReal)⁻¹
            have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hε) hA_pos) _
            have h1 := hle_all c hc_pos
            have hpow : c ^ (p₁.toReal - p.toReal) = (ε : ℝ) / A.toReal := by
              simp only [c, ← Real.rpow_mul (le_of_lt (div_pos (NNReal.coe_pos.mpr hε) hA_pos)),
                inv_mul_cancel₀ (by linarith : p₁.toReal - p.toReal ≠ 0), Real.rpow_one]
            refine h1.trans_eq ?_
            rw [mul_left_comm]
            change ENNReal.ofReal (c ^ (p₁.toReal - p.toReal)) * A = _
            rw [hpow, ← ENNReal.ofReal_toReal hA_ne_top, ENNReal.toReal_ofReal (le_of_lt hA_pos),
              ← ENNReal.ofReal_mul (le_of_lt (div_pos (NNReal.coe_pos.mpr hε) hA_pos)),
              div_mul_cancel₀ _ (ne_of_gt hA_pos), ENNReal.ofReal_coe_nnreal]
        exact le_antisymm hle_zero zero_le
    rw [(eLpNorm_eq_zero_iff hp0).mpr hTf_zero]
    exact zero_le
  -- Degenerate case 3: M₁ = 0
  by_cases hM₁ : M₁ = 0
  · have hTf_zero : T f =ᵐ[ν] 0 := by
      refine ae_zero_of_forall_meas_lt_zero fun t ht => ?_
      have hfp_lt : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ∞ := by
        have h := hf.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf.aestronglyMeasurable] at h
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 hp_top))] at h
        exact lt_irrefl ∞ h
      have hle_all : ∀ c : ℝ, 0 < c →
          ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤
            ENNReal.ofReal ((M₀ : ℝ) / (t / (2 * (K : ℝ)))) ^ p₀.toReal *
              (ENNReal.ofReal (c ^ (p₀.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) := by
        intro c hc
        have hfH := memLp_truncHigh hp₀0 hp₀_top hp0 hp_top hp₀p hf hc
        have hfL := memLp_truncLow hp0 hp_top hp_lt_p₁ hf hc
        have hsp := hT_sub _ _ hfH hfL
        rw [truncHigh_add_truncLow] at hsp
        have hms := meas_sublinear_split hK hsp ht
        have hL0 : ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) <
            ‖T ({x | ‖f x‖ ≤ c}.indicator f) y‖ₑ} = 0 := by
          by_cases hp₁_top : p₁ = ∞
          · have hw1 := (hT₁ _ hfL).2
            rw [ite_eq_left hp₁_top, hM₁, ENNReal.coe_zero, zero_mul] at hw1
            have hae0 : T ({x | ‖f x‖ ≤ c}.indicator f) =ᵐ[ν] 0 :=
              (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp (le_antisymm hw1 zero_le)
            rw [measure_eq_zero_iff_ae_notMem]
            filter_upwards [hae0] with y hy
            simp only [hy, Pi.zero_apply, enorm_zero, not_lt, zero_le]
          · have hp₁0 : p₁ ≠ 0 := ne_of_gt (lt_trans (pos_iff_ne_zero.mpr hp0) hp_lt_p₁)
            have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁_top
            have hw := weakType_meas_bound hp₁0 hp₁_top hT₁ hfL (by positivity : 0 < t / (2 * (K : ℝ)))
            rw [hM₁, NNReal.coe_zero, zero_div, ENNReal.ofReal_zero,
              ENNReal.zero_rpow_of_pos hp₁_pos, zero_mul] at hw
            exact le_antisymm hw zero_le
        rw [hL0, add_zero] at hms
        refine hms.trans ((weakType_meas_bound hp₀0 hp₀_top hT₀ hfH (by positivity)).trans ?_)
        have hint_le : ∫⁻ x, ‖{x | c < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ ≤
            ENNReal.ofReal (c ^ (p₀.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun x => ?_
          by_cases hx : c < ‖f x‖
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp₀_pos),
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp_pos),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hc) _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hfx_pos : 0 < ‖f x‖ := lt_trans hc hx
            calc ‖f x‖ ^ p₀.toReal
                = ‖f x‖ ^ (p₀.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
                  rw [← Real.rpow_add hfx_pos, sub_add_cancel]
              _ ≤ c ^ (p₀.toReal - p.toReal) * ‖f x‖ ^ p.toReal :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_nonpos hc (le_of_lt hx) (by linarith))
                    (Real.rpow_nonneg (norm_nonneg _) _)
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, enorm_zero,
              ENNReal.zero_rpow_of_pos hp₀_pos, zero_le]
        gcongr
      have hle_zero : ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤ 0 := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        rw [zero_add]
        let A : ℝ≥0∞ := ENNReal.ofReal ((M₀ : ℝ) / (t / (2 * (K : ℝ)))) ^ p₀.toReal *
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ
        have hA_ne_top : A ≠ ∞ :=
          ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp₀_pos) ENNReal.ofReal_ne_top) hfp_lt.ne
        by_cases hA0 : A = 0
        · have h1 := hle_all 1 zero_lt_one
          rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
          exact h1.trans (by rw [show _ * _ = A from rfl, hA0]; exact zero_le)
        · have hA_pos : 0 < A.toReal := ENNReal.toReal_pos hA0 hA_ne_top
          let c := ((ε : ℝ) / A.toReal) ^ (p₀.toReal - p.toReal)⁻¹
          have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hε) hA_pos) _
          have h1 := hle_all c hc_pos
          have hpow : c ^ (p₀.toReal - p.toReal) = (ε : ℝ) / A.toReal := by
            simp only [c, ← Real.rpow_mul (le_of_lt (div_pos (NNReal.coe_pos.mpr hε) hA_pos)),
              inv_mul_cancel₀ (by linarith : p₀.toReal - p.toReal ≠ 0), Real.rpow_one]
          refine h1.trans_eq ?_
          rw [mul_left_comm]
          change ENNReal.ofReal (c ^ (p₀.toReal - p.toReal)) * A = _
          rw [hpow, ← ENNReal.ofReal_toReal hA_ne_top, ENNReal.toReal_ofReal (le_of_lt hA_pos),
            ← ENNReal.ofReal_mul (le_of_lt (div_pos (NNReal.coe_pos.mpr hε) hA_pos)),
            div_mul_cancel₀ _ (ne_of_gt hA_pos), ENNReal.ofReal_coe_nnreal]
      exact le_antisymm hle_zero zero_le
    rw [(eLpNorm_eq_zero_iff hp0).mpr hTf_zero]
    exact zero_le
  -- Main case: 0 < M₀ and 0 < M₁
  have hM₀_pos : (0 : ℝ) < M₀ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hM₀)
  have hM₁_pos : (0 : ℝ) < M₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hM₁)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hTf_sm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf.aestronglyMeasurable]
  -- It suffices to bound ∫⁻ ‖T f‖^p ≤ C^p * (M₀^(1-θ) * M₁^θ)^p * ∫⁻ ‖f‖^p
  suffices hmain : ∫⁻ y, ‖T f y‖ₑ ^ p.toReal ∂ν ≤
      ENNReal.ofReal ((2 * (K : ℝ)) ^ p.toReal *
        (p.toReal / (p.toReal - p₀.toReal) +
          if p₁ = ∞ then 0 else p.toReal / (p₁.toReal - p.toReal)) *
        ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) ^ p.toReal) *
      ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ by
    have hrpow := ENNReal.rpow_le_rpow hmain (by positivity : 0 ≤ 1 / p.toReal)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hrpow
    refine hrpow.trans_eq ?_
    congr 1
    simp only [marcinkiewiczConst, one_div]
    have hcoeff_nn : 0 ≤ p.toReal / (p.toReal - p₀.toReal) +
        if p₁ = ∞ then 0 else p.toReal / (p₁.toReal - p.toReal) := by
      split_ifs with htop
      · linarith [div_pos hp_pos (by linarith : 0 < p.toReal - p₀.toReal)]
      · have hpp₁ := hpp₁_fn htop
        exact add_nonneg (div_nonneg (le_of_lt hp_pos) (by linarith))
          (div_nonneg (le_of_lt hp_pos) (by linarith))
    have hM_nn : 0 ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hcoeff_nn,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt hp_pos), Real.rpow_one,
      ← Real.rpow_mul hM_nn, mul_inv_cancel₀ (ne_of_gt hp_pos), Real.rpow_one]
  rw [lintegral_enorm_rpow_eq_layercake hTf_sm hp_pos]
  by_cases hp₁_top : p₁ = ∞
  · -- Case p₁ = ∞
    let c : ℝ := 1 / (2 * (K : ℝ) * (M₁ : ℝ))
    have hc_pos : 0 < c := by positivity
    have hmeas_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} * ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1)) ≤
          ENNReal.ofReal ((2 * (K : ℝ) * (M₀ : ℝ)) ^ p₀.toReal) *
            ((∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) *
              ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal))) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
      have hfH := memLp_truncHigh hp₀0 hp₀_top hp0 hp_top hp₀p hf hct_pos
      have hfL := memLp_truncLow hp0 hp_top hp_lt_p₁ hf hct_pos
      have hsp := hT_sub _ _ hfH hfL
      rw [truncHigh_add_truncLow] at hsp
      have hms := meas_sublinear_split hK hsp ht_pos
      have hL0 : ν {y | ENNReal.ofReal (t / (2 * (K : ℝ))) <
          ‖T ({x | ‖f x‖ ≤ c * t}.indicator f) y‖ₑ} = 0 := by
        have hw1 := (hT₁ _ hfL).2
        rw [ite_eq_left hp₁_top, hp₁_top] at hw1
        have heLp_fL : eLpNorm ({x | ‖f x‖ ≤ c * t}.indicator f) ∞ μ ≤ ENNReal.ofReal (c * t) := by
          rw [eLpNorm_exponent_top hfL.aestronglyMeasurable]
          refine eLpNormEssSup_le_of_ae_bound (C := c * t) (Filter.Eventually.of_forall fun x => ?_)
          by_cases hx : ‖f x‖ ≤ c * t
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true]
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, norm_zero]; exact le_of_lt hct_pos
        have hbound : eLpNorm (T ({x | ‖f x‖ ≤ c * t}.indicator f)) ∞ ν ≤
            ENNReal.ofReal (t / (2 * (K : ℝ))) := by
          calc eLpNorm (T ({x | ‖f x‖ ≤ c * t}.indicator f)) ∞ ν
              ≤ M₁ * eLpNorm ({x | ‖f x‖ ≤ c * t}.indicator f) ∞ μ := hw1
            _ ≤ M₁ * ENNReal.ofReal (c * t) := by gcongr
            _ = ENNReal.ofReal ((M₁ : ℝ) * (c * t)) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (le_of_lt hM₁_pos)]
            _ = ENNReal.ofReal (t / (2 * (K : ℝ))) := by
                congr 1; simp only [c]; field_simp
        rw [eLpNorm_exponent_top (hT₁ _ hfL).1] at hbound
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [ae_le_eLpNormEssSup (f := T ({x | ‖f x‖ ≤ c * t}.indicator f)) (μ := ν)] with y hy
        exact not_lt.mpr (hy.trans hbound)
      rw [hL0, add_zero] at hms
      have hw0 := weakType_meas_bound hp₀0 hp₀_top hT₀ hfH (by positivity : 0 < t / (2 * (K : ℝ)))
      refine (mul_le_mul_left (hms.trans hw0) _).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hp₀_pos),
        mul_assoc, mul_left_comm _ (∫⁻ x, _ ∂μ), mul_left_comm _ (∫⁻ x, _ ∂μ)]
      congr 1
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hdiv_eq : (M₀ : ℝ) / (t / (2 * (K : ℝ))) = (2 * (K : ℝ) * (M₀ : ℝ)) / t := by
        field_simp
      rw [hdiv_eq, Real.div_rpow (by positivity) (le_of_lt ht_pos)]
      have ht_rpow : t ^ (p.toReal - 1) / t ^ p₀.toReal = t ^ (p.toReal - 1 - p₀.toReal) := by
        rw [← Real.rpow_sub ht_pos]
      calc (2 * (K : ℝ) * (M₀ : ℝ)) ^ p₀.toReal / t ^ p₀.toReal * (p.toReal * t ^ (p.toReal - 1))
          = (2 * (K : ℝ) * (M₀ : ℝ)) ^ p₀.toReal * (p.toReal * (t ^ (p.toReal - 1) / t ^ p₀.toReal)) := by ring
        _ = (2 * (K : ℝ) * (M₀ : ℝ)) ^ p₀.toReal * (p.toReal * t ^ (p.toReal - 1 - p₀.toReal)) := by
            rw [ht_rpow]
    refine (setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hmeas_t)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_truncHigh_tonelli hp₀0 hp₀_top hp0 hp_top hp₀p hf hc_pos, ← mul_assoc]
    refine mul_le_mul_left (le_of_eq ?_) _
    rw [ite_eq_left hp₁_top, add_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1θ : 1 - θ = p₀.toReal / p.toReal := hinv.1 hp₁_top
    have hθ_eq : θ = (p.toReal - p₀.toReal) / p.toReal := by
      have := h1θ; field_simp at this ⊢; linarith
    have hθp : θ * p.toReal = p.toReal - p₀.toReal := by
      rw [hθ_eq, div_mul_cancel₀ _ (ne_of_gt hp_pos)]
    have h1θp : (1 - θ) * p.toReal = p₀.toReal := by
      rw [h1θ, div_mul_cancel₀ _ (ne_of_gt hp_pos)]
    have hc_pow : c ^ (-(p.toReal - p₀.toReal)) = (2 * (K : ℝ) * (M₁ : ℝ)) ^ (p.toReal - p₀.toReal) := by
      simp only [c, one_div]; rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]
    rw [hc_pow,
      Real.mul_rpow (by positivity) (le_of_lt hM₀_pos),
      Real.mul_rpow (by positivity) (le_of_lt hM₁_pos),
      Real.mul_rpow (Real.rpow_nonneg (le_of_lt hM₀_pos) _) (Real.rpow_nonneg (le_of_lt hM₁_pos) _),
      ← Real.rpow_mul (le_of_lt hM₀_pos), ← Real.rpow_mul (le_of_lt hM₁_pos), h1θp, hθp]
    have h2K_add : (2 * (K : ℝ)) ^ p₀.toReal * (2 * (K : ℝ)) ^ (p.toReal - p₀.toReal) =
        (2 * (K : ℝ)) ^ p.toReal := by
      rw [← Real.rpow_add (by positivity), add_sub_cancel]
    calc (2 * (K : ℝ)) ^ p₀.toReal * (M₀ : ℝ) ^ p₀.toReal *
          (p.toReal / (p.toReal - p₀.toReal) *
            ((2 * (K : ℝ)) ^ (p.toReal - p₀.toReal) * (M₁ : ℝ) ^ (p.toReal - p₀.toReal)))
        = ((2 * (K : ℝ)) ^ p₀.toReal * (2 * (K : ℝ)) ^ (p.toReal - p₀.toReal)) *
            (p.toReal / (p.toReal - p₀.toReal)) *
            ((M₀ : ℝ) ^ p₀.toReal * (M₁ : ℝ) ^ (p.toReal - p₀.toReal)) := by ring
      _ = (2 * (K : ℝ)) ^ p.toReal * (p.toReal / (p.toReal - p₀.toReal)) *
            ((M₀ : ℝ) ^ p₀.toReal * (M₁ : ℝ) ^ (p.toReal - p₀.toReal)) := by rw [h2K_add]
  · -- Case p₁ < ∞
    have hp₁0 : p₁ ≠ 0 := ne_of_gt (lt_trans (pos_iff_ne_zero.mpr hp0) hp_lt_p₁)
    have hpp₁ : p.toReal < p₁.toReal := hpp₁_fn hp₁_top
    have hp₁_pos : 0 < p₁.toReal := lt_trans hp_pos hpp₁
    let A₀ : ℝ := 2 * (K : ℝ) * (M₀ : ℝ)
    let A₁ : ℝ := 2 * (K : ℝ) * (M₁ : ℝ)
    have hA₀_pos : 0 < A₀ := by positivity
    have hA₁_pos : 0 < A₁ := by positivity
    let c : ℝ := A₀ ^ (p₀.toReal / (p₁.toReal - p₀.toReal)) *
      A₁ ^ (-(p₁.toReal / (p₁.toReal - p₀.toReal)))
    have hc_pos : 0 < c := by positivity
    have hmeas_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} * ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1)) ≤
          ENNReal.ofReal (A₀ ^ p₀.toReal) *
            ((∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) *
              ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal))) +
          ENNReal.ofReal (A₁ ^ p₁.toReal) *
            ((∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal ∂μ) *
              ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal))) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
      have hfH := memLp_truncHigh hp₀0 hp₀_top hp0 hp_top hp₀p hf hct_pos
      have hfL := memLp_truncLow hp0 hp_top hp_lt_p₁ hf hct_pos
      have hsp := hT_sub _ _ hfH hfL
      rw [truncHigh_add_truncLow] at hsp
      have hms := meas_sublinear_split hK hsp ht_pos
      have hw0 := weakType_meas_bound hp₀0 hp₀_top hT₀ hfH (by positivity : 0 < t / (2 * (K : ℝ)))
      have hw1 := weakType_meas_bound hp₁0 hp₁_top hT₁ hfL (by positivity : 0 < t / (2 * (K : ℝ)))
      have hsum := hms.trans (add_le_add hw0 hw1)
      refine (mul_le_mul_left hsum _).trans_eq ?_
      rw [add_mul]
      congr 1
      · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hp₀_pos),
          mul_assoc, mul_left_comm _ (∫⁻ x, _ ∂μ), mul_left_comm _ (∫⁻ x, _ ∂μ)]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hdiv_eq : (M₀ : ℝ) / (t / (2 * (K : ℝ))) = A₀ / t := by simp only [A₀]; field_simp
        rw [hdiv_eq, Real.div_rpow (le_of_lt hA₀_pos) (le_of_lt ht_pos)]
        have ht_rpow : t ^ (p.toReal - 1) / t ^ p₀.toReal = t ^ (p.toReal - 1 - p₀.toReal) := by
          rw [← Real.rpow_sub ht_pos]
        calc A₀ ^ p₀.toReal / t ^ p₀.toReal * (p.toReal * t ^ (p.toReal - 1))
            = A₀ ^ p₀.toReal * (p.toReal * (t ^ (p.toReal - 1) / t ^ p₀.toReal)) := by ring
          _ = A₀ ^ p₀.toReal * (p.toReal * t ^ (p.toReal - 1 - p₀.toReal)) := by rw [ht_rpow]
      · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hp₁_pos),
          mul_assoc, mul_left_comm _ (∫⁻ x, _ ∂μ), mul_left_comm _ (∫⁻ x, _ ∂μ)]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hdiv_eq : (M₁ : ℝ) / (t / (2 * (K : ℝ))) = A₁ / t := by simp only [A₁]; field_simp
        rw [hdiv_eq, Real.div_rpow (le_of_lt hA₁_pos) (le_of_lt ht_pos)]
        have ht_rpow : t ^ (p.toReal - 1) / t ^ p₁.toReal = t ^ (p.toReal - 1 - p₁.toReal) := by
          rw [← Real.rpow_sub ht_pos]
        calc A₁ ^ p₁.toReal / t ^ p₁.toReal * (p.toReal * t ^ (p.toReal - 1))
            = A₁ ^ p₁.toReal * (p.toReal * (t ^ (p.toReal - 1) / t ^ p₁.toReal)) := by ring
          _ = A₁ ^ p₁.toReal * (p.toReal * t ^ (p.toReal - 1 - p₁.toReal)) := by rw [ht_rpow]
    refine (setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hmeas_t)).trans ?_
    have hadd_lint :
        (∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (A₀ ^ p₀.toReal) *
              ((∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) *
                ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal))) +
            ENNReal.ofReal (A₁ ^ p₁.toReal) *
              ((∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal ∂μ) *
                ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal))))) =
        ENNReal.ofReal (A₀ ^ p₀.toReal) *
            (∫⁻ t in Set.Ioi (0 : ℝ),
              (∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) *
                ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal))) +
          ENNReal.ofReal (A₁ ^ p₁.toReal) *
            (∫⁻ t in Set.Ioi (0 : ℝ),
              (∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal ∂μ) *
                ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal))) := by
      -- Both summands are measurable in t
      have hm1 : AEMeasurable (fun t : ℝ =>
          ENNReal.ofReal (A₀ ^ p₀.toReal) *
            ((∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) *
              ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₀.toReal))))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
        refine (AEMeasurable.mul aemeasurable_const ?_)
        refine AEMeasurable.mul ?_ (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.pow_const _))).aemeasurable
        have hanti : Antitone (fun t : ℝ => ∫⁻ x, ‖{x | c * t < ‖f x‖}.indicator f x‖ₑ ^ p₀.toReal ∂μ) := by
          intro t₁ t₂ ht₁₂
          refine lintegral_mono fun x => ?_
          by_cases hx : c * t₂ < ‖f x‖
          · have hx1 : c * t₁ < ‖f x‖ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht₁₂ (le_of_lt hc_pos)) hx
            simp only [Set.indicator, Set.mem_ofPred_eq, hx, hx1, ite_true, le_refl]
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, enorm_zero,
              ENNReal.zero_rpow_of_pos hp₀_pos, zero_le]
        exact hanti.measurable.aemeasurable
      have hm2 : AEMeasurable (fun t : ℝ =>
          ENNReal.ofReal (A₁ ^ p₁.toReal) *
            ((∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal ∂μ) *
              ENNReal.ofReal (p.toReal * t ^ (p.toReal - 1 - p₁.toReal))))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
        refine (AEMeasurable.mul aemeasurable_const ?_)
        refine AEMeasurable.mul ?_ (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.pow_const _))).aemeasurable
        have hmono : Monotone (fun t : ℝ => ∫⁻ x, ‖{x | ‖f x‖ ≤ c * t}.indicator f x‖ₑ ^ p₁.toReal ∂μ) := by
          intro t₁ t₂ ht₁₂
          refine lintegral_mono fun x => ?_
          by_cases hx : ‖f x‖ ≤ c * t₁
          · have hx2 : ‖f x‖ ≤ c * t₂ := le_trans hx (mul_le_mul_of_nonneg_left ht₁₂ (le_of_lt hc_pos))
            simp only [Set.indicator, Set.mem_ofPred_eq, hx, hx2, ite_true, le_refl]
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false, enorm_zero,
              ENNReal.zero_rpow_of_pos hp₁_pos, zero_le]
        exact hmono.measurable.aemeasurable
      rw [lintegral_add_left' hm1,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hadd_lint,
      lintegral_truncHigh_tonelli hp₀0 hp₀_top hp0 hp_top hp₀p hf hc_pos,
      lintegral_truncLow_tonelli hp0 hp_top hpp₁ hf hc_pos,
      ← mul_assoc, ← mul_assoc, ← add_mul]
    refine mul_le_mul_left (le_of_eq ?_) _
    rw [ite_eq_right hp₁_top,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    -- Exponent algebra matching A₀^(p(1-θ)) * A₁^(pθ)
    have hinv_eq : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ := hinv.2 hp₁_top hp₁0
    have hdiff_pos : 0 < p₁.toReal - p₀.toReal := by linarith
    have hdiff_ne : p₁.toReal - p₀.toReal ≠ 0 := ne_of_gt hdiff_pos
    have h1θp : (1 - θ) * p.toReal = p₀.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal) := by
      have hp_ne : p.toReal ≠ 0 := ne_of_gt hp_pos
      have hp₀_ne : p₀.toReal ≠ 0 := ne_of_gt hp₀_pos
      have hp₁_ne : p₁.toReal ≠ 0 := ne_of_gt hp₁_pos
      field_simp at hinv_eq ⊢
      nlinarith
    have hθp : θ * p.toReal = p₁.toReal * (p.toReal - p₀.toReal) / (p₁.toReal - p₀.toReal) := by
      have hp_ne : p.toReal ≠ 0 := ne_of_gt hp_pos
      have hp₀_ne : p₀.toReal ≠ 0 := ne_of_gt hp₀_pos
      have hp₁_ne : p₁.toReal ≠ 0 := ne_of_gt hp₁_pos
      field_simp at hinv_eq ⊢
      nlinarith
    have hterm1 : A₀ ^ p₀.toReal * c ^ (-(p.toReal - p₀.toReal)) =
        A₀ ^ ((1 - θ) * p.toReal) * A₁ ^ (θ * p.toReal) := by
      have hc_eq : c ^ (-(p.toReal - p₀.toReal)) =
          (A₀ ^ (p₀.toReal / (p₁.toReal - p₀.toReal))) ^ (-(p.toReal - p₀.toReal)) *
          (A₁ ^ (-(p₁.toReal / (p₁.toReal - p₀.toReal)))) ^ (-(p.toReal - p₀.toReal)) :=
        Real.mul_rpow (by positivity) (by positivity)
      rw [hc_eq,
        ← Real.rpow_mul (le_of_lt hA₀_pos), ← Real.rpow_mul (le_of_lt hA₁_pos),
        ← mul_assoc, ← Real.rpow_add hA₀_pos]
      congr 1
      · congr 1; rw [h1θp]; field_simp; ring
      · congr 1; rw [hθp]; field_simp
    have hterm2 : A₁ ^ p₁.toReal * c ^ (p₁.toReal - p.toReal) =
        A₀ ^ ((1 - θ) * p.toReal) * A₁ ^ (θ * p.toReal) := by
      have hc_eq : c ^ (p₁.toReal - p.toReal) =
          (A₀ ^ (p₀.toReal / (p₁.toReal - p₀.toReal))) ^ (p₁.toReal - p.toReal) *
          (A₁ ^ (-(p₁.toReal / (p₁.toReal - p₀.toReal)))) ^ (p₁.toReal - p.toReal) :=
        Real.mul_rpow (by positivity) (by positivity)
      rw [hc_eq,
        ← Real.rpow_mul (le_of_lt hA₀_pos), ← Real.rpow_mul (le_of_lt hA₁_pos),
        mul_left_comm, ← Real.rpow_add hA₁_pos]
      congr 1
      · congr 1; rw [h1θp]; field_simp
      · congr 1; rw [hθp]; field_simp; ring
    have hA_expand : A₀ ^ ((1 - θ) * p.toReal) * A₁ ^ (θ * p.toReal) =
        (2 * (K : ℝ)) ^ p.toReal * ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) ^ p.toReal := by
      simp only [A₀, A₁]
      rw [Real.mul_rpow (by positivity) (le_of_lt hM₀_pos),
        Real.mul_rpow (by positivity) (le_of_lt hM₁_pos),
        Real.mul_rpow (Real.rpow_nonneg (le_of_lt hM₀_pos) _) (Real.rpow_nonneg (le_of_lt hM₁_pos) _),
        ← Real.rpow_mul (le_of_lt hM₀_pos), ← Real.rpow_mul (le_of_lt hM₁_pos)]
      have h2K : (2 * (K : ℝ)) ^ ((1 - θ) * p.toReal) * (2 * (K : ℝ)) ^ (θ * p.toReal) =
          (2 * (K : ℝ)) ^ p.toReal := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      calc (2 * (K : ℝ)) ^ ((1 - θ) * p.toReal) * (M₀ : ℝ) ^ ((1 - θ) * p.toReal) *
            ((2 * (K : ℝ)) ^ (θ * p.toReal) * (M₁ : ℝ) ^ (θ * p.toReal))
          = ((2 * (K : ℝ)) ^ ((1 - θ) * p.toReal) * (2 * (K : ℝ)) ^ (θ * p.toReal)) *
              ((M₀ : ℝ) ^ ((1 - θ) * p.toReal) * (M₁ : ℝ) ^ (θ * p.toReal)) := by ring
        _ = (2 * (K : ℝ)) ^ p.toReal *
              ((M₀ : ℝ) ^ ((1 - θ) * p.toReal) * (M₁ : ℝ) ^ (θ * p.toReal)) := by rw [h2K]
    calc A₀ ^ p₀.toReal * (p.toReal / (p.toReal - p₀.toReal) * c ^ (-(p.toReal - p₀.toReal))) +
          A₁ ^ p₁.toReal * (p.toReal / (p₁.toReal - p.toReal) * c ^ (p₁.toReal - p.toReal))
        = p.toReal / (p.toReal - p₀.toReal) * (A₀ ^ p₀.toReal * c ^ (-(p.toReal - p₀.toReal))) +
          p.toReal / (p₁.toReal - p.toReal) * (A₁ ^ p₁.toReal * c ^ (p₁.toReal - p.toReal)) := by ring
      _ = (p.toReal / (p.toReal - p₀.toReal) + p.toReal / (p₁.toReal - p.toReal)) *
            (A₀ ^ ((1 - θ) * p.toReal) * A₁ ^ (θ * p.toReal)) := by
          rw [hterm1, hterm2]; ring
      _ = (2 * (K : ℝ)) ^ p.toReal *
            (p.toReal / (p.toReal - p₀.toReal) + p.toReal / (p₁.toReal - p.toReal)) *
            ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) ^ p.toReal := by
          rw [hA_expand]; ring

end TruthMines.Analysis.OperatorInterpolation.Proof

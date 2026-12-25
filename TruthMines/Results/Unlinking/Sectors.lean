module

public import TruthMines.Results.Unlinking.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Finiteness under the product normal law

In the sector |x| ≤ |s| the substitution x=st cancels the scale
of the negative moment exactly. The other chart covers the complement. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


variable {F : PairFn} {d : ℕ}

theorem rho_le (x : ℝ) : rho x ≤ c :=
  mul_le_of_le_one_right c_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

def clip (F : PairFn) (d : ℕ) :=
  (Icc (-1 : ℝ) 1).indicator (fun t => inverseRoot d (F t 1))

def sector (F : PairFn) (d : ℕ) (p : ℝ × ℝ) : ℝ :=
  if |p.2| ≤ |p.1| then inverseRoot d (F p.2 p.1) else 0

theorem sector_nn (p : ℝ × ℝ) : 0 ≤ sector F d p := by
  unfold sector
  split
  · exact inv_nn _ _
  · exact le_rfl

theorem Chart.sector_meas (h : Chart F d) : Measurable (sector F d) :=
  Measurable.ite (measurableSet_le continuous_snd.abs.measurable continuous_fst.abs.measurable)
    ((measurable_inverseRoot d).comp (h.cont.measurable.comp measurable_swap)) measurable_const

theorem Chart.subst (h : Chart F d) {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    inverseRoot d (F x s) = |s|⁻¹ * inverseRoot d (F (x/s) 1) := by
  have he := h.scale s (x/s) 1
  rw [mul_div_cancel₀ _ hs, mul_one] at he
  rw [he, inv_scale h.pos]

theorem Chart.sector_eq (h : Chart F d) {s : ℝ} (hs : s ≠ 0) :
    (fun x => sector F d (s,x)) = fun x => |s|⁻¹ * clip F d (x/s) := by
  funext x
  have he : x/s ∈ Icc (-1 : ℝ) 1 ↔ |x| ≤ |s| := by
    rw [mem_Icc, ← abs_le, abs_div, div_le_iff₀ (abs_pos.mpr hs), one_mul]
  simp only [sector, clip, Set.indicator, he, h.subst hs x]
  split <;> simp

theorem Chart.sector_slice (h : Chart F d) {s : ℝ} (hs : s ≠ 0) :
    Integrable (fun x => sector F d (s,x)) γ ∧
      ∫ x, sector F d (s,x) ∂γ ≤ c * ∫ t, clip F d t := by
  have hc : Integrable (clip F d) := (integrable_indicator_iff measurableSet_Icc).mpr
    h.bounded_integral
  have hi : Integrable (fun x => sector F d (s,x)) := by
    rw [h.sector_eq hs]
    exact (hc.comp_div hs).const_mul _
  have hm : ∫ x, sector F d (s,x) = ∫ t, clip F d t := by
    rw [h.sector_eq hs, integral_const_mul, Measure.integral_comp_div, smul_eq_mul,
      inv_mul_cancel_left₀ (abs_ne_zero.mpr hs)]
  have he (x : ℝ) : rho x * sector F d (s,x) ≤ c * sector F d (s,x) :=
    mul_le_mul_of_nonneg_right (rho_le x) (sector_nn _)
  rw [integrable_gamma, integral_gamma]
  constructor
  · refine (hi.const_mul c).mono' (by
      apply Measurable.aestronglyMeasurable
      exact continuous_rho.measurable.mul
        (h.sector_meas.comp (measurable_const.prodMk measurable_id))) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (rho_pos _).le (sector_nn _))]
      exact he x
  · rw [← hm, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ =>
      mul_nonneg (rho_pos _).le (sector_nn _)) (hi.const_mul c) (ae_of_all _ he)

theorem gamma_ae : ∀ᵐ s ∂γ, s ≠ 0 := by
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  exact ae_distinct γ 0

theorem Chart.sector_integrable (h : Chart F d) : Integrable (sector F d) (γ.prod γ) := by
  have hm := h.sector_meas.aestronglyMeasurable (μ := γ.prod γ)
  rw [integrable_prod_iff hm]
  refine ⟨gamma_ae.mono fun s hs => (h.sector_slice hs).1,
    (integrable_const (c * ∫ t, clip F d t)).mono' hm.norm.integral_prod_right' ?_⟩
  filter_upwards [gamma_ae] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [Real.norm_of_nonneg (sector_nn _)]
  exact (h.sector_slice hs).2

def moment (F : PairFn) (d : ℕ) (p : ℝ × ℝ) := inverseRoot d (F p.2 p.1)

theorem Binary.moment_integrable (h : Binary F d) (hs : ¬ Separate F) :
    Integrable (moment F d) (γ.prod γ) := by
  obtain ⟨a, b⟩ := h.charts hs
  have hi := a.sector_integrable.add b.sector_integrable.swap
  refine hi.mono' ((measurable_inverseRoot d).comp
    (h.cont.measurable.comp measurable_swap)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [moment, Real.norm_of_nonneg (inv_nn _ _)]
  change inverseRoot d (F p.2 p.1) ≤ sector F d p + sector (Function.swap F) d p.swap
  rcases le_total |p.2| |p.1| with hl | hr
  · exact (show inverseRoot d (F p.2 p.1) = sector F d p from (ite_eq_left hl).symm).le.trans
      (le_add_of_nonneg_right (sector_nn _))
  · exact (show inverseRoot d (F p.2 p.1) = sector (Function.swap F) d p.swap from
      (ite_eq_left hr).symm).le.trans (le_add_of_nonneg_left (sector_nn _))

end TruthMines.Results.Unlinking

module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer

/-!
# Rank-one cancellation and modulus on the Gauss-fixed space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open _root_.MeasureTheory
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- Multiplication by a continuous scalar function on a compact space
preserves integrability. -/
theorem integrable_weight {f : X → ℂ} (hf : Integrable f μ) (W : C(X, ℝ)) :
    Integrable (fun x => (W x : ℂ) * f x) μ := by
  refine hf.bdd_mul (Complex.continuous_ofReal.comp W.continuous).aestronglyMeasurable
    (c := ‖W‖) ?_
  exact Filter.Eventually.of_forall fun x => (Complex.norm_real _).le.trans (W.norm_coe_le_norm x)

/-- A rank-one subtraction inside the integral is exact on the kernel
of one linear functional. Here `g` is the complex representative of the
pointwise modulus of `f`. -/
theorem integral_comparison {f g : X → ℂ} (hf : Integrable f μ)
    (hg : g =ᵐ[μ] fun x => (‖f x‖ : ℂ)) (K W : C(X, ℝ)) {b c : ℝ} (hb : 0 ≤ b)
    (hK : ∀ x, |K x - c * W x| ≤ b * K x)
    (hzero : (∫ x, (W x : ℂ) * f x ∂μ) = 0) :
    ‖∫ x, (K x : ℂ) * f x ∂μ‖ ≤ b * ‖∫ x, (K x : ℂ) * g x ∂μ‖ := by
  have hi : Integrable (fun x => K x * ‖f x‖) μ :=
    hf.norm.bdd_mul K.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall K.norm_coe_le_norm)
  have he : (∫ x, (K x : ℂ) * f x ∂μ) =
      ∫ x, (K x : ℂ) * f x - (c : ℂ) * ((W x : ℂ) * f x) ∂μ := by
    rw [integral_sub (integrable_weight hf _) ((integrable_weight hf _).const_mul _),
      integral_const_mul, hzero, mul_zero, sub_zero]
  have hv : (∫ x, (K x : ℂ) * g x ∂μ) = ((∫ x, K x * ‖f x‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx, Complex.ofReal_mul]
  rw [he, hv, Complex.norm_real, Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul b) ?_).trans ?_
  · filter_upwards with x
    rw [← mul_assoc, ← sub_mul, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hb

variable {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ}

/-- Gauge pullback commutes with absolute value on the actual Haar-L²
space. The representative of the modulus has the same norm. -/
theorem exists_gauge_modulus (f : gaugeFixed (S := S) (N := N)) :
    ∃ g : gaugeFixed (S := S) (N := N), ‖g‖ = ‖f‖ ∧
      (g.1 : SliceSpace S N → ℂ) =ᵐ[sunProductHaar N (SliceLink S)]
        fun U => (‖f.1 U‖ : ℂ) := by
  have hm := (Lp.memLp f.1).norm.ofReal (K := ℂ)
  let g := hm.toLp _
  have he : (g : SliceSpace S N → ℂ) =ᵐ[sunProductHaar N (SliceLink S)]
      fun U => (‖f.1 U‖ : ℂ) := hm.coeFn_toLp
  have hg : g ∈ gaugeFixed (S := S) (N := N) := by
    refine mem_gaugeFixed.2 fun u => ?_
    have hv := gaugePullLp_apply_ae u f.1
    rw [mem_gaugeFixed.1 f.2 u] at hv
    apply Lp.ext
    refine (gaugePullLp_apply_ae u g).trans
      (((measurePreserving_sliceGauge u).quasiMeasurePreserving.ae_eq_comp he).trans ?_)
    filter_upwards [he, hv] with U hU hvU
    exact (congrArg (fun z : ℂ => (‖z‖ : ℂ)) hvU.symm).trans hU.symm
  refine ⟨⟨g, hg⟩, ?_, he⟩
  change ‖g‖ = ‖f.1‖
  have hn : ∀ᵐ U ∂sunProductHaar N (SliceLink S), ‖g U‖ = ‖f.1 U‖ := by
    filter_upwards [he] with U hU
    rw [hU, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

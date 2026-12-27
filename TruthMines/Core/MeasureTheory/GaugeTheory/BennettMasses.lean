module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BennettSwap
import Mathlib.Tactic

/-!
# Single and double insertion of the bounded swap gates

Changing either sheet choice sends its factor to the same parallel
sum. Thus moments with one or both swaps inserted can be compared
even when the two fillings are different.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

def mark {X : Type*} (f g : X → ℝ) (x : X) := gate (f x) (g x)

theorem single {X : Type*} (a b c : X → ℝ) (x : X) :
    a x * c x * mark a b x = harm (a x) (b x) * c x := by
  rw [mark,mul_right_comm,gate_mul]

theorem single' {X : Type*} (a c d : X → ℝ) (x : X) :
    a x * c x * mark c d x = a x * harm (c x) (d x) := by
  rw [mark,mul_assoc,gate_mul]

theorem double {X : Type*} (a b c d : X → ℝ) (x : X) :
    a x * c x * (mark a b x * mark c d x) = harm (a x) (b x) * harm (c x) (d x) := by
  rw [mark,mark,mul_mul_mul_comm,gate_mul,gate_mul]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a c : X → ℝ} {A B : ℝ} {τ : X ≃ᵐ X}

local notation "b" => (a ∘ τ)
local notation "d" => (c ∘ τ)
local notation "E" => moment μ a b c d
local notation "F" => apply4 a b c d

namespace Stage

theorem finite_mark {f g v : X → ℝ} (h : Integrable (fun x => f x * v x) μ)
    (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    Integrable (fun x => f x * v x * mark f g x) μ := by
  apply h.norm.mono' ?_ ?_
  · apply h.aestronglyMeasurable.mul
    exact ((mg.div (mf.add mg)) : Measurable (mark f g)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      obtain ⟨hp,hq⟩ := gate_pos (hf x) (hg x)
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < mark f g x from hp)]
      exact mul_le_of_le_one_right (abs_nonneg _) hq.le

theorem exchange_left (h : Stage μ τ a c A B) :
    (∫ x, a x*c x*mark a b x ∂μ) = E first/4 ∧
    (∫ x, b x*c x*mark b a x ∂μ) = E first/4 := by
  have hi := finite_mark h.fixed h.left (h.left.comp τ.measurable)
    h.pos (fun x => h.pos (τ x))
  have hj : Integrable (fun x => a (τ x)*c (τ x)*mark a b (τ x)) μ :=
    h.meas.integrable_comp_of_integrable hi
  have hh := h.meas.integral_comp' (fun x => a x*c x*mark a b x)
  have he : F first = fun x => 2*((a x*c x*mark a b x) +
      (a (τ x)*c (τ x)*mark a b (τ x))) := by
    ext x
    simp only [apply4,first,single,Function.comp_apply,
      show ∀ x, τ (τ x) = x from h.swap]
    rw [harm_comm (a (τ x)) (a x)]
    ring
  have hu : (∫ x, a x*c x*mark a b x ∂μ) = E first/4 := by
    unfold moment
    rw [he,integral_const_mul,integral_add hi hj]
    linarith only [hh]
  exact ⟨hu,by simpa only [single,harm_comm (b _) (a _)] using hu⟩

theorem exchange_right (h : Stage μ τ a c A B) :
    (∫ x, a x*c x*mark c d x ∂μ) = E second/4 ∧
    (∫ x, b x*c x*mark c d x ∂μ) = E second/4 := by
  have hu : Integrable (fun x => c x*a x) μ := by
    simpa only [mul_comm] using h.fixed
  have hi : Integrable (fun x => a x*c x*mark c d x) μ := by
    simpa only [mul_comm] using finite_mark hu h.right (h.right.comp τ.measurable)
      h.pos' (fun x => h.pos' (τ x))
  have hj : Integrable (fun x => a (τ x)*c (τ x)*mark c d (τ x)) μ :=
    h.meas.integrable_comp_of_integrable hi
  have hh := h.meas.integral_comp' (fun x => a x*c x*mark c d x)
  have he : F second = fun x => 2*((a x*c x*mark c d x) +
      (a (τ x)*c (τ x)*mark c d (τ x))) := by
    ext x
    simp only [apply4,second,single',Function.comp_apply,
      show ∀ x, τ (τ x) = x from h.swap]
    rw [harm_comm (c (τ x)) (c x)]
    ring
  have hv : (∫ x, a x*c x*mark c d x ∂μ) = E second/4 := by
    unfold moment
    rw [he,integral_const_mul,integral_add hi hj]
    linarith only [hh]
  refine ⟨hv,?_⟩
  rw [← hv,← hh]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [single',Function.comp_apply,show ∀ x, τ (τ x) = x from h.swap]
    rw [harm_comm (c (τ x)) (c x)]
    rw [mark,mul_assoc,gate_mul,Function.comp_apply]

theorem exchange_both :
    (∫ x, a x*c x*(mark a b x*mark c d x) ∂μ) = E joint/8 ∧
    (∫ x, b x*c x*(mark b a x*mark c d x) ∂μ) = E joint/8 := by
  have he : F joint = fun x => 8*(harm (a x) (b x)*harm (c x) (d x)) := by
    ext x
    simp only [apply4,joint,mul_assoc]
  unfold moment
  rw [he,integral_const_mul]
  constructor
  · simp_rw [double]
    ring
  simp_rw [double]
  rw [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [harm_comm (b x)]

end Stage

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

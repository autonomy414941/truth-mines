module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BennettParallel
import Mathlib.Tactic

/-!
# Integrated replacement inequalities

The pointwise comparison is homogeneous in each seam. Its integral
only uses a signed discrepancy, which is nonnegative by the skew
contrast identity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a b c d : X → ℝ} {A B D : ℝ}

def apply4 (a b c d : X → ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ) : X → ℝ :=
  fun x => L (a x) (b x) (c x) (d x)

def moment (μ : Measure X) (a b c d : X → ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ) :=
  ∫ x, apply4 a b c d L x ∂μ

structure Pairing (μ : Measure X) (a b c d : X → ℝ) (A B : ℝ) : Prop where
  pa : ∀ x, 0 < a x
  pb : ∀ x, 0 < b x
  pc : ∀ x, 0 < c x
  pd : ∀ x, 0 < d x
  long : 0 < B
  mass : moment μ a b c d volume = A+B
  exchanged : (∫ x, a x * d x + b x * c x ∂μ) = 2*B
  exFinite : Integrable (fun x => a x*d x+b x*c x) μ
  finite : Integrable (apply4 a b c d volume) μ
  left : Integrable (apply4 a b c d first) μ
  right : Integrable (apply4 a b c d second) μ
  both : Integrable (apply4 a b c d joint) μ

namespace Pairing

local notation "E" => moment μ a b c d
local notation "F" => apply4 a b c d

theorem split (h : Pairing μ a b c d A B) :
    Integrable (F gap) μ ∧ E gap = 4*B-E first-E second := by
  have hi : Integrable (fun x => 2*(a x*d x+b x*c x)) μ := h.exFinite.const_mul _
  have hj : Integrable (fun x => 2*(a x*d x+b x*c x)-F first x) μ := hi.sub h.left
  refine ⟨hj.sub h.right,?_⟩
  change (∫ x, 2*(a x*d x+b x*c x)-F first x-F second x ∂μ) = _
  rw [integral_sub hj h.right,integral_sub hi h.left,integral_const_mul,h.exchanged]
  unfold moment
  ring

theorem near (h : Pairing μ a b c d A B) :
    1000*|E first-E second| ≤ 500000*E gap + 2*(A+B)-E first-E second := by
  have hi : Integrable (fun x => 500000*F gap x) μ := h.split.1.const_mul _
  have hj : Integrable (fun x => 2*F volume x) μ := h.finite.const_mul _
  have hk : Integrable (fun x => 500000*F gap x+2*F volume x) μ := hi.add hj
  have hl : Integrable (fun x => 500000*F gap x+2*F volume x-F first x) μ := hk.sub h.left
  have hm : Integrable (fun x => |F first x-F second x|) μ := (h.left.sub h.right).abs
  have hh := integral_mono (μ := μ) (hm.const_mul 1000) (hl.sub h.right)
    (fun x => within (h.pa x) (h.pb x) (h.pc x) (h.pd x))
  change (∫ x, 1000*|F first x-F second x| ∂μ) ≤
    ∫ x, 500000*F gap x+2*F volume x-F first x-F second x ∂μ at hh
  rw [integral_const_mul,integral_sub hl h.right,integral_sub hk h.left,
    integral_add hi hj,integral_const_mul,integral_const_mul] at hh
  rw [← h.mass]
  have ha := abs_integral_le_integral_abs (μ := μ) (f := fun x => F first x-F second x)
  rw [integral_sub h.left h.right] at ha
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1000)).trans hh

theorem bound (h : Pairing μ a b c d A B) :
    E first ≤ A+B ∧ E second ≤ A+B ∧ E first+E second-(A+B) ≤ E joint ∧
    E joint ≤ E first ∧ E joint ≤ E second := by
  have hb (x : X) := bounds (h.pa x) (h.pb x) (h.pc x) (h.pd x)
  have hi : Integrable (fun x => F first x+F second x) μ := h.left.add h.right
  rw [← h.mass]
  refine ⟨integral_mono h.left h.finite (fun x => (hb x).1.2),
    integral_mono h.right h.finite (fun x => (hb x).2.1.2),?_,
    integral_mono h.both h.left (fun x => (hb x).2.2.2.2.1),
    integral_mono h.both h.right (fun x => (hb x).2.2.2.2.2)⟩
  unfold moment
  rw [← integral_add h.left h.right,← integral_sub hi h.finite]
  exact integral_mono (hi.sub h.finite) h.both (fun x => (hb x).2.2.2.1)

theorem result (h : Pairing μ a b c d A B) (hc : A ≤ 1.004933^2*B)
    (hd : E gap ≤ 2e-8 * B) :
    Prices (A/B) (E first/B) (E second/B) (E joint/B) := by
  have hb := h.long
  have he := h.split.2
  have hp : 0 ≤ E gap :=
    integral_nonneg (fun x => (gap_bounds (h.pa x) (h.pb x) (h.pc x) (h.pd x)).1)
  obtain ⟨hp₁,hq₁,hf₁,hf₂,hf₃⟩ := h.bound
  have hh := h.near
  constructor
  · exact (div_le_iff₀ hb).mpr hc
  · field_simp
    linarith only [hp₁]
  · field_simp
    linarith only [hq₁]
  · field_simp
    linarith only [he,hp]
  · field_simp
    linarith only [he,hd]
  · rw [← sub_div,abs_div,abs_of_pos hb]
    field_simp
    linarith only [he,hh]
  · field_simp
    linarith only [hf₁]
  · exact div_le_div_of_nonneg_right hf₂ hb.le
  exact div_le_div_of_nonneg_right hf₃ hb.le

end Pairing

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

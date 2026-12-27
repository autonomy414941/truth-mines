module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# A three-orientation fourth moment on the paired spatial law

The horizontal orientation supplies a fourth moment. Vertical marks give
the other two mixed estimates, including a negative square from the
difference of the two vertical orientations. The identity is pointwise.
The three estimates can be supplied separately under one probability law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

open _root_.MeasureTheory

def weight (x y z : ℝ) : ℝ :=
  x^4 + 4 * (x^3 * (y + z)) + 9/2 * (x^2 * ((y + z)^2 - (y - z)^2 / 3))

theorem cyclic (x y z : ℝ) :
    (x + y + z)^4 = weight x y z + weight y z x + weight z x y := by
  unfold weight
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y Z : Ω → ℝ} {a b c : ℝ}

/-- The numbers in a row are upper estimates for the three corresponding
integrals. Absolute values can be used to verify the last two estimates. -/
structure Row (μ : Measure Ω) (X Y Z : Ω → ℝ) (a b c : ℝ) : Prop where
  i₄ : Integrable (fun t => (X t)^4) μ
  i₃ : Integrable (fun t => (X t)^3 * (Y t + Z t)) μ
  i₂ : Integrable (fun t => (X t)^2 * ((Y t + Z t)^2 - (Y t - Z t)^2/3)) μ
  m₄ : (∫ t, (X t)^4 ∂μ) ≤ a
  m₃ : (∫ t, (X t)^3 * (Y t + Z t) ∂μ) ≤ b
  m₂ : (∫ t, (X t)^2 * ((Y t + Z t)^2 - (Y t - Z t)^2/3) ∂μ) ≤ c

theorem Row.integrable (h : Row μ X Y Z a b c) :
    Integrable (fun t => weight (X t) (Y t) (Z t)) μ :=
  (h.i₄.add (h.i₃.const_mul 4)).add (h.i₂.const_mul (9/2))

theorem Row.bound (h : Row μ X Y Z a b c) :
    (∫ t, weight (X t) (Y t) (Z t) ∂μ) ≤ a + 4*b + 9/2*c := by
  unfold weight
  erw [integral_add (h.i₄.add (h.i₃.const_mul 4)) (h.i₂.const_mul (9/2)),
    integral_add h.i₄ (h.i₃.const_mul 4), integral_const_mul, integral_const_mul]
  linarith only [h.m₄, h.m₃, h.m₂]

def fourth (μ : Measure Ω) (X Y Z : Ω → ℝ) : ℝ :=
  ∫ t, (X t + Y t + Z t)^4 ∂μ

theorem three_rows (h₁ : Row μ X Y Z a b c) (h₂ : Row μ Y Z X a b c)
    (h₃ : Row μ Z X Y a b c) : fourth μ X Y Z ≤ 3*a + 12*b + 27/2*c := by
  unfold fourth
  simp_rw [cyclic]
  erw [integral_add (h₁.integrable.add h₂.integrable) h₃.integrable,
    integral_add h₁.integrable h₂.integrable]
  linarith only [h₁.bound, h₂.bound, h₃.bound]

theorem three_rows_109 (h₁ : Row μ X Y Z 23160.085 5536.605 12628.681)
    (h₂ : Row μ Y Z X 23160.085 5536.605 12628.681)
    (h₃ : Row μ Z X Y 23160.085 5536.605 12628.681) :
    fourth μ X Y Z ≤ 306407 :=
  (three_rows h₁ h₂ h₃).trans (by norm_num)

theorem three_rows_110 (h₁ : Row μ X Y Z 23669.311 6048.367 13284.064)
    (h₂ : Row μ Y Z X 23669.311 6048.367 13284.064)
    (h₃ : Row μ Z X Y 23669.311 6048.367 13284.064) :
    fourth μ X Y Z ≤ 322924 :=
  (three_rows h₁ h₂ h₃).trans (by norm_num)

end TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

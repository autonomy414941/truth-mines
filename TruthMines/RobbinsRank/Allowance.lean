module

public import TruthMines.RobbinsRank.Interpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The drift comparison and the time quadrature
-/

@[expose] public section

namespace TruthMines.RobbinsRank

noncomputable section

open Finset

open MeasureTheory

/-- Advantage of the action at scaled score x over accepting below 2,
for continuation margin D and a time-dependent allowance C. -/
def gain (D : ℝ → ℝ) (accept : ℝ → Bool) (C x : ℝ) : ℝ :=
  if x ≤ 2 then (if accept x then 0 else C - D x)
  else (if accept x then D x - C else 0)

def residual (D φ : ℝ → ℝ) (C x : ℝ) : ℝ :=
  hinge ((if x ≤ 2 then C - D x else D x - C) - φ x)

def side (φ : ℝ → ℝ) (left : Bool) (x : ℝ) : ℝ :=
  if decide (x ≤ 2) = left then φ x else 0

/-- The nonzero gains all lie on the same side of the reference threshold.
Either side can therefore spend the *whole* allowance 2C−C'. -/
theorem policy_comparison (μ : Measure ℝ) (D φ : ℝ → ℝ) (accept : ℝ → Bool)
    (C U : ℝ) (hd : Antitone D) (hφ : ∀ x, 0 ≤ φ x)
    (hg : Integrable (gain D accept C) μ) (hr : Integrable (residual D φ C) μ)
    (hs : ∀ i, Integrable (side φ i) μ)
    (hu : ∀ i, (∫ x, side φ i x ∂μ) ≤ U) :
    (∫ x, gain D accept C x ∂μ) - U ≤ ∫ x, residual D φ C x ∂μ := by
  let left := decide (D 2 ≤ C)
  have he (x : ℝ) : gain D accept C x ≤ residual D φ C x + side φ left x := by
    have hp : 0 ≤ residual D φ C x := le_max_right _ _
    have hq := hφ x
    by_cases hx : x ≤ 2
    · have h := hd hx
      by_cases hl : D 2 ≤ C
      · have hk : C - D x - φ x ≤ residual D φ C x := by
          simp only [residual, hx, ite_true]
          exact le_max_left _ _
        cases ha : accept x <;> simp only [gain, ha, hx, side, left, hl, decide_true, ite_true,
          Bool.false_eq_true, ite_false] <;> linarith
      · cases ha : accept x <;> simp [gain, ha, hx, side, left, hl] <;> linarith
    · have h := hd (le_of_not_ge hx)
      by_cases hl : D 2 ≤ C
      · cases ha : accept x <;> simp [gain, ha, hx, side, left, hl] <;> linarith
      · have hk : D x - C - φ x ≤ residual D φ C x := by
          simp only [residual, hx, ite_false]
          exact le_max_left _ _
        cases ha : accept x <;> simp [gain, ha, hx, side, left, hl] <;> linarith
  have hh := integral_mono hg (hr.add (hs left)) he
  rw [Pi.add_def, integral_add hr (hs left)] at hh
  linarith [hu left]

/-- At fixed endpoints the deterministic contribution to the hinge is
a quadratic in v. Only C contributes to the chord error. -/
def quadratic (a b c v : ℝ) : ℝ := a*v^2 + b*v + c

lemma time_chord (a b c l r t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let f := quadratic a b c
    let error := |a| *(r-l)^2/4
    hinge (f (blend t l r)) ≤ blend t (hinge (f l + error)) (hinge (f r + error)) := by
  dsimp only
  apply le_trans _ (hinge_chord ht ht')
  apply hinge_mono
  have he := mul_le_mul_of_nonneg_right (neg_le_abs a) (mul_nonneg
    (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (r-l)))
  have hh := mul_le_mul_of_nonneg_right (show t*(1-t) ≤ 1/4 by nlinarith [sq_nonneg (t-1/2)])
    (mul_nonneg (abs_nonneg a) (sq_nonneg (r-l)))
  unfold quadratic blend
  linarith

/-- The integral mean of a product of two chords on an interval.
Here w is a decreasing positive weight and the two f values are
nonnegative upper bounds on the endpoint contributions. -/
lemma weighted_chord (w₀ w₁ f₀ f₁ : ℝ) (hw : w₁ ≤ w₀) (hf : 0 ≤ f₁) :
    ((2*w₀+w₁)*f₀+(w₀+2*w₁)*f₁)/6 ≤ ((2*w₀+w₁)/3)*((f₀+f₁)/2) := by
  linarith [mul_nonneg (sub_nonneg.mpr hw) hf]

end

end TruthMines.RobbinsRank

module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# A normalized pair pin between two explicit Wilson weights

The moment generating function is left abstract on a probability space.
For sphere applications X is the real part of a Haar quaternion and the
angular symmetry supplies the equality of the two exponential moments.
-/

@[expose] public section
namespace PinSandwich
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hx : Measurable X) (hb : ∀ w, |X w| ≤ 1)

def Z (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) := ∫ w, exp (t*X w) ∂μ

include hx hb in
theorem mgf_int (t : ℝ) : Integrable (fun w => exp (t*X w)) μ := by
  refine (integrable_const (μ := μ) (exp |t|)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hb w) (abs_nonneg t))

include hx hb in
theorem shift {x y : ℝ} (h : x ≤ y) : Z μ X x ≤ exp (y-x) * Z μ X y := by
  unfold Z
  rw [← integral_const_mul]
  refine integral_mono (mgf_int hx hb _) ((mgf_int hx hb _).const_mul _) fun w => ?_
  rw [← exp_add, exp_le_exp]
  have hl := (abs_le.mp (hb w)).1
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ X w + 1 by linarith)]

include hx hb in
theorem increase (he : ∀ t, Z μ X (-t) = Z μ X t)
    {x y : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ y) : Z μ X x ≤ Z μ X y := by
  have hh : Z μ X x + Z μ X (-x) ≤ Z μ X y + Z μ X (-y) := by
    unfold Z
    rw [← integral_add (mgf_int hx hb x) (mgf_int hx hb (-x)),
      ← integral_add (mgf_int hx hb y) (mgf_int hx hb (-y))]
    refine integral_mono ((mgf_int hx hb x).add (mgf_int hx hb (-x)))
      ((mgf_int hx hb y).add (mgf_int hx hb (-y))) fun w => ?_
    simp only [neg_mul]
    have haux {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
        exp p + exp (-p) ≤ exp q + exp (-q) := by
      rw [exp_neg, exp_neg]
      have hu := Real.exp_le_exp.mpr hpq
      have hv := Real.one_le_exp hp
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
        (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hv (hv.trans hu)))]
    rcases le_total 0 (X w) with h|h
    · exact haux (mul_nonneg h₁ h) (mul_le_mul_of_nonneg_right h₂ h)
    · rw [add_comm (exp _), add_comm (exp (y * _))]
      simpa only [mul_neg, neg_neg] using haux (mul_nonneg h₁ (neg_nonneg.mpr h))
        (mul_le_mul_of_nonneg_right h₂ (neg_nonneg.mpr h))
  rw [he, he] at hh
  linarith

def correction (μ : Measure Ω) (X : Ω → ℝ) (b w r : ℝ) :=
  b*w + log (Z μ X (b*r)) - log (Z μ X (b*8))

include hx hb in
theorem bound (he : ∀ t, Z μ X (-t) = Z μ X t)
    {b w r : ℝ} (h : 0 < b) (h₀ : 0 ≤ r) (h₁ : r ≤ 8) (h₂ : 8-r ≤ w) :
    correction μ X b w r ∈ Set.Icc 0 (b*w) := by
  have pos (t : ℝ) : 0 < Z μ X t := by
    have pp : Z μ X 0 = 1 := by simp [Z]
    have lo : 0 ≤ t ∨ 0 ≤ -t := by grind
    rcases lo with hp|hp
    · exact lt_of_lt_of_le (by rw [pp]; norm_num : 0 < Z μ X 0) (increase hx hb he le_rfl hp)
    · rw [← he t]
      exact lt_of_lt_of_le (by rw [pp]; norm_num : 0 < Z μ X 0) (increase hx hb he le_rfl hp)
  constructor
  · have aux := Real.log_le_log (pos (-(b*8))) (shift (μ := μ) hx hb
      (x := -(b*8)) (y := -(b*r)) (neg_le_neg (mul_le_mul_of_nonneg_left h₁ h.le)))
    rw [he, he, log_mul (exp_pos _).ne' (pos _).ne', log_exp] at aux
    unfold correction
    linarith only [aux,mul_le_mul_of_nonneg_left h₂ h.le]
  · have hh := Real.log_le_log (pos (b*r)) (increase hx hb he (mul_nonneg h.le h₀)
      (mul_le_mul_of_nonneg_left h₁ h.le))
    unfold correction
    linarith


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

include hx hb in
theorem star (he : ∀ t, Z μ X (-t) = Z μ X t) {b : ℝ} (h : 0 < b)
    (a v s : E) (ha : ‖a‖ = 1) (hs : ‖s‖ ≤ 4) :
    let z := (4 : ℝ) • a + s
    let q := b*(8-⟪v,z⟫)
    let w := 4-⟪a,s⟫
    let r := b*(w-⟪v,z⟫) + log (Z μ X (b*‖z‖)) - log (Z μ X (b*8)) + b*8
    q ≤ r ∧ r ≤ q + b*w := by
  let z := (4 : ℝ) • a + s
  have hz : ‖z‖ ≤ 8 := by
    refine (norm_add_le _ s).trans ?_
    rw [norm_smul, ha, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  have hl : 8-‖z‖ ≤ 4-⟪a,s⟫ := by
    have hu := real_inner_le_norm a z
    rw [ha, one_mul, show z = (4 : ℝ) • a + s from rfl, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ha] at hu
    change 8-‖(4 : ℝ) • a+s‖ ≤ _
    linarith
  have hw := bound hx hb he h (norm_nonneg _) hz hl
  rw [Set.mem_Icc] at hw
  unfold correction z at hw
  dsimp only
  constructor <;> linarith only [hw.1, hw.2]

theorem refill {N M b R : ℝ} (f : Ω → ℝ) (hf : Integrable f μ)
    (hg : Integrable (fun w => exp (f w)) μ) (hav : 0 ≤ ∫ w, f w ∂μ)
    (hup : N ≤ exp (b*R)*M) (hm : 0 ≤ M) :
    N ≤ exp (b*R) * M * (∫ w, exp (f w) ∂μ) := by
  have hi : (∫ w, f w + 1 ∂μ) ≤ ∫ w, exp (f w) ∂μ :=
    integral_mono (hf.add (integrable_const 1)) hg fun w => Real.add_one_le_exp _
  rw [integral_add hf (integrable_const _)] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  exact hup.trans (le_mul_of_one_le_right (mul_nonneg (exp_pos _).le hm) (by linarith))

theorem product_loss {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc 0 1) : 1-∏ i ∈ s, (1-q i) ≤ ∑ i ∈ s, q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have ht : (∏ j ∈ t, (1-q j)) ≤ 1 := by
      clear hi ih
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [Finset.prod_insert hj]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr (hq j).2) ih).trans (sub_le_self 1 (hq j).1)
    linarith only [ih, mul_nonneg (hq i).1 (sub_nonneg.mpr ht)]

end
end PinSandwich


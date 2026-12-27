module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Iterated tensor pullback in the rooted Wilson correction

The signed matrices multiply before absolute values are taken. A row
estimate on their product is enough for the top derivative. The measure
of the fluctuation history can depend on all the intermediate fields.
-/

@[expose] public section
namespace WindowPullback
open MeasureTheory
noncomputable section

variable {p : ℕ} {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Coeff (p : ℕ) (X : Type*) := (Fin p → X) → ℝ

def pull (a : Coeff p X) (T : Matrix X Y ℝ) : Coeff p Y :=
  fun y => ∑ x, a x * ∏ i, T (x i) (y i)

def cost (w a : Coeff p X) : ℝ := ∑ x, w x * |a x|

omit [Fintype Z] in
theorem cost_nonneg {w : Coeff p X} (hw : ∀ x, 0 ≤ w x) (a : Coeff p X) :
    0 ≤ cost w a :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)

omit [Fintype Z] in
theorem chain (a : Coeff p X) (T : Matrix X Y ℝ) (S : Matrix Y Z ℝ) :
    pull (pull a T) S = pull a (T * S) := by
  funext z
  simp only [pull, Finset.sum_mul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

omit [Fintype Z] [Fintype X] in
theorem per_tuple (T : Matrix X Y ℝ) (h : X → Y → ℝ) (r : ℝ)
    (hh : ∀ x y, 0 ≤ h x y) (hr : ∀ x, ∑ y, h x y * |T x y| ≤ r) (x : Fin p → X) :
    (∑ y : Fin p → Y, (∏ i, h (x i) (y i)) * |∏ i, T (x i) (y i)|) ≤ r ^ p := by
  have hb (i : Fin p) : 0 ≤ ∑ y, h (x i) y * |T (x i) y| :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hh _ _) (abs_nonneg _)
  have ha := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => hb i) (fun i _ => hr (x i))
  rw [Fintype.prod_sum] at ha
  simpa only [Finset.abs_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using ha

omit [Fintype Z] in
/-- Weight comparison includes the bounded displacement from one choice of
root to the next. All fine and coarse spatial slots are summed. -/
theorem row (a w : Coeff p X) (v : Coeff p Y)
    (T : Matrix X Y ℝ) (h : X → Y → ℝ) {c r : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y) (hc : 0 ≤ c)
    (hh : ∀ x y, 0 ≤ h x y)
    (hd : ∀ x y, v y ≤ c * w x * ∏ i, h (x i) (y i))
    (hr : ∀ x, ∑ y, h x y * |T x y| ≤ r) :
    cost v (pull a T) ≤ c * r ^ p * cost w a := by
  calc
    _ ≤ ∑ y, v y * ∑ x, |a x * ∏ i, T (x i) (y i)| :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hv y)
    _ = ∑ x, ∑ y, v y * |a x * ∏ i, T (x i) (y i)| := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      unfold cost
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ ≤ c * w x * |a x| *
            ∑ y : Fin p → Y, (∏ i, h (x i) (y i)) * |∏ i, T (x i) (y i)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          apply (mul_le_mul_of_nonneg_right (hd x y) (abs_nonneg _)).trans
          rw [abs_mul]
          exact le_of_eq (by ring)
        _ ≤ c * w x * |a x| * r ^ p :=
          mul_le_mul_of_nonneg_left (per_tuple T h r hh hr x)
            (mul_nonneg (mul_nonneg hc (hw x)) (abs_nonneg _))
        _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pass a pathwise bound through the full law. This avoids interchanging
the supremum over input fields and the sum over spatial slots. -/
theorem average (v : Coeff p Y) (f : Ω → Coeff p Y) {B : ℝ}
    (hv : ∀ y, 0 ≤ v y)
    (hf : ∀ y, Integrable (fun ω => f ω y) μ)
    (hb : ∀ᵐ ω ∂μ, cost v (f ω) ≤ B) :
    cost v (fun y => ∫ ω, f ω y ∂μ) ≤ B := by
  have hi (y) : Integrable (fun ω => v y * |f ω y|) μ :=
    (hf y).abs.const_mul _
  calc
    _ ≤ ∑ y, v y * ∫ ω, |f ω y| ∂μ :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (hv y)
    _ = ∫ ω, cost v (f ω) ∂μ := by
      unfold cost
      rw [integral_finsetSum _ fun y _ => hi y]
      simp only [integral_const_mul]
    _ ≤ ∫ _ : Ω, B ∂μ :=
      integral_mono_ae (integrable_finsetSum _ fun y _ => hi y) (integrable_const _) hb
    _ = B := by simp

variable {I : Type*} [Fintype I]

theorem cost_sum (v : Coeff p Y) (hv : ∀ y, 0 ≤ v y) (f : I → Coeff p Y) :
    cost v (fun y => ∑ i, f i y) ≤ ∑ i, cost v (f i) := by
  calc
    _ ≤ ∑ y, v y * ∑ i, |f i y| :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hv y)
    _ = _ := by
      simp only [Finset.mul_sum, cost]
      rw [Finset.sum_comm]

/-- For a block of side D, take I to be the set of its D^4 descendants.
The matrix T is the composed lift after the infinitesimal gauge correction.
Weight h measures displacement in final lattice units. -/
theorem direct (a : Ω → I → Coeff p X) (w : I → Coeff p X) (v : Coeff p Y)
    (T : Ω → Matrix X Y ℝ) (h : X → Y → ℝ) {c r K : ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hv : ∀ y, 0 ≤ v y) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hh : ∀ x y, 0 ≤ h x y)
    (hd : ∀ i x y, v y ≤ c * w i x * ∏ j, h (x j) (y j))
    (ht : ∀ᵐ ω ∂μ, ∀ x, ∑ y, h x y * |T ω x y| ≤ r)
    (ha : ∀ᵐ ω ∂μ, ∀ i, cost (w i) (a ω i) ≤ K)
    (hi : ∀ y, Integrable (fun ω => ∑ i, pull (a ω i) (T ω) y) μ)
    (hsmall : (Fintype.card I : ℝ) * (c * r ^ p) ≤ 1 / 4) :
    cost v (fun y => ∫ ω, ∑ i, pull (a ω i) (T ω) y ∂μ) ≤ K / 4 := by
  apply average v (fun ω y => ∑ i, pull (a ω i) (T ω) y) hv hi
  filter_upwards [ht, ha] with ω hrow hcost
  calc
    _ ≤ ∑ i, cost v (pull (a ω i) (T ω)) := cost_sum v hv _
    _ ≤ ∑ _i : I, c * r ^ p * K := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (row (a ω i) (w i) v (T ω) h (hw i) hv hc hh (hd i) hrow).trans
        (mul_le_mul_of_nonneg_left (hcost i) (by positivity))
    _ = (Fintype.card I : ℝ) * (c * r ^ p) * K := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall hK]

end
end WindowPullback


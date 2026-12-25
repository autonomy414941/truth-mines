module

public import TruthMines.Results.SpinTransport.Smoothing
public import TruthMines.Results.SpinTransport.Product

/-!
# Time increments of the smoothed tensor

Expanding the product increment in the order of the two Pauli factors
leaves one leg at time zero and one leg at time `t`. Sum the triangle
in a different direction in the two terms. Each then contains the
increment of a box profile times one ordinary spin block.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

variable {n p m l r : ℕ} {b t w : ℝ}

private lemma expand_step (n p m l : ℕ) (t : ℝ) :
    step (generator n) t (tail n p m l) =
      (∑ j ∈ range m, step (generator n) t (box n x p j l) *
        flow (generator n) t (block n y (p+j) l)) +
      ∑ i ∈ range m, block n x (p+i) l *
        step (generator n) t (box n y (p+(i+1)) (m-(i+1)) l) := by
  simp only [tail, step_sum, step_mul, sum_add_distrib]
  congr 1
  simp only [box, sum_mul]
  rw [swap_triangle]
  apply sum_congr rfl
  intro i _
  rw [sum_Ico_eq_sum_range, step_sum, mul_sum]
  simp only [Nat.add_assoc]

/-- A common bound for spin fluctuations on the short ramps. -/
def Quiet (n p m l r : ℕ) (b t w : ℝ) : Prop :=
  ∀ (c : Axis) (q k : ℕ), p ≤ q → q+k ≤ p+2*m → k ≤ m →
    size (step (generator n) t (box n c q k l)) ≤ gain r * b^4 * w

private lemma tail_step {a : ℕ} (ha : a < m) (h : p+2*m+l < n) (hr : 100 ≤ r) (he : b = 2^r)
    (hm : (m:ℝ) = b^12) (hl : (l:ℝ) = b^8) (hw : 1 ≤ w)
    (hq : Quiet n p m l r b t w) :
    size (step (generator n) t (tail n (p+a) m l)) ≤ 2*m*(b^9*w) := by
  rw [expand_step]
  refine (size_add _ _).trans ?_
  rw [mul_assoc, two_mul]
  apply add_le_add
  · refine (size_sum_le _ _ (c := b^9*w) ?_).trans_eq (by rw [card_range])
    intro j hj
    replace hj := mem_range.mp hj
    exact step_product x y hr he ((Nat.cast_le.mpr hj.le).trans_eq hm) hl (by omega)
      hw t (hq x _ _ (by omega) (by omega) hj.le)
  · refine (size_sum_le _ _ (c := b^9*w) ?_).trans_eq (by rw [card_range])
    intro i hi
    replace hi := mem_range.mp hi
    exact product_step y x hr he ((Nat.cast_le.mpr (Nat.sub_le m (i+1))).trans_eq hm)
      hl (by omega) hw (hq y _ _ (by omega) (by omega) (by omega))

theorem test_step (h : p+2*m+l < n) (h₁ : 0 < m) (h₂ : 0 < l) (hr : 100 ≤ r) (he : b = 2^r)
    (hm : (m:ℝ) = b^12) (hl : (l:ℝ) = b^8) (ht : 0 < t) (hw : 1 ≤ w)
    (hq : Quiet n p m l r b t w) :
    size (step (generator n) t (test n p m l)) ≤ 6*b^16*t + 2*b^21*w := by
  rw [test, step_sub, step_smul, smoothed, step_smul, step_sum]
  refine (size_sub _ _).trans (add_le_add ?_ ?_)
  · rw [size_smul, abs_of_nonneg (sq_nonneg _), hl]
    refine mul_le_mul_of_nonneg_left
      ((step_bound (generator_adj n) ht _).trans
      (mul_le_mul_of_nonneg_left (charge_rate h₁ (by omega)) ht.le)) (sq_nonneg _) |>.trans_eq ?_
    ring
  · exact (size_avg h₁ _ (fun a ha => tail_step ha h hr he hm hl hw hq)).trans_eq
      (by rw [hm]; ring)

end TruthMines.Results.SpinTransport

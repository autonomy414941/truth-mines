module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two vertical insertions on a paired plane

We work with the scalar multipliers of the unmarked Haar expansion.
The step has a plus and a minus family of marks, one for each vertical
orientation. Removing one third of the squared difference lowers the
diagonal contribution, with a nonnegative coefficient at every distinct
pair of marks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

/-- When both edge spins are positive the second moment multipliers
are bounded by the respective squared first moment multipliers. -/
theorem both_positive {p q h k m b : ℝ}
    (hp : p ≤ h^2) (hq : q ≤ k^2) (hn : 0 ≤ q) (hb : m^4 ≤ b^2) :
    p*q - b^2 - 2*m^2*(h*k-m^2) ≤ (h*k-m^2)^2 := by
  have hu : p*q ≤ h^2*k^2 :=
    (mul_le_mul_of_nonneg_right hp hn).trans (mul_le_mul_of_nonneg_left hq (sq_nonneg h))
  linarith only [hu, hb]

theorem single_positive {p b m d L H : ℝ}
    (hb : 0 ≤ b) (hp : p-b ≤ H) (hl : 0 ≤ L) (hd : L ≤ d) :
    p*b - b^2 - 2*m^2*d ≤ d^2 + max 0 (b*H - L^2 - 2*m^2*L) := by
  have hv := mul_le_mul_of_nonneg_left hp hb
  have hw := pow_le_pow_left₀ hl hd 2
  have hz := mul_le_mul_of_nonneg_left hd (sq_nonneg m)
  linarith only [hv, hw, hz, le_max_right (0:ℝ) (b*H-L^2-2*m^2*L)]

/-- A quarter-degree constraint converts the scalar product of the
two spin labellings into an ordinary product of total degrees. -/
theorem first_marks {I : Type*} [Fintype I] (j k x y : I → ℝ) (m c : ℝ)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hmc : m*c ≤ 1)
    (hj : ∀ i, 0 ≤ j i) (hk : ∀ i, 0 ≤ k i)
    (hg : ∀ i, 4*k i ≤ ∑ s, k s)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ c*j i)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ c*k i) :
    (∑ i, ((m+x i)*(m+y i)-m^2)) ≤
      (∑ i, j i) + (∑ i, k i) + c^2/4*(∑ i, j i)*(∑ i, k i) := by
  calc
    _ ≤ ∑ i, (j i + k i + c^2/4 * j i * (∑ s, k s)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h₁ := (mul_le_mul_of_nonneg_left (hx i).2 hm).trans
        (by rw [← mul_assoc]; exact mul_le_of_le_one_left (hj i) hmc : m*(c*j i) ≤ j i)
      have h₂ := (mul_le_mul_of_nonneg_left (hy i).2 hm).trans
        (by rw [← mul_assoc]; exact mul_le_of_le_one_left (hk i) hmc : m*(c*k i) ≤ k i)
      have h₃ := mul_le_mul (hx i).2 (hy i).2 (hy i).1 (mul_nonneg hc (hj i))
      have h₄ := mul_le_mul_of_nonneg_left (hg i) (mul_nonneg (sq_nonneg c) (hj i))
      linarith only [h₁, h₂, h₃, h₄]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]

theorem quarter_square {I : Type*} [Fintype I] (j : I → ℝ)
    (hn : ∀ i, 0 ≤ j i) (hg : ∀ i, 4*j i ≤ ∑ s, j s) :
    4 * (∑ i, (j i)^2) ≤ (∑ i, j i)^2 := by
  rw [sq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [mul_le_mul_of_nonneg_right (hg i) (hn i)]

/-- a,b are the sums of single marks, s the sum of their squares, e
the sum of repeated-mark remainders and v the sum of reference variances. -/
def corrected (a b s e v : ℝ) : ℝ :=
  ((a+b)^2 - s + e + v) - ((a-b)^2 - s + e + v)/3

theorem corrected_bound {a b s e v D E m : ℝ}
    (ht : 0 ≤ a+b) (hd : a+b ≤ D) (hg : D = 0 ∨ 4 ≤ D)
    (hm : m^2 ≤ 1) (hE : 0 ≤ E)
    (hs : s ≤ a^2+b^2)
    (hl : -2*m^2*(a+b) ≤ e) (hu : e ≤ s+E) (hab : 0 ≤ a*b) :
    |corrected a b s e v - 2/3*v| ≤ D^2 + 2/3*E := by
  have hL := mul_le_mul_of_nonneg_right hm ht
  have hG : 2*D ≤ D^2 := by
    rcases hg with h|h
    · rw [h]; norm_num
    · linarith only [h, mul_le_mul_of_nonneg_right h
        (show 0 ≤ D by linarith only [h])]
  unfold corrected
  rw [abs_le]
  constructor
  · linarith only [hs, hl, hab, hL, hE, hd, hG, sq_nonneg D]
  · linarith only [hu, pow_le_pow_left₀ ht hd 2, sq_nonneg (a-b)]

end TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

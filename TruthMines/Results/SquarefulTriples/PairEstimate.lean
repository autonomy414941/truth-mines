module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.PairRegion

/-!
# The secondary term for triangular convolution

The quadratic-by-cubic and cubic-by-quadratic terms both contribute.
The cubic-by-cubic term is absorbed in the error.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {P Q : ℕ → Prop} {a b c d L R t : ℝ}

def primary (a c : ℝ) := c*a*kernel 2 (1/2)

lemma scale_error {x y r : ℝ} (ht : 1 ≤ t) (hL : 0 < L) (hR : L ≤ R) (hr : r ≤ 7/10)
    (hy : |y| ≤ L) (hx : |x| ≤ R*t^r) :
    |y*x| ≤ L*R*t^((7:ℝ)/10) := by
  rw [abs_mul,mul_assoc]
  exact mul_le_mul hy (hx.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht hr)
    (hL.le.trans hR))) (abs_nonneg _) hL.le

lemma pair_estimate (h : Expansion P a b L R) (k : Expansion Q c d L R) (ht : 1 ≤ t) :
    |(#(pairs P Q t):ℝ) - primary a c * t - secondary a b c d * t^((5:ℝ)/6)| ≤
      4*L*R*t^((7:ℝ)/10) := by
  have ht' := zero_lt_one.trans_le ht
  have h₁ := pair_moments h k ht'
  have h₂ := scale_error ht h.pos h.cap (by norm_num) k.first
    (h.moment_bound (p:=2) (by decide) ht')
  have h₃ := scale_error ht h.pos h.cap (by norm_num) k.next
    (h.moment_bound (p:=3) (by decide) ht')
  have hx : |b*kernel 3 (1/3)*t^((2:ℝ)/3)| ≤ R*t^((2:ℝ)/3) := by
    rw [abs_mul,abs_mul,abs_of_pos (kernel_pos (by decide) (by norm_num)),
      abs_of_pos (rpow_pos_of_pos ht' _)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
      (kernel_le _ (by norm_num))).trans (h.next.trans h.cap)) (by positivity)
  have h₄ := scale_error ht h.pos h.cap (by norm_num) k.next hx
  push_cast at h₂ h₃
  rw [show (2:ℝ)⁻¹ + 1/2 = 1 by norm_num,rpow_one,
    show (2:ℝ)⁻¹ + 1/3 = 5/6 by norm_num] at h₂
  rw [show (3:ℝ)⁻¹ + 1/2 = 5/6 by norm_num,show (3:ℝ)⁻¹ + 1/3 = 2/3 by norm_num] at h₃
  unfold primary secondary
  rw [abs_le] at *
  constructor <;> linarith

end SquarefulTriples.Hyperbola

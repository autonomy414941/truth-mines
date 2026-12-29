module

public import TruthMines.Results.PolynomialPegs.Tolerance
public import TruthMines.Results.PolynomialPegs.Selection

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Set Finset
namespace Weights
variable (B : Weights ι) {δ T k μ : ℝ} {f : ℝ → ℝ} (τ : B.Tolerance δ)
  (P : Pattern f B.p B.q τ.ρ T k μ)

def offset (i : ι) := B.pick (-P.a) P.b 0 i

def InBands (t : ℝ) (y : ι → ℝ) : Prop :=
  ∀ i, μ*f (t + B.offset τ P i + k) ≤ y i ∧ y i ≤ f (t + B.offset τ P i - k)

theorem at_start (y : ι → ℝ) (hy : B.InBands τ P P.x y) :
    0 < B.value y := by
  let z := B.pick (μ*f (P.x-P.a+k)) (μ*f (P.x+P.b+k)) (f (P.x-k))
  have hz : 0 < B.value z := by
    unfold z
    rw [pick_value]
    exact mul_pos B.mass_pos (sub_pos.mpr (by linarith only [P.first]))
  apply hz.trans_le
  refine sum_le_sum fun i _ => ?_
  have hi := hy i
  unfold z
  unfold offset pick at *
  rcases (B.full i).lt_or_gt with he|he
  · simp [he.not_gt] at hi ⊢
    exact mul_le_mul_of_nonpos_left hi.2 he.le
  · apply mul_le_mul_of_nonneg_left _ he.le
    by_cases h : i = B.a <;> simpa [he,h,B.first,sub_eq_add_neg] using hi.1

theorem at_end (y : ι → ℝ) (hy : B.InBands τ P P.y y) :
    B.value y < 0 := by
  let z := B.pick (f (P.y-P.a-k)) (f (P.y+P.b-k)) (μ*f (P.y+k))
  have hz : B.value z < 0 := by
    unfold z
    rw [pick_value]
    exact mul_neg_of_pos_of_neg B.mass_pos (sub_neg.mpr P.last)
  apply lt_of_le_of_lt _ hz
  refine sum_le_sum fun i _ => ?_
  have hi := hy i
  unfold z
  unfold offset pick at *
  rcases (B.full i).lt_or_gt with he|he
  · simp [he.not_gt] at hi ⊢
    exact mul_le_mul_of_nonpos_left hi.1 he.le
  · apply mul_le_mul_of_nonneg_left _ he.le
    by_cases h : i = B.a <;> simpa [he,h,B.first,sub_eq_add_neg] using hi.2

theorem offset_bounds (hk : 0 < k) (i : ι) :
    -P.a ≤ B.offset τ P i ∧ B.offset τ P i ≤ P.b := by
  unfold offset pick
  split_ifs <;> constructor <;> linarith [P.outer,P.inner]

theorem spread (hk : 0 < k) {i j : ι} (h : B.offset τ P i ≠ B.offset τ P j) :
    2*k < |B.offset τ P i - B.offset τ P j| := by
  unfold offset pick at *
  rw [lt_abs]
  split_ifs at * <;> first | contradiction | left; linarith [P.outer,P.inner] | right; linarith [P.outer,P.inner]

end Weights

end TruthMines.PolynomialPegs

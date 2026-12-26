module

public import TruthMines.Results.Quantization.Prekopa
public import TruthMines.Results.Quantization.Scores

/-!
# Squared Hilbert cost of moving two score labels

The quadratic remainder in the shared-label placement, in the spirit of
Euclidean Tensor Geometry (OpenAI, Family 379, §4), pays for a correction
to the log density. Equality requires the displacement to be parallel to
the difference of the two codewords.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def score (a : ℝ) (c : ι → E) (x : E) (i : ι) := ⟪c i,x⟫ - a * ‖c i‖^2 / 2

omit [Fintype ι] [DecidableEq ι] in
@[fun_prop] theorem continuous_score (a : ℝ) (c : ι → E) : Continuous (score a c) := by
  apply continuous_pi
  intro i
  unfold score
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem score_sub (a : ℝ) (c : ι → E) (x y : E) (i : ι) :
    score a c x i - score a c y i = ⟪c i,x-y⟫ := by
  rw [inner_sub_right, score, score]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem score_mix {a b : ℝ} (hab : a+b=1) (r : ℝ) (c : ι → E) (x y : E) (i : ι) :
    score r c (a • x + b • y) i = a * score r c x i + b * score r c y i := by
  simp only [score, inner_add_right, real_inner_smul_right]
  linear_combination r * ‖c i‖^2/2 * hab

def width (c : ι → E) (i j : ι) := 2 + ‖c i-c j‖^2

omit [Fintype ι] [DecidableEq ι] [InnerProductSpace ℝ E] in
theorem width_pos (c : ι → E) (i j : ι) : 0 < width c i j := by unfold width; positivity

omit [Fintype ι] [DecidableEq ι] [InnerProductSpace ℝ E] in
theorem width_symm (c : ι → E) (i j : ι) : width c i j = width c j i := by
  unfold width
  rw [norm_sub_rev]

def Skew (c : ι → E) (i j : ι) : Prop :=
  ∃ k ∈ rest i j, 2 * ⟪c i-c k,c i-c j⟫ ≠ ‖c i-c j‖^2

theorem skew_symm {c : ι → E} {i j : ι} (h : Skew c i j) : Skew c j i := by
  obtain ⟨k, hk, h⟩ := h
  refine ⟨k, rest_comm i j ▸ hk, ?_⟩
  rw [norm_sub_rev, ← neg_sub (c i) (c j),
    show c j - c k = (c i - c k) - (c i - c j) by abel,
    inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
  exact fun he => h (by linarith)

private theorem square_identity (r d : E) {s t u v : ℝ}
    (hv : v = u + ⟪d,r⟫ - s - t) (w : ℝ) (hw : w = (s+t)/(2+‖d‖^2)) :
    ‖r‖^2 + u^2 + v^2 - 4*s*t/(2+‖d‖^2) =
      ‖r - w • d‖^2 + (u-w)^2 + (v+w)^2 + (s-t)^2/(2+‖d‖^2) := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm d r, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hw, hv]
  have h : 0 < 2+‖d‖^2 := by positivity
  field_simp
  ring

theorem wire_bound (r d : E) {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hv : v = u + ⟪d,r⟫ - s - t) :
    4*s*t/(2+‖d‖^2) ≤ ‖r‖^2 + u^2 + v^2 ∧
    (4*s*t/(2+‖d‖^2) = ‖r‖^2 + u^2 + v^2 →
      ∀ e : E, u + ⟪e,r⟫ - t = 0 → 2 * ⟪e,d⟫ = ‖d‖^2) := by
  let w := (s+t)/(2+‖d‖^2)
  have he := square_identity r d hv w rfl
  have hw : 0 < w := by unfold w; positivity
  have hp : 0 < 2+‖d‖^2 := by positivity
  have ht' : 0 ≤ (s-t)^2/(2+‖d‖^2) := by positivity
  constructor
  · rw [← sub_nonneg, he]
    positivity
  intro h e he'
  have hr : r = w • d := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (u-w), sq_nonneg (v+w), sq_nonneg ‖r-w • d‖])))
  have hu : u = w := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg ‖r-w • d‖, sq_nonneg (v+w), sq_nonneg (u-w)]))
  have hst : s = t := by
    have hz : (s-t)^2/(2+‖d‖^2) = 0 := by
      linarith [sq_nonneg ‖r-w • d‖, sq_nonneg (u-w), sq_nonneg (v+w)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hz).resolve_right hp.ne'))
  rw [hr, hu, real_inner_smul_right] at he'
  have hwu : w * (2+‖d‖^2) = s+t := div_mul_cancel₀ _ hp.ne'
  apply mul_left_cancel₀ hw.ne'
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem log_wall_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (S : Finset ι) (x y z : ι → ℝ) (r s t : ℝ)
    (hz : ∀ i, t-z i = a*(r-x i) + b*(s-y i)) :
    Bound (∃ i ∈ S, r-x i ≠ s-y i)
      (a * log (wall S x r) + b * log (wall S y s)) (log (wall S z t)) := by
  unfold wall
  rw [log_prod (fun _ _ => (Phi_pos _).ne'), log_prod (fun _ _ => (Phi_pos _).ne'),
    log_prod (fun _ _ => (Phi_pos _).ne'), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have H (i : ι) (_ : i ∈ S) :
      a * log (Phi (r-x i)) + b * log (Phi (s-y i)) ≤ log (Phi (t-z i)) := by
    rw [hz i]
    exact Phi_strict.concaveOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  refine ⟨Finset.sum_le_sum H, fun h => Finset.sum_lt_sum H ?_⟩
  obtain ⟨i, hi, hne⟩ := h
  refine ⟨i, hi, ?_⟩
  rw [hz i]
  exact Phi_strict.2 (mem_univ _) (mem_univ _) hne ha hb hab

end TruthMines.Results.Quantization

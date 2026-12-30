module
public import TruthMines.Results.DistributedReadoutBarrier.LayerControl
public import TruthMines.Results.DistributedReadoutBarrier.LayerScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a quadratic boundary estimate for the contraction to the sum of the two energies. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open NormedSpace Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : ι → κ → E →L[ℂ] E} {x : ι → E} {y : κ → E} {m : ℝ}
  {A : ι → E →L[ℂ] E} {B : κ → E →L[ℂ] E}

variable {d : ι → κ → ℝ}

private theorem on_axis (h : Transition T x y m)
    (hA : ∀ i v, (⟪v, A i v⟫_ℂ).im = 0) (hB : ∀ j v, (⟪v, B j v⟫_ℂ).im = 0)
    (hc : ∀ i j, Commute (T i j) (B j)) (hd : ∀ i j, ‖A i * B j - B j * A i‖ ≤ d i j)
    (s : ℝ) : ‖curve T x y A B (s * Complex.I)‖ ≤ m + s^2/2 * weight T x y d := by
  let z : ℂ := s * Complex.I
  let U := fun i => exp (z • (-A i))
  let V := fun j => exp (z • (-B j))
  let F := ∑ i, ∑ j, ⟪x i, (U i * V j) (T i j (y j))⟫_ℂ
  have hf : ‖F‖ ≤ m := by
    refine separated h (A := U) (B := V) (fun i => ?_) (fun j => ?_) (fun i j => ?_)
    · simpa only [one_smul] using oscillation (hA i) s 1
    · simpa only [one_smul] using oscillation (hB j) s 1
    · exact ((hc i j).neg_right.smul_right z).exp_right
  let W := fun i j => exp (z • (-(A i + B j))) - U i * V j
  have hw (i : ι) (j : κ) : ‖W i j‖ ≤ s^2/2 * d i j := by
    refine (split (hA i) (hB j) s).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hd i j) (by positivity)
  have he : ‖curve T x y A B z - F‖ ≤ s^2/2 * weight T x y d := by
    have hb := block_norm (T := T) (x := x) (y := y) hw
    simp only [curve, F, ← sum_sub_distrib, ← inner_sub_right]
    refine hb.trans ?_
    simp only [weight, mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hf he)

public theorem nonnegative (h : Transition T x y m)
    (hA : ∀ i v, (⟪v, A i v⟫_ℂ).im = 0) (hB : ∀ j v, (⟪v, B j v⟫_ℂ).im = 0)
    (hc : ∀ i j, Commute (T i j) (B j))
    (hp : ∀ i j v, 0 ≤ (⟪v, (A i + B j) v⟫_ℂ).re)
    (hd : ∀ i j, ‖A i * B j - B j * A i‖ ≤ d i j)
    {a : ℝ} (ha : 0 ≤ a) (hw : weight T x y d ≤ 2*a^2*m) :
    -(2*a*m) ≤ total A x + total B y := by
  have hb (z : ℂ) (hz : 0 ≤ z.re) : ‖curve T x y A B z‖ ≤ weight T x y (fun _ _ => 1) := by
    refine block_norm (W := fun i j => exp (z • (-(A i + B j)))) fun i j =>
      damped (fun v => ?_) (hp i j) hz
    simp [inner_add_right, hA, hB]
  have hi (s : ℝ) : ‖curve T x y A B (s * Complex.I)‖ ≤ m * (1 + a^2 * s^2) := by
    refine (on_axis h hA hB hc hd s).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg s)]
  obtain ⟨w, hdw, he⟩ := tangent (A := A) h hc
  have hle := half_plane_slope ha regular (initial h) hdw hb hi
  linarith only [hle, he]

end
end TruthMines.Results.DistributedReadoutBarrier.Layer

module

public import TruthMines.SphericalSlicing.Hemisphere

/-!
# Inversion against a bounded multiplier

The dual norm of the smoothed test is paid only once at each shifted
scale. The constants depend on the dimension and on no feature of the
source measures.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def expense : ℕ → ℕ → ℝ
  | 0, j => 5 * ((j:ℝ) + 2)
  | k+1, j => expense k j + expense k (j+1)

lemma expense_pos (k j : ℕ) : 0 < expense k j := by
  induction k generalizing j with
  | zero => rw [expense]; positivity
  | succ k ih => rw [expense]; exact add_pos (ih _) (ih _)

lemma width_bound (j : ℕ) {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    5 * (1 + width j ε ^ 2) ≤ expense 0 j := by
  rw [width, mul_pow, sq_sqrt (by positivity), expense]
  nlinarith [mul_le_of_le_one_left (show 0 ≤ (j:ℝ)+1 by positivity)
    (pow_le_one₀ he.le hε (n := 2))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {b : (sphere (0 : E) 1) → ℝ} {f : E → ℝ}

def pair (μ ν : Measure (S)) (b : S → ℝ) (f : E → ℝ) :=
  gap μ ν (fun x => b x * f x)

namespace Multiplier

variable (hb : Multiplier b) (hf : OddTest f) {ε : ℝ}

include hb hf

lemma smooth_integrable (ε : ℝ) (k j : ℕ) :
    Integrable (fun x : S => b x * smooth f ε k j x) μ := by
  refine int_bounded (hb.meas.mul ((hf.measurable_smooth ..).comp measurable_subtype_coe))
    (K := moment) fun x => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb.bound x)).trans
    (hf.smooth_bound ε k j (by simp))

lemma inversion_base (hd : 3 ≤ Module.finrank ℝ E) (he : 0 < ε) (hε : ε ≤ 1) (j : ℕ) :
    moment * |pair μ ν b (smooth f ε 0 j)| ≤ ε * expense 0 j * hemispheres μ ν b := by
  have hw := width_pos j he
  have H := hb.dual_bound μ ν hd (hf.coefficient_integrable hw) (hf.measurable_coefficient _)
    (K := expense 0 j) (fun h hh => (hf.coefficient_bound hh hw).trans
      (mul_le_mul_of_nonneg_right (width_bound j he hε) (radial_nonneg _)))
  have heq : moment * pair μ ν b (smooth f ε 0 j) =
      ε * gap μ ν (fun x => b x * ∫ h, coefficient f (width j ε) h * hemi h x ∂γ) := by
    rw [pair, ← gap_smul, ← gap_smul]
    refine gap_congr μ ν fun x => ?_
    rw [mul_left_comm moment, hf.smooth_zero he j (by simp), mul_left_comm ε]
    rfl
  rw [← abs_of_pos moment_pos, ← abs_mul, heq, abs_mul, abs_of_pos he, mul_assoc]
  exact mul_le_mul_of_nonneg_left H he.le

lemma inversion (hd : 3 ≤ Module.finrank ℝ E) (he : 0 < ε) (hε : ε ≤ 1) (k j : ℕ) :
    moment * |pair μ ν b (smooth f ε k j)| ≤ ε * expense k j * hemispheres μ ν b := by
  induction k generalizing j with
  | zero => exact hb.inversion_base μ ν hf hd he hε j
  | succ k ih =>
    have H : pair μ ν b (smooth f ε (k+1) j) =
        pair μ ν b (smooth f ε k j) - pair μ ν b (smooth f ε k (j+1)) := by
      unfold pair
      rw [← gap_sub (hb.smooth_integrable μ hf ε k j) (hb.smooth_integrable ν hf ε k j)
        (hb.smooth_integrable μ hf ε k (j+1)) (hb.smooth_integrable ν hf ε k (j+1))]
      exact gap_congr _ _ fun x => by rw [hf.smooth_succ, mul_sub]
    rw [H, expense, mul_add, add_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sub ..) moment_pos.le).trans ?_
    rw [mul_add]
    exact add_le_add (ih j) (ih (j+1))

end Multiplier

end TruthMines.SphericalSlicing

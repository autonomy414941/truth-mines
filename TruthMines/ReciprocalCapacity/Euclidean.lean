module

public import TruthMines.ReciprocalCapacity.Covers
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Critical volume estimates for a Euclidean space
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "d" => Module.finrank ℝ E

lemma scaled_ball (n : ℕ) {b : ℝ} (hb : 0 < b) :
    factor d n * (volume : Measure E) (ball 0 (b * radius n)) =
      (volume : Measure E) (ball 0 b) := by
  rw [Measure.addHaar_ball_of_pos _ _ (mul_pos hb (radius_pos n)), mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hb.le _), ENNReal.ofReal_pow (radius_pos n).le,
    Measure.addHaar_ball_of_pos _ _ hb]
  rw [mul_comm (ENNReal.ofReal (b ^ d)), ← mul_assoc (factor d n),
    ← mul_assoc (factor d n), factor_radius, one_mul]

theorem euclidean_regular :
    Regular d (volume : Measure E) (volume (ball (0 : E) 1) / 2)
      (volume (ball (0 : E) 4)) := by
  refine ⟨ENNReal.div_pos (measure_ball_pos _ _ one_pos).ne' (by norm_num),
    measure_ball_lt_top, ?_, ?_⟩
  · intro x n
    rw [ENNReal.add_halves, Measure.addHaar_ball_center volume x]
    exact (by simpa using (scaled_ball (E := E) n one_pos).symm.le)
  · intro x n
    rw [Measure.addHaar_ball_center volume x]
    exact (scaled_ball n (by norm_num : (0 : ℝ) < 4)).le

/-- Orthogonal projection onto the hyperplane with unit normal a. -/
def project (a z : E) := z - ⟪a,z⟫ • a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma project_orthogonal {a : E} (ha : ‖a‖ = 1) (z : E) :
    ⟪a,project a z⟫ = 0 := by
  simp [project,inner_sub_right,real_inner_smul_right,ha]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma unit_inner {a : E} (ha : ‖a‖ = 1) (z : E) : |⟪a,z⟫| ≤ ‖z‖ := by
  simpa [ha] using abs_real_inner_le_norm a z

/-- The portion of the radius-three ball whose projection lies in B(x,r). -/
def tube (a x : E) (r : ℝ) : Set E := (project a ⁻¹' ball x r) ∩ ball 0 3

omit [FiniteDimensional ℝ E] in
lemma measurable_tube (a x : E) (r : ℝ) : MeasurableSet (tube a x r) :=
  (measurableSet_ball.preimage (show Continuous (project a) by unfold project; fun_prop).measurable).inter
    measurableSet_ball

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tube_empty {a x : E} (ha : ‖a‖ = 1) {r : ℝ} (h : r ≤ |⟪a,x⟫|) :
    tube a x r = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have hi := unit_inner ha (x - project a z)
  rw [inner_sub_right, project_orthogonal ha, sub_zero, ← dist_eq_norm, dist_comm] at hi
  exact (h.trans hi).not_gt hz.1

end TruthMines.ReciprocalCapacity

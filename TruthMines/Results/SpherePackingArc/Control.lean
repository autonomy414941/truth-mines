module

public import TruthMines.Results.SpherePackingArc.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real Gaussian control

The supremum is finite even for a family with repetitions. All subsequent
operator estimates refer to this intrinsic quantity.
-/

public section
noncomputable section

namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

lemma gauss_pos (t : ℝ) (x : E) : 0 < gauss t x := Real.exp_pos _

lemma gauss_le_one {t : ℝ} (ht : 0 ≤ t) (x : E) : gauss t x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ht) (sq_nonneg _)

lemma gauss_neg (t : ℝ) (x : E) : gauss t (-x) = gauss t x := by simp [gauss]

lemma gauss_sq (t : ℝ) (x : E) : gauss t x ^ 2 = gauss (2*t) x := by
  unfold gauss
  rw [sq, ← Real.exp_add]
  congr 1
  ring

lemma sum_sq_le_card (u : ι → ℝ) :
    (∑ i, u i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, u i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) u

private lemma crude (X : ι → E) {t : ℝ} (ht : 0 < t) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    energy X t u ≤ (Fintype.card ι : ℝ) * ∑ i, u i ^ 2 := by
  refine le_trans ?_ (sum_sq_le_card u)
  unfold energy
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (mul_nonneg (hu i) (hu j)) (gauss_le_one ht.le _)

private lemma bound_mem (X : ι → E) (m : ℕ) :
    max 1 (Fintype.card ι : ℝ) ∈ upperBounds (insert 1 {r : ℝ | ∃ (t : ℝ) (u : ι → ℝ), 0 < t ∧ (∀ i, 0 ≤ u i) ∧
      r = energy X t u / ((1 + (t⁻¹) ^ m) * ∑ i, (u i) ^ 2)}) := by
  rintro _ (rfl | ⟨t, u, ht, hu, rfl⟩)
  · exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  have hs : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hs.eq_or_lt with h|h
  · rw [← h, mul_zero, div_zero]
    positivity
  apply (div_le_iff₀ (by positivity)).mpr
  exact (crude X ht hu).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hs (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg _))

/-- The intrinsic normalization lies in the stated finite range even
for a family with repetitions or an empty index type. -/
lemma control_mem (X : ι → E) (m : ℕ) :
    control X m ∈ Set.Icc 1 (max 1 (Fintype.card ι : ℝ)) :=
  ⟨le_csSup ⟨_, bound_mem X m⟩ (Set.mem_insert _ _),
    csSup_le ⟨1, Set.mem_insert _ _⟩ (bound_mem X m)⟩

lemma one_le_control (X : ι → E) (m : ℕ) : 1 ≤ control X m :=
  (control_mem X m).1

lemma control_pos (X : ι → E) (m : ℕ) : 0 < control X m :=
  zero_lt_one.trans_le (one_le_control X m)

lemma energy_le (X : ι → E) (m : ℕ) {t : ℝ} (ht : 0 < t) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    energy X t u ≤ control X m * (1 + (t⁻¹) ^ m) * ∑ i, u i ^ 2 := by
  have hs : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hs.eq_or_lt with h|h
  · refine (crude X ht hu).trans ?_
    rw [← h, mul_zero, mul_zero]
  rw [mul_assoc]
  exact (div_le_iff₀ (by positivity)).mp
    (le_csSup ⟨_, bound_mem X m⟩ (Set.mem_insert_of_mem _ ⟨t, u, ht, hu, rfl⟩))

lemma energy_one_le (X : ι → E) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ i, ∑ j, gauss t (X i - X j)) ≤ control X m * (1 + (t⁻¹) ^ m) * Fintype.card ι := by
  simpa [energy] using energy_le X m ht (u := fun _ => 1) (fun _ => zero_le_one)

end SpherePackingArc

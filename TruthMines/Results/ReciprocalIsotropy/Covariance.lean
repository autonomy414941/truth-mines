module

public import TruthMines.Results.ReciprocalIsotropy.Forces
public import TruthMines.Results.ReciprocalIsotropy.Pairing

/-!
# From pair moments to the sum of force squares

First contract the fourth moment matrix with an arbitrary symmetric
array with zero diagonal. At a given pair only the two forces in its
flat remain. The second contraction then gives the energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable (A : Arrangement ι E) (n : ℕ) {Q : ι → ι → ℝ} {B : Finset ι} {i j : ι}
    [Nonempty ι]

private lemma contraction_sum (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0)
    (hi : i ∈ B) (u : E) :
    (∑ k ∈ B, ∑ l ∈ B, A.edge Q k l * ⟪A.contraction n k l i, u⟫) =
      2 * A.alpha n * ⟪A.force Q B i, u⟫ := by
  classical
  let g k l := if k = i then A.alpha n / A.w k * ⟪A.dual k l,u⟫ else 0
  calc
    _ = ∑ k ∈ B, ∑ l ∈ B, A.edge Q k l * (g k l + g l k) := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      by_cases h : k = l
      · subst l
        simp [A.edge_zero hd]
      rw [A.contraction_pair n h i, inner_add_left]
      simp only [g, apply_ite (fun x => ⟪x,u⟫), inner_zero_left, real_inner_smul_left]
    _ = _ := by
      rw [A.edge_sum hs, sum_eq_single_of_mem i hi]
      · simp only [g, ↓reduceIte, force, sum_inner, real_inner_smul_left, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        unfold edge
        field_simp [(A.pos i).ne']
      · intro k _ hki
        simp [g, hki]

/-- Covariance against one off-diagonal monomial, times the flat mass. -/
theorem covariance_pair (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0)
    (hB : B ∈ A.flats) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j) :
    A.weight B * (∑ k, ∑ l, A.edge Q k l * A.fourth n k l i j) =
      2 * A.alpha n * (⟪A.force Q B i, A.dual i j⟫ + ⟪A.force Q B j, A.dual j i⟫) := by
  have he : (∑ k, ∑ l, A.edge Q k l * A.fourth n k l i j) =
      ∑ k ∈ B, ∑ l ∈ B, A.edge Q k l * A.fourth n k l i j := by
    symm
    calc
      _ = ∑ k ∈ B, ∑ l, A.edge Q k l * A.fourth n k l i j := by
        refine sum_congr rfl fun k _ => sum_subset (subset_univ B) fun l _ hl => ?_
        rw [A.fourth_outside n hB hi hj hij (.inr hl), mul_zero]
      _ = _ := by
        refine sum_subset (subset_univ B) fun k _ hk => sum_eq_zero fun l _ => ?_
        rw [A.fourth_outside n hB hi hj hij (.inl hk), mul_zero]
  rw [he, mul_add, ← A.contraction_sum n hs hd hi, ← A.contraction_sum n hs hd hj]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  by_cases h : k = l
  · subst l
    simp [A.edge_zero hd]
  rw [mul_left_comm, A.fourth_flat n hB hi hj hij hk hl h, mul_add]

private lemma covariance_flat (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0)
    (hB : B ∈ A.flats) :
    (∑ i ∈ B, ∑ j ∈ B, A.edge Q i j *
      (∑ k, ∑ l, A.edge Q k l * A.fourth n k l i j)) =
      4 * A.alpha n * (A.energy Q B / A.weight B) := by
  rw [← mul_div_assoc, eq_div_iff (A.weight_pos hB).ne']
  have he := A.force_sum hs B (A.force Q B)
  simp_rw [real_inner_self_eq_norm_sq] at he
  calc
    _ = (2 * A.alpha n) * (∑ i ∈ B, ∑ j ∈ B, A.edge Q i j *
        (⟪A.force Q B i,A.dual i j⟫ + ⟪A.force Q B j,A.dual j i⟫)) := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      by_cases h : i = j
      · subst j
        simp [A.edge_zero hd]
      have ht := A.covariance_pair n hs hd hB hi hj h
      rw [mul_assoc, mul_comm _ (A.weight B), ht, mul_left_comm]
    _ = _ := by rw [he, energy]; ring

theorem covariance_sum (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0) :
    (∑ i, ∑ j, A.edge Q i j * (∑ k, ∑ l, A.edge Q k l * A.fourth n k l i j)) =
      4 * A.alpha n * A.defect Q := by
  rw [← A.sum_flats _ (fun i => by rw [A.edge_zero hd, zero_mul]), defect, mul_sum]
  exact sum_congr rfl fun _ hB => A.covariance_flat n hs hd hB

end TruthMines.ReciprocalIsotropy.Arrangement

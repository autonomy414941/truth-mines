module

public import TruthMines.Results.OptimalMatrixOrbitDimension.CenterCancellation

/-! # Quantitative variance of an almost-equilateral image of any row basis -/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem sum_sq_from_center (y : ι → H) (p : H) :
    ∑ j, ‖p-y j‖^2 =
      (Fintype.card ι:ℝ)*‖p-meanPoint y‖^2 + ∑ j, ‖y j-meanPoint y‖^2 := by
  have h (j : ι) : ‖p-y j‖^2 = ‖p-meanPoint y‖^2 -
      2*⟪p-meanPoint y,y j-meanPoint y⟫_ℝ + ‖y j-meanPoint y‖^2 := by
    rw [← norm_sub_sq_real]; congr 1; abel
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← inner_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  have hz := sum_centered y
  rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ] at hz
  simp [hz]

omit [Nonempty ι] [InnerProductSpace ℝ H] in
/-- The row sums of a nearly equilateral squared-distance matrix and the
resulting centered-length differences, with no dependence on the basis. -/
theorem simplex_row_error [DecidableEq ι] (y : ι → H) {S E : ℝ}
    (he : ∀ i j, |‖y i-y j‖^2 - (if i=j then 0 else S)| ≤ E) (i : ι) :
    |(∑ j, ‖y i-y j‖^2) - ((Fintype.card ι:ℝ)-1)*S| ≤ (Fintype.card ι:ℝ)*E := by
  classical
  have hr (j : ι) : (if i=j then 0 else S) = S-(if j=i then S else 0) := by
    by_cases h : j=i <;> simp [h,Ne.symm]
  have hs : ∑ j : ι, (if i=j then 0 else S) = ((Fintype.card ι:ℝ)-1)*S := by
    simp_rw [hr,Finset.sum_sub_distrib]; simp; ring
  rw [← hs,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |‖y i-y j‖^2-(if i=j then 0 else S)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, E := Finset.sum_le_sum (fun j _ => he i j)
    _ = _ := by simp

theorem simplex_centered_differences [DecidableEq ι] (y : ι → H) {S E : ℝ}
    (he : ∀ i j, |‖y i-y j‖^2-(if i=j then 0 else S)| ≤ E) (i j : ι) :
    |‖y i-meanPoint y‖^2-‖y j-meanPoint y‖^2| ≤ 2*E := by
  have hi := simplex_row_error y he i
  have hj := simplex_row_error y he j
  rw [sum_sq_from_center] at hi hj
  have hN : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine abs_le.mpr ⟨?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hN).mp
    linarith [(abs_le.mp hi).1,(abs_le.mp hj).2]
  · apply (mul_le_mul_iff_right₀ hN).mp
    linarith [(abs_le.mp hi).2,(abs_le.mp hj).1]

theorem simplex_total_variance [DecidableEq ι] (y : ι → H) {S E : ℝ}
    (he : ∀ i j, |‖y i-y j‖^2-(if i=j then 0 else S)| ≤ E) :
    2*∑ j, ‖y j-meanPoint y‖^2 ≤ ((Fintype.card ι : ℝ)-1)*S+(Fintype.card ι:ℝ)*E := by
  classical
  let v := ∑ j, ‖y j-meanPoint y‖^2
  let N : ℝ := Fintype.card ι
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hi (i : ι) : N*‖y i-meanPoint y‖^2 + v ≤ (N-1)*S+N*E := by
    have h := (abs_le.mp (simplex_row_error y he i)).2
    rw [sum_sq_from_center] at h
    dsimp only [N,v]; linarith
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hh
  change N*v+N*v ≤ (N-1)*(N*S)+N*(N*E) at hh
  change 2*v ≤ (N-1)*S+N*E
  apply (mul_le_mul_iff_right₀ hN).mp
  nlinarith only [hh]

end TruthMines.Results.OptimalMatrixOrbitDimension

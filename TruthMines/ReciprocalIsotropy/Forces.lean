module

public import TruthMines.ReciprocalIsotropy.Dual

/-!
# Off-diagonal forms and planar forces

For a symmetric array with zero diagonal, attach a vector to each
incidence of a normal with a rank-two flat. The sum of their squared
norms with local weight ratios will be exactly half the variance.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E) (Q : ι → ι → ℝ)

def edge (i j : ι) := A.w i * A.w j * Q i j

def interaction (x : E) := ∑ i, ∑ j, A.edge Q i j * (A.eta i x * A.eta j x)

def force (B : Finset ι) (i : ι) := ∑ j ∈ B, (A.w j * Q i j) • A.dual i j

def energy (B : Finset ι) := ∑ i ∈ B, A.w i * ‖A.force Q B i‖ ^ 2

def defect := ∑ B ∈ A.flats, A.energy Q B / A.weight B

lemma energy_nonneg (B : Finset ι) : 0 ≤ A.energy Q B :=
  sum_nonneg fun i _ => mul_nonneg (A.pos i).le (sq_nonneg _)

lemma defect_nonneg : 0 ≤ A.defect Q :=
  sum_nonneg fun _ hB => div_nonneg (A.energy_nonneg Q _) (A.weight_pos hB).le

theorem defect_zero_iff :
    A.defect Q = 0 ↔ ∀ B ∈ A.flats, ∀ i ∈ B, A.force Q B i = 0 := by
  rw [defect, sum_eq_zero_iff_of_nonneg fun _ hB =>
    div_nonneg (A.energy_nonneg Q _) (A.weight_pos hB).le]
  refine forall_congr' fun B => forall_congr' fun hB => ?_
  rw [div_eq_zero_iff, or_iff_left (A.weight_pos hB).ne', energy,
    sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (A.pos i).le (sq_nonneg _)]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  simp [(A.pos i).ne']

variable {Q}

lemma edge_symm (hs : ∀ i j, Q i j = Q j i) (i j : ι) : A.edge Q i j = A.edge Q j i := by
  rw [edge, edge, hs i j, mul_comm (A.w i)]

lemma edge_zero (hd : ∀ i, Q i i = 0) (i : ι) : A.edge Q i i = 0 := by
  rw [edge, hd, mul_zero]

lemma edge_sum (hs : ∀ i j, Q i j = Q j i) (B : Finset ι) (g : ι → ι → ℝ) :
    (∑ i ∈ B, ∑ j ∈ B, A.edge Q i j * (g i j + g j i)) =
      2 * ∑ i ∈ B, ∑ j ∈ B, A.edge Q i j * g i j := by
  simp only [mul_add, sum_add_distrib, two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [A.edge_symm hs]

lemma force_sum (hs : ∀ i j, Q i j = Q j i) (B : Finset ι) (y : ι → E) :
    (∑ i ∈ B, ∑ j ∈ B, A.edge Q i j * (⟪y i,A.dual i j⟫ + ⟪y j,A.dual j i⟫)) =
      2 * ∑ i ∈ B, A.w i * ⟪y i,A.force Q B i⟫ := by
  rw [A.edge_sum hs B (fun i j => ⟪y i,A.dual i j⟫)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [force, inner_sum, real_inner_smul_right, mul_sum]
  exact sum_congr rfl fun j _ => by unfold edge; ring

variable [FiniteDimensional ℝ E]

/-- Express the off-diagonal form through its planar forces. -/
theorem interaction_eq (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0)
    {x : E} (hx : A.Regular x) :
    A.interaction Q x = ∑ B ∈ A.flats,
      (2 * ∑ i ∈ B, A.w i * (A.eta i x * ⟪A.part B x,A.force Q B i⟫)) / A.weight B := by
  unfold interaction
  rw [← A.sum_flats _ (fun i => by rw [A.edge_zero hd, zero_mul])]
  refine sum_congr rfl fun B hB => ?_
  rw [eq_div_iff (A.weight_pos hB).ne', sum_mul]
  simp_rw [sum_mul]
  have he := A.force_sum hs B (fun i => A.eta i x • A.part B x)
  simp only [real_inner_smul_left] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases h : i = j
  · subst j
    simp [A.edge_zero hd]
  rw [← A.partial_fraction hB hi hj h hx]
  ring

end TruthMines.ReciprocalIsotropy.Arrangement

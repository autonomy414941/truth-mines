module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Kernel

@[expose] public section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- Keep exactly those interaction terms contained in the specified region. -/
def restrictRegion (Φ : Interaction d a b) (S : Finset ι) : Interaction d a b where
  term Z r := if Z ⊆ S then Φ.term Z r else 0
  continuousOn_term := by
    intro Z
    by_cases h : Z ⊆ S
    · simpa only [ite_eq_left h] using Φ.continuousOn_term Z
    · simpa only [ite_eq_right h] using
        (continuousOn_const (c := (0 : SpinOp d)) (s := Icc a b))
  isHermitian_term := by
    intro Z r hr
    by_cases h : Z ⊆ S
    · simpa only [ite_eq_left h] using Φ.isHermitian_term Z r hr
    · simpa only [ite_eq_right h] using (Matrix.isHermitian_zero (n := SpinWord d) (α := ℂ))
  supported_term := by
    intro Z r hr
    by_cases h : Z ⊆ S
    · simpa only [ite_eq_left h] using Φ.supported_term Z r hr
    · simpa only [ite_eq_right h] using (supportedOn_zero (d := d) Z)

/-- The Hamiltonian of a restriction is the sum over the region's subsets. -/
theorem restrictRegion_hamiltonian (Φ : Interaction d a b) (S : Finset ι) (r : ℝ) :
    (restrictRegion Φ S).hamiltonian r = ∑ Z ∈ S.powerset, Φ.term Z r := by
  change (∑ Z ∈ (Finset.univ : Finset ι).powerset,
    if Z ⊆ S then Φ.term Z r else 0) = _
  rw [← Finset.sum_filter]
  congr 1
  ext Z
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

theorem restrictRegion_pairStrength_le (Φ : Interaction d a b) (S : Finset ι)
    (i j : ι) (r : ℝ) : (restrictRegion Φ S).pairStrength i j r ≤ Φ.pairStrength i j r := by
  unfold Interaction.pairStrength
  apply Finset.sum_le_sum
  intro Z _
  by_cases h : Z ⊆ S
  · simp only [restrictRegion, ite_eq_left h, le_refl]
  · by_cases h' : i ∈ Z ∧ j ∈ Z <;> simp [restrictRegion, h, h']

/-- Term supports that meet both sides of a cut and lie in their union. -/
def boundarySupports (S T : Finset ι) : Finset (Finset ι) :=
  (S ∪ T).powerset.filter fun Z => ¬Z ⊆ S ∧ ¬Z ⊆ T

omit [Fintype ι] in
theorem mem_boundarySupports {S T Z : Finset ι} :
    Z ∈ boundarySupports S T ↔ Z ⊆ S ∪ T ∧ ¬Z ⊆ S ∧ ¬Z ⊆ T := by
  simp only [boundarySupports, Finset.mem_filter, Finset.mem_powerset]

/-- Supports remaining when the interaction restricted to the overlap is
subtracted from the restriction to the left region and the overlap. -/
def leftSupports (A B : Finset ι) : Finset (Finset ι) :=
  (A ∪ B).powerset.filter fun Z => ¬Z ⊆ B

theorem left_hamiltonian_difference (Φ : Interaction d a b) (A B : Finset ι) (r : ℝ) :
    (restrictRegion Φ (A ∪ B)).hamiltonian r - (restrictRegion Φ B).hamiltonian r =
      ∑ Z ∈ leftSupports A B, Φ.term Z r := by
  rw [restrictRegion_hamiltonian, restrictRegion_hamiltonian, leftSupports, Finset.sum_filter]
  have hfilter : (A ∪ B).powerset.filter (fun Z => Z ⊆ B) = B.powerset := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.trans Finset.subset_union_right, h⟩⟩
  have hsum : (∑ Z ∈ (A ∪ B).powerset, if Z ⊆ B then Φ.term Z r else 0) =
      ∑ Z ∈ B.powerset, Φ.term Z r := by
    rw [← Finset.sum_filter, hfilter]
  rw [← hsum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z ⊆ B <;> simp [h]

/-- Crossing terms that involve both exterior regions, so are present in
neither of the two overlapping blocks. -/
def directSupports (A B C : Finset ι) : Finset (Finset ι) :=
  (boundarySupports (A ∪ B) C).filter fun Z => ¬Z ⊆ B ∪ C

omit [Fintype ι] in
private theorem subset_middle_of_both {A B C Z : Finset ι} (h : Disjoint (A ∪ B) C)
    (h₁ : Z ⊆ A ∪ B) (h₂ : Z ⊆ B ∪ C) : Z ⊆ B := by
  intro z hz
  exact (Finset.mem_union.mp (h₂ hz)).resolve_right
    (fun hzC => (Finset.disjoint_left.mp h) (h₁ hz) hzC)

omit [Fintype ι] in
private theorem middle_right_subset (A B C : Finset ι) : B ∪ C ⊆ A ∪ B ∪ C := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
  · exact Finset.mem_union_right _ hz

omit [Fintype ι] in
theorem right_boundary_as_filter {A B C : Finset ι} (h : Disjoint (A ∪ B) C) :
    boundarySupports B C = (boundarySupports (A ∪ B) C).filter fun Z => Z ⊆ B ∪ C := by
  ext Z
  rw [Finset.mem_filter, mem_boundarySupports, mem_boundarySupports]
  constructor
  · rintro ⟨hZ, hB, hC⟩
    exact ⟨⟨hZ.trans (middle_right_subset A B C),
      fun hAB => hB (subset_middle_of_both h hAB hZ), hC⟩, hZ⟩
  · rintro ⟨⟨_, hAB, hC⟩, hZ⟩
    exact ⟨hZ, fun hB => hAB (hB.trans Finset.subset_union_right), hC⟩

/-- The direct terms and the surviving right terms partition the exact source
boundary budget. -/
theorem boundary_budget_split (Φ : Interaction d a b) {A B C : Finset ι}
    (h : Disjoint (A ∪ B) C) (r : ℝ) :
    (∑ Z ∈ boundarySupports (A ∪ B) C, ‖Φ.term Z r‖) =
      (∑ Z ∈ boundarySupports B C, ‖Φ.term Z r‖) +
      (∑ Z ∈ directSupports A B C, ‖Φ.term Z r‖) := by
  rw [right_boundary_as_filter h, directSupports, Finset.sum_filter_add_sum_filter_not]

private theorem sum_powerset_as_indicator {γ : Type*} [AddCommMonoid γ]
    (S : Finset ι) (f : Finset ι → γ) :
    (∑ Z ∈ S.powerset, f Z) =
      ∑ Z ∈ (Finset.univ : Finset ι).powerset, if Z ⊆ S then f Z else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext Z
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

/-- Exact inclusion-exclusion for the three overlapping Hamiltonians,
including possible zero-site scalar terms. -/
theorem direct_hamiltonian_difference (Φ : Interaction d a b) {A B C : Finset ι}
    (h : Disjoint (A ∪ B) C) (r : ℝ) :
    (restrictRegion Φ (A ∪ B ∪ C)).hamiltonian r -
        ((restrictRegion Φ (A ∪ B)).hamiltonian r +
          ((restrictRegion Φ (B ∪ C)).hamiltonian r - (restrictRegion Φ B).hamiltonian r)) =
      ∑ Z ∈ directSupports A B C, Φ.term Z r := by
  simp only [restrictRegion_hamiltonian, directSupports, boundarySupports, Finset.sum_filter]
  rw [sum_powerset_as_indicator (A ∪ B ∪ C) (fun Z => Φ.term Z r),
    sum_powerset_as_indicator (A ∪ B) (fun Z => Φ.term Z r),
    sum_powerset_as_indicator (B ∪ C) (fun Z => Φ.term Z r),
    sum_powerset_as_indicator B (fun Z => Φ.term Z r),
    sum_powerset_as_indicator (A ∪ B ∪ C)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases hAB : Z ⊆ A ∪ B
  · have hABC : Z ⊆ A ∪ (B ∪ C) := by
      rw [← Finset.union_assoc]
      exact hAB.trans Finset.subset_union_left
    by_cases hBC : Z ⊆ B ∪ C
    · have hB : Z ⊆ B := subset_middle_of_both h hAB hBC
      simp [hAB, hABC, hBC, hB]
    · have hB : ¬Z ⊆ B := fun hB => hBC (hB.trans Finset.subset_union_left)
      simp [hAB, hABC, hBC, hB]
  · have hB : ¬Z ⊆ B := fun hB => hAB (hB.trans Finset.subset_union_right)
    by_cases hBC : Z ⊆ B ∪ C
    · have hABC : Z ⊆ A ∪ (B ∪ C) := by
        rw [← Finset.union_assoc]
        exact hBC.trans (middle_right_subset A B C)
      simp [hAB, hABC, hBC, hB]
    · have hC : ¬Z ⊆ C := fun hC => hBC (hC.trans Finset.subset_union_right)
      by_cases hABC : Z ⊆ A ∪ (B ∪ C) <;> simp [hAB, hABC, hBC, hB, hC]

/-- Cancelling the terms wholly in the right region reduces the conjugation
difference to terms crossing the overlap/right cut. -/
theorem crossing_conjugation_difference (Φ : Interaction d a b) (B C : Finset ι)
    (W : SpinOp d) (r : ℝ) (hFixed : ∀ Z ⊆ C, W * Φ.term Z r * star W = Φ.term Z r) :
    let K := (restrictRegion Φ (B ∪ C)).hamiltonian r - (restrictRegion Φ B).hamiltonian r
    W * K * star W - K = ∑ Z ∈ boundarySupports B C,
        (W * Φ.term Z r * star W - Φ.term Z r) := by
  dsimp only
  let S := (B ∪ C).powerset.filter fun Z => ¬Z ⊆ B
  have hK : (restrictRegion Φ (B ∪ C)).hamiltonian r -
      (restrictRegion Φ B).hamiltonian r = ∑ Z ∈ S, Φ.term Z r := by
    simpa only [S, leftSupports, Finset.union_comm C B] using
      left_hamiltonian_difference Φ C B r
  have hfilter : boundarySupports B C = S.filter fun Z => ¬ Z ⊆ C := by
    ext Z
    simp only [boundarySupports, S, Finset.mem_filter, and_assoc]
  rw [hK, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hfilter]
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases hz : Z ⊆ C
  · simp [hz, hFixed Z hz]
  · simp [hz]

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

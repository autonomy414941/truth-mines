module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition.Regions

@[expose] public section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace ι]
  {d : ι → ℕ} {a b : ℝ}

/-- Two sites in a nonzero nearest-neighbor term are at distance at most one. -/
theorem distance_le_one_in_nonzero_term (Φ : Interaction d a b) (G : SimpleGraph ι)
    {r : ℝ} {Z : Finset ι}
    (hDist : ∀ i j, G.Adj i j → dist i j ≤ 1)
    (hLocal : ∀ i j, i ∈ Z → j ∈ Z → i ≠ j → ¬G.Adj i j → Φ.term Z r = 0)
    (hZ : Φ.term Z r ≠ 0) (i j : ι) (hi : i ∈ Z) (hj : j ∈ Z) :
    dist i j ≤ 1 := by
  classical
  by_cases hij : i = j
  · subst j
    simp
  · exact hDist i j (not_not.mp fun hG => hZ (hLocal i j hi hj hij hG))

omit [MetricSpace ι] in
/-- The degree bound caps the size of the support of each nonzero term. -/
theorem nonzero_term_card_le (Φ : Interaction d a b) (G : SimpleGraph ι)
    [DecidableRel G.Adj] {D r : ℝ} {Z : Finset ι}
    (hDeg : ∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D)
    (hLocal : ∀ i j, i ∈ Z → j ∈ Z → i ≠ j → ¬G.Adj i j → Φ.term Z r = 0)
    (hZ : Φ.term Z r ≠ 0) (hNonempty : Z.Nonempty) : (Z.card : ℝ) ≤ D + 1 := by
  classical
  obtain ⟨i, hi⟩ := hNonempty
  let N := Finset.univ.filter (G.Adj i)
  have hsub : Z ⊆ insert i N := by
    intro j hj
    by_cases hij : i = j
    · subst j
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mp fun hG => hZ (hLocal i j hi hj hij hG)⟩)
  have hcard : Z.card ≤ N.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le i N)
  exact (by exact_mod_cast hcard : (Z.card : ℝ) ≤ (N.card : ℝ) + 1).trans
    (by dsimp only [N]; linarith [hDeg i])

/-- A genuine right crossing support is within one unit of the right exterior
region, and a genuine left generator term is within one unit of the left. -/
theorem left_right_term_separated (Φ : Interaction d a b) (G : SimpleGraph ι)
    {A B C Y Z : Finset ι} {r u R : ℝ}
    (hDist : ∀ i j, G.Adj i j → dist i j ≤ 1)
    (hLocal : ∀ (w : ℝ) (T : Finset ι), w ∈ Icc a b →
      ∀ i j, i ∈ T → j ∈ T → i ≠ j → ¬G.Adj i j → Φ.term T w = 0)
    (hr : r ∈ Icc a b) (hu : u ∈ Icc a b)
    (hsep : ∀ x ∈ A, ∀ y ∈ C, R ≤ dist x y)
    (hY : Y ∈ leftSupports A B) (hZ : Z ∈ boundarySupports B C)
    (hYn : Φ.term Y u ≠ 0) (hZn : Φ.term Z r ≠ 0) :
    ∀ z ∈ Z, ∀ y ∈ Y, R - 2 ≤ dist z y := by
  obtain ⟨hYsub, hYout⟩ := Finset.mem_filter.mp hY
  obtain ⟨i, hiY, hiB⟩ := Finset.not_subset.mp hYout
  have hiA : i ∈ A := (Finset.mem_union.mp (Finset.mem_powerset.mp hYsub hiY)).resolve_right hiB
  obtain ⟨hZsub, hZout, _⟩ := mem_boundarySupports.mp hZ
  obtain ⟨j, hjZ, hjB⟩ := Finset.not_subset.mp hZout
  have hjC : j ∈ C := (Finset.mem_union.mp (hZsub hjZ)).resolve_left hjB
  intro z hz y hy
  have hyi := distance_le_one_in_nonzero_term Φ G hDist (hLocal u Y hu) hYn i y hiY hy
  have hzj := distance_le_one_in_nonzero_term Φ G hDist (hLocal r Z hr) hZn z j hz hjZ
  linarith [hsep i hiA j hjC, dist_triangle i y j, dist_triangle y z j, dist_comm y z]

/-- Long separation rules out every direct term meeting both exterior regions. -/
theorem direct_term_eq_zero (Φ : Interaction d a b) (G : SimpleGraph ι)
    {A B C Z : Finset ι} {r R : ℝ}
    (hDist : ∀ i j, G.Adj i j → dist i j ≤ 1)
    (hLocal : ∀ i j, i ∈ Z → j ∈ Z → i ≠ j → ¬G.Adj i j → Φ.term Z r = 0)
    (hsep : ∀ x ∈ A, ∀ y ∈ C, R ≤ dist x y) (hR : 2 < R)
    (hZ : Z ∈ directSupports A B C) : Φ.term Z r = 0 := by
  by_contra hne
  obtain ⟨hZbd, hZnotBC⟩ := Finset.mem_filter.mp hZ
  obtain ⟨hZsub, hZnotAB, _⟩ := mem_boundarySupports.mp hZbd
  obtain ⟨i, hiZ, hiBC⟩ := Finset.not_subset.mp hZnotBC
  obtain ⟨j, hjZ, hjAB⟩ := Finset.not_subset.mp hZnotAB
  have hiAB : i ∈ A ∪ B := (Finset.mem_union.mp (hZsub hiZ)).resolve_right
    (fun hiC => hiBC (Finset.mem_union_right B hiC))
  have hiA : i ∈ A := (Finset.mem_union.mp hiAB).resolve_right
    (fun hiB => hiBC (Finset.mem_union_left C hiB))
  have hjC : j ∈ C := (Finset.mem_union.mp (hZsub hjZ)).resolve_left hjAB
  linarith [hsep i hiA j hjC, distance_le_one_in_nonzero_term Φ G hDist hLocal hne i j hiZ hjZ]

omit [MetricSpace ι] in
private theorem pairWeight_sum_swap (Φ : Interaction d a b) (L : ι → ι → ℝ)
    (I : Finset (Finset ι)) (Z : Finset ι) (u : ℝ) :
    (∑ Y ∈ I, ‖Φ.term Y u‖ * pairWeight L Z Y) =
      ∑ z ∈ Z, ∑ y, L z y * ∑ Y ∈ I, if y ∈ Y then ‖Φ.term Y u‖ else 0 := by
  simp only [pairWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hY (Y : Finset ι) :
      (∑ y ∈ Y, ‖Φ.term Y u‖ * L z y) =
        ∑ y, L z y * (if y ∈ Y then ‖Φ.term Y u‖ else 0) := by
    calc
      _ = ∑ y ∈ Y, L z y * ‖Φ.term Y u‖ :=
        Finset.sum_congr rfl fun y _ => mul_comm _ _
      _ = _ := by
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        simp
  simp only [hY]
  rw [Finset.sum_comm]

/-- Summing after the row bound costs the per-site strength, not the number
of sites on the opposite side of the overlap. -/
theorem attenuated_termWeight_le (Φ : Interaction d a b) (L : ι → ι → ℝ)
    (I : Finset (Finset ι)) (Z : Finset ι) (u R : ℝ) {M J₀ : ℝ}
    (hL : ∀ z y, 0 ≤ L z y) (hRow : ∀ z, ∑ y, L z y ≤ M) (hJ₀ : 0 ≤ J₀)
    (hBudget : ∀ y, Φ.pairStrength y y u ≤ J₀)
    (hsep : ∀ Y ∈ I, Φ.term Y u ≠ 0 → ∀ z ∈ Z, ∀ y ∈ Y, R - 2 ≤ dist z y) :
    (∑ Y ∈ I, ‖Φ.term Y u‖ *
      pairWeight (fun z y => Real.exp (-(1 : ℝ) * dist z y) * L z y) Z Y) ≤
      Real.exp (2 - R) * ((Z.card : ℝ) * M * J₀) := by
  let K := fun z y => Real.exp (-(1 : ℝ) * dist z y) * L z y
  let E := Real.exp (2 - R)
  have hW : (∑ Y ∈ I, ‖Φ.term Y u‖ * pairWeight L Z Y) ≤ (Z.card : ℝ) * M * J₀ := by
    have hsite (y : ι) : (∑ Y ∈ I, if y ∈ Y then ‖Φ.term Y u‖ else 0) ≤ J₀ := by
      refine le_trans ?_ (hBudget y)
      simp only [Interaction.pairStrength, and_self]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun Y _ => Finset.mem_powerset.mpr (Finset.subset_univ Y))
        (fun Y _ _ => by split_ifs <;> positivity)
    rw [pairWeight_sum_swap]
    calc
      _ ≤ ∑ _z ∈ Z, M * J₀ := by
        refine Finset.sum_le_sum fun z _ => ?_
        calc
          _ ≤ ∑ y, L z y * J₀ := Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hsite y) (hL z y)
          _ = (∑ y, L z y) * J₀ := (Finset.sum_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hRow z) hJ₀
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    _ ≤ ∑ Y ∈ I, ‖Φ.term Y u‖ * (E * pairWeight L Z Y) := by
      refine Finset.sum_le_sum fun Y hY => ?_
      by_cases h : Φ.term Y u = 0
      · rw [h, norm_zero, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        unfold pairWeight
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [hsep Y hY h z hz y hy])) (hL z y)
    _ = E * ∑ Y ∈ I, ‖Φ.term Y u‖ * pairWeight L Z Y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

import TruthMines.RuskaiAudenaert.Rank
import TruthMines.RuskaiAudenaert.Ends

/-!
# Compact rank strata of half-splits
-/
noncomputable section

namespace TruthMines.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder


variable {m n : ℕ}

abbrev Choi (m n : ℕ) := Mat (Fin m × Fin n)

/-- Partial trace over the output space. -/
def marginal : Choi m n →ₗ[ℝ] Mat (Fin m) where
  toFun X := Matrix.of fun i j => ∑ a : Fin n, X (i,a) (j,a)
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' t X := by ext i j; simp [Finset.smul_sum]

theorem marginal_hermitian {X : Choi m n} (h : X.IsHermitian) :
    (marginal X).IsHermitian := by
  ext i j
  change star (∑ a : Fin n, X (j,a) (i,a)) = ∑ a : Fin n, X (i,a) (j,a)
  rw [star_sum]
  exact Finset.sum_congr rfl fun a _ => congrFun (congrFun h.eq (i,a)) (j,a)

/-- A split is determined by the first summand. -/
def splits (P : Choi m n) : Set (Choi m n) :=
  {X | X.PosSemidef ∧ (P-X).PosSemidef ∧ marginal X = (1/2 : ℝ) • marginal P}

/-- Cap the sum of ranks of the two summands. -/
def level (P : Choi m n) (j : ℕ) : Set (Choi m n) :=
  {X | X ∈ splits P ∧ X.rank + (P-X).rank ≤ j}

variable {P X Y Z : Choi m n}

theorem split_symm (h : X ∈ splits P) : P-X ∈ splits P := by
  refine ⟨h.2.1, by rw [sub_sub_cancel]; exact h.1, ?_⟩
  rw [map_sub, h.2.2]
  module

theorem level_symm {j : ℕ} (h : X ∈ level P j) : P-X ∈ level P j :=
  ⟨split_symm h.1, by rw [sub_sub_cancel, add_comm]; exact h.2⟩

theorem splits_nonempty (h : P.PosSemidef) : (splits P).Nonempty := by
  have he : P - (1/2:ℝ) • P = (1/2:ℝ) • P := by module
  have ha := h.smul (by norm_num : (0:ℝ) ≤ 1/2)
  exact ⟨_, ha, he.symm ▸ ha, map_smul _ _ _⟩

theorem complement_combination (P Y Z : Choi m n) {a b : ℝ} (hab : a+b=1) :
    P - (a • Y + b • Z) = a • (P-Y) + b • (P-Z) := by
  calc
    _ = (a+b) • P - (a • Y + b • Z) := by rw [hab, one_smul]
    _ = _ := by module

theorem splits_convex (P : Choi m n) : Convex ℝ (splits P) := by
  intro Y hy Z hz a b ha hb hab
  refine ⟨(hy.1.smul ha).add (hz.1.smul hb), ?_, ?_⟩
  · rw [complement_combination _ _ _ hab]
    exact (hy.2.1.smul ha).add (hz.2.1.smul hb)
  · rw [map_add, map_smul, map_smul, hy.2.2, hz.2.2, ← add_smul, hab, one_smul]

theorem compact_splits (P : Choi m n) : IsCompact (splits P) := by
  have e : splits P = Set.Icc 0 P ∩ {X | marginal X = (1/2:ℝ) • marginal P} := by
    ext x
    simp only [splits, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_Icc, and_assoc]
    exact and_congr Matrix.nonneg_iff_posSemidef.symm
      (and_congr (Matrix.nonneg_iff_posSemidef.symm.trans sub_nonneg) Iff.rfl)
  rw [e]
  apply IsCompact.inter_right _ (isClosed_eq marginal.continuous_of_finiteDimensional
    continuous_const)
  apply (isCompact_closedBall (0 : Choi m n) ‖P‖).of_isClosed_subset isClosed_Icc
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    CStarAlgebra.norm_le_norm_of_le_of_nonneg hx.2 hx.1

open Filter Topology

theorem compact_level (P : Choi m n) (j : ℕ) : IsCompact (level P j) := by
  apply (compact_splits P).inter_right (t := {X | X.rank + (P-X).rank ≤ j})
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro X hx
  have hc : ContinuousAt (fun Y => P-Y) X := by fun_prop
  filter_upwards [rank_persists X, hc.eventually (rank_persists (P-X))] with Y ha hb
  exact fun h => hx ((Nat.add_le_add ha hb).trans h)

/-- Every point of a segment has both ranks bounded by those at an interior point. -/
theorem rank_segment (hy : Y ∈ splits P) (hz : Z ∈ splits P)
    (hx : X ∈ openSegment ℝ Y Z) {U : Choi m n} (hu : U ∈ segment ℝ Y Z) :
    null X ≤ null U ∧ null (P-X) ≤ null (P-U) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  obtain ⟨c, d, _, _, hcd, rfl⟩ := hu
  rw [complement_combination _ _ _ hab, complement_combination _ _ _ hcd,
    null_segment hy.1 hz.1 ha hb, null_segment hy.2.1 hz.2.1 ha hb]
  exact ⟨null_combination _ _ _ _, null_combination _ _ _ _⟩

end TruthMines.RuskaiAudenaert

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Linarith

/-!
# Integer certificates for lattice coverings of simplices

A grid cover gives short nonnegative representatives of *all* residue classes.
Rounding down loses less than one in each coordinate, so this also certifies
coverage of real space. The lattice index is the covolume in grid units.
-/

namespace TruthMines.SimplexLatticeCoverings
open Finset Matrix

abbrev Grid (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- The translates of the integer simplex of radius `k` cover the grid. -/
def GridCover (L : AddSubgroup (Grid d)) (k : ℤ) : Prop :=
  ∀ x : Grid d, ∃ l ∈ L, l ≤ x ∧ ∑ i, (x i - l i) ≤ k

/-- The translates of the closed coordinate simplex of radius `r` cover real space. -/
def SimplexCover (L : AddSubgroup (Grid d)) (r : ℤ) : Prop :=
  ∀ x : Fin d → ℝ, ∃ l ∈ L, (∀ i, (l i : ℝ) ≤ x i) ∧ ∑ i, (x i - l i) ≤ (r : ℝ)

theorem GridCover.real {L : AddSubgroup (Grid d)} {k : ℤ} (h : GridCover L k) :
    SimplexCover L (k + d) := by
  intro x
  obtain ⟨l, hl, hle, hsum⟩ := h (fun i => ⌊x i⌋)
  refine ⟨l, hl, fun i => le_trans ?_ (Int.floor_le _), ?_⟩
  · exact_mod_cast hle i
  calc
    _ ≤ ∑ i, (((⌊x i⌋ - l i : ℤ) : ℝ) + 1) := by
      apply sum_le_sum
      intro i _
      push_cast
      linarith [Int.lt_floor_add_one (x i)]
    _ ≤ (↑(k + (d : ℤ)) : ℝ) := by
      rw [sum_add_distrib, ← Int.cast_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast
      exact add_le_add_left (by exact_mod_cast hsum) _

/-- In a minimum-weight nonnegative representative, no positive-weight lattice
move can be subtracted while staying in the orthant. -/
def Reduced (L : AddSubgroup (Grid d)) (y : Grid d) : Prop :=
  ∀ w ∈ L, w ≤ y → ∑ i, w i ≤ 0

theorem gridCover_of_reduced {L : AddSubgroup (Grid d)} {k : ℤ} (hi : L.index ≠ 0)
    (bound : ∀ y, 0 ≤ y → Reduced L y → ∑ i, y i ≤ k) : GridCover L k := by
  classical
  intro x
  let P (n : ℕ) := ∃ l ∈ L, l ≤ x ∧ ∑ i, (x i - l i) = (n : ℤ)
  have nonneg (l : Grid d) (hle : l ≤ x) : 0 ≤ ∑ i, (x i - l i) :=
    sum_nonneg fun i _ => sub_nonneg.mpr (hle i)
  have existsRep : ∃ n, P n := by
    let l := L.index • (fun i => x i / (L.index : ℤ))
    have hle : l ≤ x := by
      intro i
      change L.index • (x i / (L.index : ℤ)) ≤ x i
      rw [nsmul_eq_mul]
      have h := Int.emod_nonneg (x i) (by exact_mod_cast hi : (L.index : ℤ) ≠ 0)
      linarith [Int.emod_add_mul_ediv (x i) L.index]
    exact ⟨_, l, L.nsmul_index_mem _, hle, (Int.toNat_of_nonneg (nonneg l hle)).symm⟩
  obtain ⟨l, hl, hle, hs⟩ := Nat.find_spec existsRep
  refine ⟨l, hl, hle, bound (x - l) (sub_nonneg.mpr hle) ?_⟩
  intro w hw hwy
  have hwle : l + w ≤ x := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp hwy
  have hm := Nat.find_min' existsRep
    (show P (∑ i, (x i - (l + w) i)).toNat from
      ⟨l + w, L.add_mem hl hw, hwle, (Int.toNat_of_nonneg (nonneg _ hwle)).symm⟩)
  have hcast := Int.ofNat_le.mpr hm
  rw [Int.toNat_of_nonneg (nonneg _ hwle)] at hcast
  simp only [Pi.add_apply, sum_sub_distrib, sum_add_distrib] at hcast hs
  linarith

/-- Integer column span as an additive subgroup. -/
def columns (A : Matrix (Fin d) (Fin d) ℤ) : AddSubgroup (Grid d) :=
  A.mulVecLin.toAddMonoidHom.range

theorem columns_index {A : Matrix (Fin d) (Fin d) ℤ} (ha : A.det ≠ 0) :
    (columns A).index = A.det.natAbs := by
  have inj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero ha
  have h := Submodule.natAbs_det_equiv A.mulVecLin.range
    (LinearEquiv.ofInjective A.mulVecLin inj)
  change (LinearMap.det A.mulVecLin).natAbs = (columns A).index at h
  rw [← h]
  exact congrArg Int.natAbs (LinearMap.det_toLin' A)

end TruthMines.SimplexLatticeCoverings

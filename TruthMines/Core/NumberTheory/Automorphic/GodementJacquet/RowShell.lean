/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowHaar
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowDecomposition

/-! Minimum-order shells and their actual last-row pivots. -/

@[expose] public noncomputable section

open Matrix Set Metric NumberField
open scoped Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Kv" => finitePlaceIntegralSubgroup n v

theorem rowBall_eq_smul (n e : ℕ) :
    rowBall v n e = (v.uniformizer ^ (e : ℤ)) • rowBall v n 0 := by
  ext r
  simp [rowBall, coordinateBall, Set.mem_smul_set_iff_inv_smul_mem, Pi.smul_apply]

private theorem rowRight_mem_rowBall_zero_iff (k : Kv) (r : Fin n → Fv) :
    rowRightEquiv v k.val r ∈ rowBall v n 0 ↔ r ∈ rowBall v n 0 := by
  constructor
  · intro h
    have hi := rowRight_preserves_integer v k⁻¹.val k⁻¹.property h
    rw [← rowRightEquiv_apply_mul v] at hi
    simpa only [Subgroup.coe_inv, mul_inv_cancel, rowRightEquiv_apply, Units.val_one,
      Matrix.vecMul_one] using hi
  · exact rowRight_preserves_integer v k.val k.property

/-- An integral group element preserves every uniformizer lattice, not just
the mass-one integer cube. -/
theorem rowRight_mem_rowBall_iff (k : Kv) (r : Fin n → Fv) (e : ℕ) :
    rowRightEquiv v k.val r ∈ rowBall v n e ↔ r ∈ rowBall v n e := by
  rw [rowBall_eq_smul v n e, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
  let a := (v.uniformizer ^ (e : ℤ))⁻¹
  change ((a : Fv) • rowRightEquiv v k.val r) ∈ rowBall v n 0 ↔
    ((a : Fv) • r) ∈ rowBall v n 0
  rw [← (rowRightEquiv v k.val).map_smul]
  exact rowRight_mem_rowBall_zero_iff v k _

theorem rowRight_mem_rowShell_iff (k : Kv) (r : Fin n → Fv) (e : ℕ) :
    rowRightEquiv v k.val r ∈ rowShell v n e ↔ r ∈ rowShell v n e := by
  simp only [rowShell, Set.mem_sdiff, rowRight_mem_rowBall_iff]

theorem unit_mem_coordinateBall_iff (a : Fvˣ) (e : ℕ) :
    (a : Fv) ∈ coordinateBall v e ↔ (e : ℤ) ≤ v.ord a := by
  rw [coordinateBall_eq_closedBall, mem_closedBall, dist_zero_right, v.norm_eq,
    (zpow_right_strictMono₀ v.one_lt_step).le_iff_le]
  omega

theorem rowBall_single_iff (i : Fin n) (a : Fvˣ) (e : ℕ) :
    Pi.single i (a : Fv) ∈ rowBall v n e ↔ (e : ℤ) ≤ v.ord a := by
  change (∀ j ∈ (Set.univ : Set (Fin n)), (Pi.single i (a : Fv) : Fin n → Fv) j ∈ coordinateBall v e) ↔ _
  constructor
  · intro h
    exact (unit_mem_coordinateBall_iff v a e).1 (by simpa using h i (Set.mem_univ i))
  · intro h j _
    by_cases hji : j = i
    · subst j
      simpa using (unit_mem_coordinateBall_iff v a e).2 h
    · rw [Pi.single_eq_of_ne hji, coordinateBall_eq_closedBall]
      exact mem_closedBall_self (zpow_nonneg (zero_lt_one.trans v.one_lt_step).le _)

theorem rowShell_single_iff (i : Fin n) (a : Fvˣ) (e : ℕ) :
    Pi.single i (a : Fv) ∈ rowShell v n e ↔ v.ord a = (e : ℤ) := by
  rw [rowShell, Set.mem_sdiff, rowBall_single_iff, rowBall_single_iff]
  omega

/-- Choosing a pivot on a fixed fibre gives its true valuation. This
statement deliberately does not require a measurable choice of pivots. -/
theorem exists_rowShell_pivot (r : Fin (n + 1) → Fv) (hr : r ≠ 0) (e : ℕ)
    (he : r ∈ rowShell v (n + 1) e) :
    ∃ k : finitePlaceIntegralSubgroup (n + 1) v, ∃ a : Fvˣ,
      r ᵥ* k.val.val = Pi.single (Fin.last n) (a : Fv) ∧ v.ord a = (e : ℤ) := by
  obtain ⟨k, a, hk⟩ := exists_integral_right_row_pivot v r hr
  refine ⟨k, a, hk, (rowShell_single_iff v (Fin.last n) a e).1 ?_⟩
  simpa only [rowRightEquiv_apply, hk] using (rowRight_mem_rowShell_iff v k r e).2 he

/-- Every nonzero integer row has exactly one minimum-order shell. -/
theorem existsUnique_rowShell_of_integral (r : Fin (n + 1) → Fv) (hr : r ≠ 0)
    (hI : r ∈ rowBall v (n + 1) 0) : ∃! e : ℕ, r ∈ rowShell v (n + 1) e := by
  obtain ⟨k, a, hk⟩ := exists_integral_right_row_pivot v r hr
  have hnonneg : 0 ≤ v.ord a := by
    have h := (rowRight_mem_rowBall_iff v k r 0).2 hI
    rw [rowRightEquiv_apply, hk, rowBall_single_iff] at h
    simpa using h
  have hcast : (Int.toNat (v.ord a) : ℤ) = v.ord a := Int.toNat_of_nonneg hnonneg
  refine ⟨Int.toNat (v.ord a), ?_, ?_⟩
  · apply (rowRight_mem_rowShell_iff v k r _).1
    rw [rowRightEquiv_apply, hk, rowShell_single_iff]
    exact hcast.symm
  · intro e he
    have h := (rowRight_mem_rowShell_iff v k r e).2 he
    rw [rowRightEquiv_apply, hk, rowShell_single_iff] at h
    omega

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

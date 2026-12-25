module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Ring
public import TruthMines.Results.SimplexLatticeCoverings.Grid

@[expose] public section

/-!
# A scaled dual root lattice

This is the starting lattice of Dougherty and Faber and of Aguiló, Fiol
and Pérez. We use its action on *coefficient vectors* to pass to sublattices.
-/

namespace TruthMines.Results.SimplexLatticeCoverings
open Finset Matrix

variable {d : ℕ}

def ones (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  of (fun _ _ => 1)

/-- The scaled dual root basis in simplex coordinates. -/
def rootBasis (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  ((d : ℤ) + 1) • (1 : Matrix (Fin d) (Fin d) ℤ) - ones d

def rootMap (d : ℕ) : Grid d →+ Grid d :=
  (rootBasis d).mulVecLin.toAddMonoidHom

theorem rootMap_apply (z : Grid d) (i : Fin d) :
    rootMap d z i = (d + 1 : ℤ) * z i - ∑ j, z j := by
  change (rootBasis d *ᵥ z) i = _
  rw [rootBasis, sub_mulVec, smul_mulVec, one_mulVec]
  simp [mulVec, dotProduct, ones]

theorem rootMap_sum (z : Grid d) : ∑ i, rootMap d z i = ∑ i, z i := by
  simp only [rootMap_apply, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem rootBasis_det (hd : 0 < d) : (rootBasis d).det = (d + 1 : ℤ) ^ (d - 1) := by
  have prod : rootBasis d * (1 + ones d) = ((d : ℤ) + 1) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    have ho : ones d * ones d = (d : ℤ) • ones d := by
      ext i j
      simp [ones, Matrix.mul_apply]
    rw [rootBasis, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, ho]
    simp only [add_smul, one_smul]
    abel
  have addDet : (1 + ones d).det = (d : ℤ) + 1 := by
    have h := det_one_add_replicateCol_mul_replicateRow (ι := Unit)
      (fun _ : Fin d => (1 : ℤ)) (fun _ => 1)
    have hJ : replicateCol Unit (fun _ : Fin d => (1 : ℤ)) *
        replicateRow Unit (fun _ : Fin d => (1 : ℤ)) = ones d := by
      ext i j
      simp [Matrix.mul_apply, ones]
    rw [hJ] at h
    simpa [dotProduct, add_comm] using h
  have h := congrArg Matrix.det prod
  rw [det_mul, addDet, det_smul, det_one, mul_one, Fintype.card_fin] at h
  apply mul_right_cancel₀ (show (d : ℤ) + 1 ≠ 0 by omega)
  rw [h, ← pow_succ, Nat.sub_add_cancel hd]

theorem rootMap_index (hd : 0 < d) : (rootMap d).range.index = (d + 1) ^ (d - 1) := by
  change (columns (rootBasis d)).index = _
  have hn : (rootBasis d).det ≠ 0 := by
    rw [rootBasis_det hd]
    exact pow_ne_zero _ (by omega)
  rw [columns_index hn, rootBasis_det hd]
  exact_mod_cast Int.natAbs_natCast ((d + 1) ^ (d - 1))

/-- The superlevel sets of a reduced grid point fit under a staircase.
If too many entries exceed `k`, subtract the sum of those columns. -/
private theorem level_bound {y : Grid d} (hy : 0 ≤ y)
    (hr : Reduced (rootMap d).range y) {k : ℕ} (hk : k < d) :
    #{i | k < (y i).toNat} ≤ d - 1 - k := by
  let S := univ.filter (fun i => k < (y i).toNat)
  let z : Grid d := fun i => if i ∈ S then 1 else 0
  have hz : ∑ i, z i = (S.card : ℤ) := by simp [z]
  change S.card ≤ _
  by_contra! h
  have he : rootMap d z ≤ y := by
    intro i
    rw [rootMap_apply, hz]
    have hn : 0 ≤ y i := hy i
    by_cases hm : i ∈ S
    · have hlt : k < (y i).toNat := (mem_filter.mp hm).2
      simp [z, hm]
      omega
    · simp [z, hm]
      omega
  have hh := hr _ ⟨z, rfl⟩ he
  rw [rootMap_sum, hz] at hh
  omega

/-- Grid fundamental representatives for the starting lattice. -/
theorem rootMap_cover (hd : 0 < d) :
    GridCover (rootMap d).range (↑(d * (d - 1) / 2 : ℕ)) := by
  apply gridCover_of_reduced (by rw [rootMap_index hd]; exact pow_ne_zero _ (by omega))
  intro y hy hr
  have small (i : Fin d) : (y i).toNat ≤ d := by
    have h := level_bound hy hr (Nat.sub_lt hd (by decide : 0 < 1))
    by_contra! he
    have hn : 0 < #{j | d - 1 < (y j).toNat} :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    omega
  have layer (i : Fin d) : (y i).toNat = ∑ k ∈ range d, if k < (y i).toNat then 1 else 0 := by
    rw [← card_filter]
    have he : (range d).filter (fun k => k < (y i).toNat) = range (y i).toNat := by
      ext k
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le (small i)
    rw [he, card_range]
  have estimate : ∑ i, (y i).toNat ≤ d * (d - 1) / 2 := by
    rw [show (∑ i, (y i).toNat) = ∑ i, ∑ k ∈ range d, (if k < (y i).toNat then 1 else 0)
          from sum_congr rfl fun i _ => layer i, sum_comm]
    calc
      _ ≤ ∑ k ∈ range d, (d - 1 - k) := by
        apply sum_le_sum
        intro k hk
        rw [← card_filter]
        exact level_bound hy hr (mem_range.mp hk)
      _ = _ := (sum_range_reflect (fun j => j) d).trans (sum_range_id d)
  have he := Int.ofNat_le.mpr estimate
  rw [Nat.cast_sum] at he
  have eqy (i : Fin d) : ((y i).toNat : ℤ) = y i := Int.toNat_of_nonneg (hy i)
  simpa only [eqy] using he

end TruthMines.Results.SimplexLatticeCoverings

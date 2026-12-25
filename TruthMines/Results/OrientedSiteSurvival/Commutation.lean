module

public import TruthMines.Results.OrientedSiteSurvival.Tables

/-!
# Finite support of every local comparison
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

open Finset

namespace Table

variable {d : Table} {i j : ℕ}

lemma far_r (d : Table) (t : Tag) (hj : 7 ≤ j) (hij : i + 3 < j) :
    d.kernel t i j = d.g i := by
  cases t <;> simp [kernel, min_eq_left (show i ≤ j by omega), not_lt.mpr hj, hij]

lemma far_l (d : Table) (t : Tag) (hi : 7 ≤ i) (hij : j + 3 < i) :
    d.kernel t i j = d.g j := by
  cases t <;> simp [kernel, min_eq_right (show j ≤ i by omega), not_lt.mpr hi, hij]

lemma shift (d : Table) (t : Tag) (hi : 7 ≤ i) (hj : 7 ≤ j) :
    d.kernel t (i+1) (j+1) = d.kernel t i j + 1 := by
  have hm : 7 ≤ min i j := by omega
  have hm' : min (i+1) (j+1) = min i j + 1 := by omega
  have hg : d.g (min (i+1) (j+1)) = d.g (min i j) + 1 := by
    rw [hm']
    simp [g, not_lt.mpr hm, not_lt.mpr (by omega : 7 ≤ min i j + 1)]
    ring
  cases t with
  | none => exact hg
  | some a =>
    have hdiff : ((j+1 : ℕ) : ℤ) - (↑(i+1 : ℕ) : ℤ) = j - (i : ℤ) := by omega
    have hiff : (i+1+3 < j+1 ∨ j+1+3 < i+1) ↔ (i+3 < j ∨ j+3 < i) := by omega
    simp only [kernel, not_lt.mpr hi, not_lt.mpr (by omega : 7 ≤ i+1), false_and,
      ite_false, hg, hdiff, hiff]
    ring

private lemma moment_r (d : Table) (tag : Tag) (b : Bool) (hi : i ≤ 7) (hj : 12 ≤ j) :
    d.D tag (d.T b (e i)) (e j) = d.moment (d.T b (e i)) := by
  have hf (k : ℕ) (hk : k ≤ 8) : d.kernel tag k j = d.g k :=
    d.far_r _ (by omega) (by omega)
  rcases hi.eq_or_lt with rfl | hi
  · rw [d.T_tail _ le_rfl]
    simp [stencil, hf 6, hf 7, hf 8]
  · rw [d.T_corner _ hi, map_sum, LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    simp [hf k (by omega)]

private lemma moment_l (d : Table) (tag : Tag) (b : Bool) (hi : 12 ≤ i) (hj : j ≤ 7) :
    d.D tag (e i) (d.T b (e j)) = d.moment (d.T b (e j)) := by
  have hf (k : ℕ) (hk : k ≤ 8) : d.kernel tag i k = d.g k :=
    d.far_l _ (by omega) (by omega)
  rcases hj.eq_or_lt with rfl | hj
  · rw [d.T_tail _ le_rfl]
    simp [stencil, hf 6, hf 7, hf 8]
  · rw [d.T_corner _ hj, map_sum, map_sum]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    simp [hf k (by omega)]

/-- The two kernels have identical band terms outside the corner.
For the basic adjoint identity we instead use two uncorrected kernels. -/
lemma commute (h : d.Boundary) (u v : Tag)
    (huv : u.isSome = v.isSome) (b z : Bool) (hij : 12 ≤ i ∨ 12 ≤ j) :
    d.D u (d.T b (e i)) (e j) = d.D v (e i) (d.T z (e j)) := by
  by_cases hi : i ≤ 7
  · have hj : 12 ≤ j := by omega
    rw [moment_r _ _ _ hi hj, h.height _ _ hi, d.T_tail _ (by omega : 7 ≤ j)]
    simp only [stencil, map_add, map_smul, smul_eq_mul, D_e,
      d.far_r v (i := i) (by omega : 7 ≤ j - 1) (by omega),
      d.far_r v (i := i) (by omega : 7 ≤ j) (by omega),
      d.far_r v (i := i) (by omega : 7 ≤ j + 1) (by omega)]
    ring
  by_cases hj : j ≤ 7
  · have hi' : 12 ≤ i := by omega
    rw [moment_l _ _ _ hi' hj, h.height _ _ hj, d.T_tail _ (by omega : 7 ≤ i)]
    simp only [stencil, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, D_e, d.far_l u (j := j) (by omega : 7 ≤ i - 1) (by omega),
      d.far_l u (j := j) (by omega : 7 ≤ i) (by omega),
      d.far_l u (j := j) (by omega : 7 ≤ i + 1) (by omega)]
    ring
  have ht (r s : ℕ) (hr : 7 ≤ r) : d.kernel u r s = d.kernel v r s := by
    cases u <;> cases v <;> simp_all only [Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, Bool.true_eq_false, kernel, not_lt.mpr hr, false_and, ite_false]
  have h₁ := d.shift v (i := i-1) (j := j) (by omega) (by omega)
  have h₂ := d.shift v (i := i) (j := j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h₁ h₂
  rw [d.T_tail b (by omega : 7 ≤ i), d.T_tail z (by omega : 7 ≤ j)]
  simp only [stencil, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, D_e, ht (i-1) j (by omega), ht i j (by omega), ht (i+1) j (by omega),
    h₁, h₂]
  ring

end Table

end

end TruthMines.Results.OrientedSiteSurvival

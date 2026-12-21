module

public import TruthMines.FractionLattices.Basis
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.FractionLattices

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def PreservesSign (M : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → ∃ i, x i ≠ 0 ∧ 0 ≤ x i * (M *ᵥ x) i

def P0 (M : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, 0 ≤ (M.submatrix (fun i : s => i.val) (fun i : s => i.val)).det

private theorem det_nonneg {M : Matrix ι ι ℝ} (h : PreservesSign M) : 0 ≤ M.det := by
  let f (t : ℝ) := ((1 - t) • (1 : Matrix ι ι ℝ) + t • M).det
  have hc : Continuous f := by
    unfold f
    apply Continuous.matrix_det
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have he : f 1 = M.det := by simp [f]
  have hs : f 0 = 1 := by simp [f]
  by_contra! hneg
  have h0 : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
    rw [he, hs]
    exact ⟨hneg.le, zero_le_one⟩
  obtain ⟨t, ⟨ht, ht'⟩, hz⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn h0
  have ht1 : t < 1 := lt_of_le_of_ne ht' fun heq => by
    rw [heq, he] at hz
    exact hneg.ne hz
  obtain ⟨x, hx, hmx⟩ := exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨i, hi, hi'⟩ := h x hx
  have hi0 := congrFun hmx i
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.zero_apply] at hi0
  nlinarith only [congrArg (fun r => x i * r) hi0,
    mul_pos (sub_pos.mpr ht1) (sq_pos_of_ne_zero hi), mul_nonneg ht hi']

/-- Use a strict positive identity term to exclude a zero of a principal determinant. -/
theorem PreservesSign.p0 {M : Matrix ι ι ℝ} (h : PreservesSign M) : P0 M := by
  intro s
  apply det_nonneg
  intro x hx
  let y (i : ι) := if hi : i ∈ s then x ⟨i, hi⟩ else 0
  have he (i : s) : y i.val = x i := by simp [y, i.property]
  have hy : y ≠ 0 := by
    intro hz
    exact hx <| funext fun i => (he i).symm.trans (congrFun hz i.val)
  obtain ⟨i, hi, hsign⟩ := h y hy
  have hm : i ∈ s := by
    by_contra hn
    simp [y, hn] at hi
  refine ⟨⟨i, hm⟩, by rwa [← he], ?_⟩
  have he' : (M *ᵥ y) i =
      (M.submatrix (fun j : s => j.val) (fun j : s => j.val) *ᵥ x) ⟨i, hm⟩ := by
    change ∑ j : ι, M i j * y j = ∑ j : s, M i j.val * x j
    rw [← sum_subset (subset_univ s) (f := fun j => M i j * y j)
      (fun j _ hj => by simp [y, hj]), sum_subtype s (p := fun j => j ∈ s) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun j _ => by rw [he]
  rw [he'] at hsign
  rwa [← he]

end TruthMines.FractionLattices

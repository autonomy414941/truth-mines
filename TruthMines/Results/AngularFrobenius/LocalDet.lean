module

public import TruthMines.Results.AngularFrobenius.Charges

/-! # The interpolation determinant at finite precision -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Finset Matrix

variable {F : Type} [NormedField F] [IsUltrametricDist F]
variable {d s : ℕ}

private theorem row_bound (A : Matrix (Fin d) (Fin d) F) (w : Fin d → ℕ)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ i j, ‖A i j‖ ≤ u ^ w i) :
    ‖A.det‖ ≤ u ^ ∑ i, w i := by
  rw [det_apply']
  refine ultra_sum _ _ (by positivity) ?_
  intro σ _
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (by positivity)
    (IsUltrametricDist.norm_intCast_le_one ..)).trans ?_
  calc
    _ ≤ ∏ j, u ^ w (σ j) := by
      gcongr with j
      exact h _ _
    _ = _ := by rw [prod_pow_eq_pow_sum, Equiv.sum_comp σ w]

private def charge : Option (Fin s) → ℕ
  | none => s
  | some j => j.val

private def rankRow (v : Fin s → Fin d → F) (e : Fin d → Fin d → F)
    (i : Fin d) : Option (Fin s) → Fin d → F
  | none => e i
  | some j => v j

private def price (a : Fin d → Fin s → F) (i : Fin d) : Option (Fin s) → F
  | none => 1
  | some j => a i j

private theorem term_bound (v : Fin s → Fin d → F)
    (e : Fin d → Fin d → F) (a : Fin d → Fin s → F)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : ∀ k j, ‖v k j‖ ≤ 1)
    (he : ∀ i j, ‖e i j‖ ≤ u ^ s)
    (ha : ∀ i k, ‖a i k‖ ≤ u ^ k.val)
    (r : Fin d → Option (Fin s)) :
    ‖(Matrix.of fun i j => price a i (r i) * rankRow v e i (r i) j).det‖ ≤
      u ^ ∑ i : Fin d, min i.val s := by
  let w : Fin d → ℕ := fun i => charge (r i)
  have hw (i) : w i ≤ s := by
    unfold w
    cases r i with
    | none => exact le_rfl
    | some j => exact j.isLt.le
  by_cases hh : Set.InjOn w {i | w i < s}
  · refine (row_bound _ w hu ?_).trans (pow_le_pow_of_le_one hu hu' (charge_lower w hw hh))
    intro i j
    change ‖price a i (r i) * rankRow v e i (r i) j‖ ≤ u ^ charge (r i)
    cases r i with
    | none => simpa [price, rankRow, charge] using he i j
    | some k =>
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hv k j)).trans (ha i k)
  · unfold Set.InjOn at hh
    push Not at hh
    obtain ⟨i,hi,j,hj,hi',hne⟩ := hh
    have hr : rankRow v e i (r i) = rankRow v e j (r j) := by
      change charge (r i) < s at hi
      change charge (r j) < s at hj
      change charge (r i) = charge (r j) at hi'
      cases hri : r i <;> cases hrj : r j <;>
        simp [hri,hrj,charge,rankRow] at hi hj hi' ⊢
      exact congrArg v (Fin.ext hi')
    let A : Matrix (Fin d) (Fin d) F := Matrix.of fun i => rankRow v e i (r i)
    change ‖(Matrix.of fun i j => price a i (r i) * A i j).det‖ ≤ _
    rw [det_mul_column (fun i => price a i (r i)) A, Matrix.det_zero_of_row_eq hne
      (show A i = A j from hr), mul_zero, norm_zero]
    positivity

theorem expanded_det_bound (A : Matrix (Fin d) (Fin d) F)
    (v : Fin s → Fin d → F) (e : Fin d → Fin d → F) (a : Fin d → Fin s → F)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : ∀ k j, ‖v k j‖ ≤ 1)
    (he : ∀ i j, ‖e i j‖ ≤ u ^ s)
    (ha : ∀ i k, ‖a i k‖ ≤ u ^ k.val)
    (hA : ∀ i j, A i j = e i j + ∑ k, a i k * v k j) :
    ‖A.det‖ ≤ u ^ ∑ i : Fin d, min i.val s := by
  let rows := fun (i : Fin d) (k : Option (Fin s)) (j : Fin d) =>
    price a i k * rankRow v e i k j
  have hrow : (fun i => ∑ k, rows i k) = A := by
    ext i j
    simp [Fintype.sum_option, rows, price, rankRow, hA]
  change ‖Matrix.detRowAlternating.toMultilinearMap A‖ ≤ _
  rw [← hrow, MultilinearMap.map_sum (α := fun _ => Option (Fin s))]
  exact ultra_sum _ _ (pow_nonneg hu _) fun r _ => term_bound v e a hu hu' hv he ha r

end TruthMines.Results.AngularFrobenius

module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Construction
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Degree bounds for the universal circuit

Every table output is homogeneous in the original variables, while a
positive slice of degree k has total degree at most 3k-1 including the
coefficient parameters. These are degrees of the evaluated formal
polynomials, without requiring syntactic degree bounds on source circuits.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Universal

open MvPolynomial
open scoped BigOperators Classical

variable (K : Type*) [Field K]
variable (V J : Type*) [Fintype V] [Fintype J] (d : ℕ)

def inputWeight : Vars V J d → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

def parameterWeight : Vars V J d → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def sliceBound (k : ℕ) : ℕ := if k = 0 then 1 else 3*k-1

omit [Fintype V] [Fintype J] in
private theorem xHom_input (x : V) :
    (X (.inl x) : MvPolynomial (Vars V J d) K).IsWeightedHomogeneous
      (inputWeight V J d) 1 := isWeightedHomogeneous_X K _ _

omit [Fintype V] [Fintype J] in
private theorem xHom_parameter (p : Parameters V J d) :
    (X (.inr p) : MvPolynomial (Vars V J d) K).IsWeightedHomogeneous
      (inputWeight V J d) 0 := isWeightedHomogeneous_X K _ _

omit [Fintype V] [Fintype J] in
private theorem initial_hom (o : Slots J d) :
    ((initialTable K V J d).eval o).IsWeightedHomogeneous
      (inputWeight V J d) o.2.val := by
  rw [initialTable_eval]
  split
  · rename_i h
    rw [h]
    exact xHom_parameter K V J d _
  · exact isWeightedHomogeneous_zero _ _ _

omit [Fintype V] [Fintype J] in
private theorem initial_bound (o : Slots J d) :
    ((initialTable K V J d).eval o).totalDegree ≤ sliceBound o.2.val := by
  rw [initialTable_eval]
  split
  · rename_i h
    simp [h, sliceBound]
  · simp

private theorem stage_hom (T : MultiCircuit K (Vars V J d) (Slots J d))
    (H : ∀ o, (T.eval o).IsWeightedHomogeneous (inputWeight V J d) o.2.val)
    (k : Fin (d + 1)) (o : Slots J d) :
    ((stepTable K V J d T k).eval o).IsWeightedHomogeneous
      (inputWeight V J d) o.2.val := by
  rw [stepTable_eval]
  split
  · rename_i h
    rw [h]
    split
    · rename_i hk
      rw [hk]
      apply (weightedHomogeneousSubmodule K (inputWeight V J d) 1).sum_mem
      intro x _
      exact (xHom_parameter K V J d _).mul (xHom_input K V J d x)
    · apply (weightedHomogeneousSubmodule K (inputWeight V J d) k.val).sum_mem
      intro t _
      split
      · rename_i ht
        have hsum : 0 + t.1.val + (complementDegree d k t.1).val = k.val := by
          change 0 + t.1.val + (k.val - t.1.val) = k.val
          have := ht.2
          omega
        rw [← hsum]
        exact ((xHom_parameter K V J d _).mul (H (t.2.1, t.1))).mul
          (H (t.2.2, complementDegree d k t.1))
      · exact Submodule.zero_mem _
  · exact H o

private theorem stage_bound (T : MultiCircuit K (Vars V J d) (Slots J d))
    (H : ∀ o, (T.eval o).totalDegree ≤ sliceBound o.2.val)
    (k : Fin (d + 1)) (hk : 0 < k.val) (o : Slots J d) :
    ((stepTable K V J d T k).eval o).totalDegree ≤ sliceBound o.2.val := by
  rw [stepTable_eval]
  split
  · rename_i ho
    rw [ho]
    split
    · rename_i h1
      simp only [h1, sliceBound, one_ne_zero, ite_false]
      apply totalDegree_finsetSum_le
      intro x _
      exact (totalDegree_mul _ _).trans (by simp)
    · apply totalDegree_finsetSum_le
      intro t _
      split
      · rename_i ht
        have hb : 0 < (complementDegree d k t.1).val := by
          change 0 < k.val - t.1.val
          exact Nat.sub_pos_of_lt ht.2
        have hsum : t.1.val + (complementDegree d k t.1).val = k.val := by
          change t.1.val + (k.val - t.1.val) = k.val
          exact Nat.add_sub_of_le ht.2.le
        have h1 := H (t.2.1, t.1)
        have h2 := H (t.2.2, complementDegree d k t.1)
        simp only [sliceBound, (Nat.ne_of_gt ht.1), (Nat.ne_of_gt hb),
          ite_false] at h1 h2
        simp only [sliceBound, (Nat.ne_of_gt hk), ite_false]
        calc
          _ ≤ (X (productVar V J d k o.1 t) * T.eval (t.2.1, t.1)).totalDegree +
              (T.eval (t.2.2, complementDegree d k t.1)).totalDegree := totalDegree_mul _ _
          _ ≤ 1 + (3*t.1.val-1) + (3*(complementDegree d k t.1).val-1) := by
            have hx := totalDegree_mul
              (X (productVar V J d k o.1 t) : MvPolynomial (Vars V J d) K)
              (T.eval (t.2.1, t.1))
            rw [totalDegree_X] at hx
            omega
          _ ≤ 3*k.val-1 := by
            have ha : 0 < t.1.val := ht.1
            omega
      · simp
  · exact H o

theorem table_hom (n : ℕ) (o : Slots J d) :
    ((table K V J d n).eval o).IsWeightedHomogeneous
      (inputWeight V J d) o.2.val := by
  induction n generalizing o with
  | zero => exact initial_hom K V J d o
  | succ n ih =>
      rw [table]
      split
      · exact stage_hom K V J d _ ih _ o
      · exact ih o

theorem table_bound (n : ℕ) (o : Slots J d) :
    ((table K V J d n).eval o).totalDegree ≤ sliceBound o.2.val := by
  induction n generalizing o with
  | zero => exact initial_bound K V J d o
  | succ n ih =>
      rw [table]
      split
      · exact stage_bound K V J d _ ih _ (by simp) o
      · exact ih o

/-- The x-degree never exceeds the prescribed degree d. -/
theorem circuit_inputDegree (i : J) :
    ((circuit K V J d i).eval).weightedTotalDegree (inputWeight V J d) ≤ d := by
  unfold weightedTotalDegree
  apply Finset.sup_le
  intro a ha
  rw [mem_support_iff] at ha
  rw [circuit_eval, coeff_sum] at ha
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [table_hom K V J d d (i, k) hk]
  exact Nat.le_of_lt_succ k.isLt

/-- The combined degree in parameters and input variables is at most 3d+1,
also covering the degenerate constant-only case d=0. -/
theorem circuit_totalDegree (i : J) :
    ((circuit K V J d i).eval).totalDegree ≤ 3*d+1 := by
  rw [circuit_eval]
  apply totalDegree_finsetSum_le
  intro k _
  have h := table_bound K V J d d (i, k)
  have hk := Nat.le_of_lt_succ k.isLt
  exact h.trans (by unfold sliceBound; split <;> omega)

/-- The parameter degree of a single slot is one at degree zero and
2k-1 at every positive input degree k. -/
def parameterSliceDegree (k : ℕ) : ℕ := if k = 0 then 1 else 2*k-1

omit [Fintype V] [Fintype J] in
private theorem paramHom_input (x : V) :
    (X (.inl x) : MvPolynomial (Vars V J d) K).IsWeightedHomogeneous
      (parameterWeight V J d) 0 := isWeightedHomogeneous_X K _ _

omit [Fintype V] [Fintype J] in
private theorem paramHom_parameter (p : Parameters V J d) :
    (X (.inr p) : MvPolynomial (Vars V J d) K).IsWeightedHomogeneous
      (parameterWeight V J d) 1 := isWeightedHomogeneous_X K _ _

omit [Fintype V] [Fintype J] in
private theorem initial_paramHom (o : Slots J d) :
    ((initialTable K V J d).eval o).IsWeightedHomogeneous
      (parameterWeight V J d) (parameterSliceDegree o.2.val) := by
  rw [initialTable_eval]
  split
  · rename_i h
    rw [h]
    exact paramHom_parameter K V J d _
  · exact isWeightedHomogeneous_zero _ _ _

private theorem stage_paramHom (T : MultiCircuit K (Vars V J d) (Slots J d))
    (H : ∀ o, (T.eval o).IsWeightedHomogeneous (parameterWeight V J d)
      (parameterSliceDegree o.2.val))
    (k : Fin (d+1)) (o : Slots J d) :
    ((stepTable K V J d T k).eval o).IsWeightedHomogeneous
      (parameterWeight V J d) (parameterSliceDegree o.2.val) := by
  rw [stepTable_eval]
  split
  · rename_i ho
    rw [ho]
    split
    · rename_i hk
      simp only [hk, parameterSliceDegree, one_ne_zero, ite_false]
      apply (weightedHomogeneousSubmodule K (parameterWeight V J d) 1).sum_mem
      intro x _
      exact (paramHom_parameter K V J d _).mul (paramHom_input K V J d x)
    · apply (weightedHomogeneousSubmodule K (parameterWeight V J d)
        (parameterSliceDegree k.val)).sum_mem
      intro t _
      split
      · rename_i ht
        have ha : 0 < t.1.val := ht.1
        have hb : 0 < (complementDegree d k t.1).val := by
          change 0 < k.val - t.1.val
          exact Nat.sub_pos_of_lt ht.2
        have hk : 0 < k.val := ha.trans ht.2
        have hsum : t.1.val + (complementDegree d k t.1).val = k.val := by
          change t.1.val + (k.val - t.1.val) = k.val
          exact Nat.add_sub_of_le ht.2.le
        have hdeg : 1 + parameterSliceDegree t.1.val +
            parameterSliceDegree (complementDegree d k t.1).val = parameterSliceDegree k.val := by
          simp only [parameterSliceDegree, (Nat.ne_of_gt ha), (Nat.ne_of_gt hb),
            (Nat.ne_of_gt hk), ite_false]
          omega
        rw [← hdeg]
        exact ((paramHom_parameter K V J d _).mul (H (t.2.1, t.1))).mul
          (H (t.2.2, complementDegree d k t.1))
      · exact Submodule.zero_mem _
  · exact H o

theorem table_paramHom (n : ℕ) (o : Slots J d) :
    ((table K V J d n).eval o).IsWeightedHomogeneous
      (parameterWeight V J d) (parameterSliceDegree o.2.val) := by
  induction n generalizing o with
  | zero => exact initial_paramHom K V J d o
  | succ n ih =>
      rw [table]
      split
      · exact stage_paramHom K V J d _ ih _ o
      · exact ih o

/-- The auxiliary-parameter degree is at most max(1,2d-1). -/
theorem circuit_parameterDegree (i : J) :
    ((circuit K V J d i).eval).weightedTotalDegree (parameterWeight V J d) ≤ max 1 (2*d-1) := by
  unfold weightedTotalDegree
  apply Finset.sup_le
  intro a ha
  rw [mem_support_iff] at ha
  rw [circuit_eval, coeff_sum] at ha
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [table_paramHom K V J d d (i, k) hk]
  have h := Nat.le_of_lt_succ k.isLt
  unfold parameterSliceDegree
  split <;> omega

end TruthMines.Core.Complexity.DivisionFree.Universal

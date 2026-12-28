module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Construction
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Degree bounds for the universal circuit

Every table output is homogeneous in the original variables, while a
positive slice of degree k has total degree at most 3k-1 including the
coefficient parameters. In particular the universal graph does not smuggle
exponential syntactic degree into those parameters.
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

private theorem xHom_input (x : V) :
    (X (.inl x) : MvPolynomial (Vars V J d) K).IsWeightedHomogeneous
      (inputWeight V J d) 1 := isWeightedHomogeneous_X _ _

private theorem xHom_parameter (p : Parameters V J d) :
    (X (.inr p) : MvPolynomial (Vars V J d) K).IsWeightedHomogeneous
      (inputWeight V J d) 0 := isWeightedHomogeneous_X _ _

private theorem initial_hom (o : Slots J d) :
    ((initialTable K V J d).eval o).IsWeightedHomogeneous
      (inputWeight V J d) o.2.val := by
  rw [initialTable_eval]
  split
  · rename_i h
    rw [h]
    exact xHom_parameter K V J d _
  · exact isWeightedHomogeneous_zero _ _ _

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
      change (∑ x : V, X (linearVar V J d o.1 x) * X (.inl x)) ∈
        weightedHomogeneousSubmodule K (inputWeight V J d) 1
      apply Submodule.sum_mem
      intro x _
      exact (xHom_parameter K V J d _).mul (xHom_input K V J d x)
    · change (∑ t : Terms J d, _) ∈ weightedHomogeneousSubmodule K (inputWeight V J d) k.val
      apply Submodule.sum_mem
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
      simp only [h1, sliceBound, one_ne_zero, if_false]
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
          if_false] at h1 h2
        simp only [sliceBound, (Nat.ne_of_gt hk), if_false]
        calc
          _ ≤ (X (productVar V J d k o.1 t) * T.eval (t.2.1, t.1)).totalDegree +
              (T.eval (t.2.2, complementDegree d k t.1)).totalDegree := totalDegree_mul _ _
          _ ≤ 1 + (3*t.1.val-1) + (3*(complementDegree d k t.1).val-1) := by
            have hx := totalDegree_mul
              (X (productVar V J d k o.1 t) : MvPolynomial (Vars V J d) K)
              (T.eval (t.2.1, t.1))
            rw [totalDegree_X] at hx
            omega
          _ ≤ 3*k.val-1 := by omega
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

/-- The auxiliary-parameter degree is at most the combined total degree. -/
theorem circuit_parameterDegree (i : J) :
    ((circuit K V J d i).eval).weightedTotalDegree (parameterWeight V J d) ≤ 3*d+1 := by
  unfold weightedTotalDegree
  apply Finset.sup_le
  intro a ha
  have hd := le_totalDegree ha
  have h : Finsupp.weight (parameterWeight V J d) a ≤ a.degree := by
    rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum]
    apply Finset.sum_le_sum
    intro x _
    cases x <;> simp [parameterWeight]
  exact h.trans (hd.trans (circuit_totalDegree K V J d i))

end TruthMines.Core.Complexity.DivisionFree.Universal

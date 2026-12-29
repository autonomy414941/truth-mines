module

public import TruthMines.Results.SphericalPoints.Box
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Nonvanishing of the homogeneous resultant

A degree drop in one affine polynomial is harmless because the two
forms cannot both vanish at the point at infinity.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {K : Type*} [Field K] {f g : K[X]} {m n : ℕ}

lemma coprime_of_no_root [IsAlgClosed K] (h : ∀ t, eval t f = 0 → eval t g = 0 → False) :
    IsCoprime f g := by
  apply IsRelPrime.isCoprime
  rintro p ⟨a,rfl⟩ ⟨b,rfl⟩
  apply isUnit_iff_degree_eq_zero.mpr
  by_contra hp
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hp
  change eval t p = 0 at ht
  exact h t (by rw [eval_mul, ht, zero_mul]) (by rw [eval_mul, ht, zero_mul])

private lemma extend_left (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (ht : g.coeff n ≠ 0) (hc : IsCoprime f g) : resultant f g m n ≠ 0 := by
  have he := natDegree_eq_of_le_of_coeff_ne_zero hg ht
  induction m, hf using Nat.le_induction with
  | base =>
    rw [← he]
    exact resultant_ne_zero _ _ hc
  | succ k h ih =>
    rw [resultant_succ_left_deg _ _ _ _ h]
    exact mul_ne_zero (mul_ne_zero (by simp) ht) ih

theorem homogeneous_resultant [IsAlgClosed K] (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (ht : f.coeff m = 0 → g.coeff n = 0 → False)
    (h : ∀ t, eval t f = 0 → eval t g = 0 → False) :
    resultant f g m n ≠ 0 := by
  have hc := coprime_of_no_root h
  by_cases hn : f.coeff m = 0
  · exact extend_left hf hg (ht hn) hc
  rw [resultant_comm]
  exact mul_ne_zero (by simp) (extend_left hg hf hn hc.symm)

end SphericalPoints

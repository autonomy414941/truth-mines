/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.Statement
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Compound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Ring

/-!
# Two-cut determinant minors

The common pair of subsets in the two complementary minors is
retained throughout. Opposite Jacobi signs cancel, before summing
over the aggregate-neutral tuples of multiple fermion flavors.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix Polynomial
open scoped BigOperators Matrix
open TruthMines.Core.NumberTheory.Transcendence
open Set (powersetCard)

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem det_coeff_compound (M : Matrix ι ι R) (k : ℕ) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff k =
      ∑ I : Set.powersetCard ι k, M.compound k I I := by
  classical
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  refine Finset.sum_bij (fun s hs ↦ (⟨s, (Finset.mem_powersetCard.mp hs).2⟩ :
      Set.powersetCard ι k)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ h
    exact congrArg Subtype.val h
  · intro I _
    refine ⟨I.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.property⟩, ?_⟩
    exact Subtype.ext rfl
  · intro s hs
    let I : Set.powersetCard ι k := ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
    change (M.submatrix (Subtype.val : s → ι) Subtype.val).det = M.compound k I I
    rw [Matrix.compound_apply, ← Matrix.det_submatrix_equiv_self (enumSubEquiv I)
      (M.submatrix (Subtype.val : s → ι) Subtype.val)]
    rfl

/-- Expansion of the determinant of one plus a matrix over the genuine
principal minors of every size. -/
theorem det_one_add_compound_sum (M : Matrix ι ι R) :
    (1 + M).det =
      ∑ k : Fin (Fintype.card ι + 1), ∑ I : Set.powersetCard ι k.val, M.compound k.val I I := by
  classical
  let p : R[X] := (1 + (X : R[X]) • M.map C).det
  have hdeg : p.natDegree ≤ Fintype.card ι := by
    simpa [p, add_comm] using
      (Polynomial.natDegree_det_X_add_C_le M (1 : Matrix ι ι R))
  have hp : p.eval 1 = (1 + M).det := by
    change (Polynomial.evalRingHom 1) (1 + (X : R[X]) • M.map C).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, h]
  rw [← hp]
  have heval : p.eval 1 = ∑ k ∈ Finset.range (Fintype.card ι + 1), p.coeff k := by
    calc
      p.eval 1 = (∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.monomial k (p.coeff k)).eval 1 := by
          exact congrArg (Polynomial.eval 1) p.as_sum_range
      _ = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k := by simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one]
      _ = _ := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) ?_
        intro k _ hk
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hk; omega)
  rw [heval, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact det_coeff_compound M k.val

/-- The algebraic two-cut sum. For the reflected block use the
conjugate transpose of the positive-half matrix and conjugated lower
crossing coefficients. -/
def twoCutMinorSum (A B : Matrix ι ι R) (c d : ι → R) : R :=
  ∑ k : Fin (Fintype.card ι + 1),
    ∑ I : Set.powersetCard ι k.val, ∑ J : Set.powersetCard ι k.val,
      (∏ i ∈ I.val, c i) * (∏ j ∈ J.val, d j) *
      A.compound (Fintype.card ι - k.val)
        (Set.powersetCard.compl (Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)) I)
        (Set.powersetCard.compl (Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)) J) *
      B.compound (Fintype.card ι - k.val)
        (Set.powersetCard.compl (Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)) J)
        (Set.powersetCard.compl (Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)) I)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

import TruthMines.PartitionSubrank.Ordered
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Require the shared input vectors to be independent too, by working
where a chosen coordinate minor is nonzero. -/

open Finset MvPolynomial
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.PartitionSubrank
noncomputable section

variable {n r : ℕ} {ι ο K : Type} [Field K] [Fintype ι]

theorem minor (K : Type) [Field K] (hr : r ≤ Fintype.card ι) :
    ∃ Q : MvPolynomial (Fin r × ι) K, Q ≠ 0 ∧
      ∀ b, eval b Q ≠ 0 → LinearIndependent K (Function.curry b) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := ι) (by simpa using hr)
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × ι) K) :=
    Matrix.of fun i j => X (i,e j)
  refine ⟨M.det,?_,fun b hb => ?_⟩
  · let b (p : Fin r × ι) : K := if e p.1 = p.2 then 1 else 0
    have he : (eval b).mapMatrix M = 1 := by
      ext i j
      change eval b (X (i,e j)) = _
      simp [b,Matrix.one_apply]
    intro hz
    have h := congrArg (eval b) hz
    rw [RingHom.map_det,he,Matrix.det_one,map_zero] at h
    exact one_ne_zero h
  · rw [RingHom.map_det] at hb
    refine LinearIndependent.of_comp (LinearMap.funLeft K K e) ?_
    have he : (LinearMap.funLeft K K e) ∘ (Function.curry b) =
        fun i => (eval b).mapMatrix M i := by
      funext i j
      change b (i,e j) = eval b (X (i,e j))
      exact (eval_X _).symm
    rw [he]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hb

/-- On one independent r-tuple of vectors, the values on all increasing
n-tuples are linearly independent. For alternating maps this says the
induced map on the n-th exterior power of their span is injective. -/
def OrderedComplete (T : Tensor n ι ο K) (r : ℕ) : Prop :=
  ∃ y : Fin r → ι → K, LinearIndependent K y ∧
    LinearIndependent K (fun j : Words n r =>
      contract T (fun i => y (j.val.orderEmbOfFin j.property i)))

theorem ordered_bound [Infinite K] (hn : 0 < n) (hr : r ≤ Fintype.card ι)
    (T : Tensor n ι ο K) (h : ¬ OrderedComplete T r) :
    rank T + 2^n ≤ (r + n).choose n := by
  obtain ⟨Q,hQ,hb⟩ := minor K hr
  obtain ⟨u,hu⟩ := (ordered n r).deficiency hn T Q hQ
    (fun b h' h'' => h ⟨Function.curry b,hb b h',h''⟩)
  exact (Nat.add_le_add_right hu _).trans (ordered_count u)

end
end TruthMines.PartitionSubrank

/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.List.OfFn

/-!
# Determinant of the identity minus an ordered cyclic block operator

The final block wraps back to the initial coordinate. Eliminating the
last block by the exact Schur determinant identity combines the final
two coefficients in their original order. This is the finite-dimensional
identity used after splitting the cyclic field extension, including
noncommuting block coefficients.
-/

@[expose] public section
noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The weighted cyclic shift, with the final coordinate returning to zero. -/
def cyclicBlock {d : ℕ} (A : Fin (d+1) → Matrix ι ι R) :
    Matrix (Fin (d+1) × ι) (Fin (d+1) × ι) R :=
  fun i j => Fin.lastCases
    (if j.1=0 then A (Fin.last d) i.2 j.2 else 0)
    (fun k => if j.1=k.succ then A k.castSucc i.2 j.2 else 0) i.1

omit [DecidableEq ι] in
/-- The concrete row action of the cyclic block matrix. -/
theorem cyclicBlock_mulVec {d : ℕ} (A : Fin (d+1) → Matrix ι ι R)
    (x : Fin (d+1) × ι → R) (i : Fin (d+1)) (j : ι) :
    (cyclicBlock A).mulVec x (i,j) =
      (A i).mulVec (fun k => x (Fin.lastCases 0 Fin.succ i,k)) j := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp only [cyclicBlock,Fin.lastCases_last]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk h
      simp [h]
    · simp
  · simp only [cyclicBlock,Fin.lastCases_castSucc]
    rw [Finset.sum_eq_single l.succ]
    · simp
    · intro k hk h
      simp [h]
    · simp

private def splitLast (d : ℕ) : (Fin (d+1) × ι ⊕ ι) ≃ Fin (d+2) × ι where
  toFun := Sum.elim (fun x => (x.1.castSucc,x.2)) (fun a => (Fin.last (d+1),a))
  invFun x := Fin.lastCases (Sum.inr x.2) (fun i => Sum.inl (i,x.2)) x.1
  left_inv := by intro x; cases x <;> simp
  right_inv := by
    rintro ⟨i,a⟩
    exact Fin.lastCases (by simp) (fun j => by simp) i

private def combineLast {d : ℕ} (A : Fin (d+2) → Matrix ι ι R) :
    Fin (d+1) → Matrix ι ι R :=
  Fin.lastCases (A (Fin.last d).castSucc * A (Fin.last (d+1)))
    (fun i => A i.castSucc.castSucc)

private def truncateLast {d : ℕ} (A : Fin (d+2) → Matrix ι ι R) :
    Fin (d+1) → Matrix ι ι R :=
  Fin.lastCases 0 (fun i => A i.castSucc.castSucc)

private def blockB {d : ℕ} (A : Fin (d+2) → Matrix ι ι R) :
    Matrix (Fin (d+1) × ι) ι R :=
  fun i j => if i.1=Fin.last d then -A (Fin.last d).castSucc i.2 j else 0

private def blockC {d : ℕ} (A : Fin (d+2) → Matrix ι ι R) :
    Matrix ι (Fin (d+1) × ι) R :=
  fun i j => if j.1=0 then -A (Fin.last (d+1)) i j.2 else 0

omit [Fintype ι] in
private theorem reindex_cyclicBlock_sub {d : ℕ} (A : Fin (d+2) → Matrix ι ι R) :
    ((1 - cyclicBlock A).submatrix (splitLast d) (splitLast d)) =
      fromBlocks (1-cyclicBlock (truncateLast A)) (blockB A) (blockC A) 1 := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      obtain ⟨k,a⟩ := i
      obtain ⟨l,b⟩ := j
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [splitLast,cyclicBlock,truncateLast,Matrix.one_apply,Fin.castSucc_inj,
          show (Fin.last d).succ = Fin.last (d+1) by simp]
      · simp [splitLast,cyclicBlock,truncateLast,Matrix.one_apply,Fin.castSucc_inj,
          Fin.succ_castSucc,-Fin.castSucc_succ]
    | inr b =>
      obtain ⟨k,a⟩ := i
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [splitLast,cyclicBlock,blockB]
      · simp [splitLast,cyclicBlock,blockB,Fin.castSucc_ne_last,eq_comm (a := Fin.last (d+1))]
  | inr a =>
    cases j with
    | inl j =>
      simp [splitLast,cyclicBlock,blockC,Ne.symm (Fin.castSucc_ne_last j.1)]
      split_ifs <;> simp
    | inr b =>
      have hlast : (Fin.last (d+1)) ≠ 0 := by
        intro h
        have he := congrArg Fin.val h
        simp at he
      simp [splitLast,cyclicBlock,Matrix.one_apply,hlast]

private theorem combineLast_schur {d : ℕ} (A : Fin (d+2) → Matrix ι ι R) :
    1 - cyclicBlock (truncateLast A) - blockB A * blockC A =
      1 - cyclicBlock (combineLast A) := by
  ext i j
  obtain ⟨k,a⟩ := i
  obtain ⟨l,b⟩ := j
  refine Fin.lastCases ?_ (fun k => ?_) k
  · by_cases hl : l=0
    · subst l
      simp [cyclicBlock,truncateLast,combineLast,blockB,blockC,Matrix.mul_apply,
        Matrix.sub_apply]
    · simp [cyclicBlock,truncateLast,combineLast,blockB,blockC,hl,Matrix.mul_apply]
  · simp [cyclicBlock,truncateLast,combineLast,blockB,blockC,Matrix.mul_apply]

private theorem combineLast_prod {d : ℕ} (A : Fin (d+2) → Matrix ι ι R) :
    (List.ofFn (combineLast A)).prod = (List.ofFn A).prod := by
  rw [List.ofFn_succ',List.prod_concat,List.ofFn_succ',List.prod_concat,
    List.ofFn_succ',List.prod_concat]
  simp only [combineLast,Fin.lastCases_castSucc,Fin.lastCases_last,mul_assoc]

/-- The determinant of identity minus the weighted cyclic shift is the
determinant of identity minus the ordered product of its blocks. -/
theorem det_one_sub_cyclicBlock : ∀ (d : ℕ) (A : Fin (d+1) → Matrix ι ι R),
    (1 - cyclicBlock A).det = (1 - (List.ofFn A).prod).det := by
  intro d
  induction d with
  | zero =>
    intro A
    let e : ι ≃ Fin 1 × ι := (Equiv.uniqueProd ι (Fin 1)).symm
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp [cyclicBlock,e,Equiv.uniqueProd,Matrix.one_apply,List.ofFn_succ]
    rfl
  | succ d ih =>
    intro A
    rw [← Matrix.det_submatrix_equiv_self (splitLast d),reindex_cyclicBlock_sub,
      Matrix.det_fromBlocks_one₂₂,combineLast_schur,ih,combineLast_prod]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

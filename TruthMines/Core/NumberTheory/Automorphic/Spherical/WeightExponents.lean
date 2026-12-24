/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalModel

/-!
# Nonnegative successive gaps and the central integer exponent
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def jumpCartanWeight (i : Fin n) : AscendingWeight (n+1) :=
  ⟨fun j => if i.val < j.val then 1 else 0,fun j k h => by
    by_cases hj : i.val < j.val
    · have hk : i.val < k.val := hj.trans_le h
      simp [hj,hk]
    · by_cases hk : i.val < k.val <;> simp [hj,hk]⟩

theorem jumpCartanWeight_eq_tail (i : Fin n) :
    jumpCartanWeight i = minusculeTail (n := n+1) (n-i.val) := by
  apply Subtype.ext
  funext j
  change (if i.val < j.val then (1:ℤ) else 0) =
    if (n+1)-(n-i.val) ≤ j.val then 1 else 0
  have h : (n+1)-(n-i.val) = i.val+1 := by have := i.isLt; omega
  rw [h]
  rfl

def weightOfExponents (exps : Fin n → ℕ) (central : ℤ) : AscendingWeight (n+1) :=
  ⟨fun i => central + ∑ j, if j.val < i.val then (exps j : ℤ) else 0, fun i k hik => by
    apply add_le_add (le_refl central)
    apply Finset.sum_le_sum
    intro j _
    by_cases hi : j.val < i.val
    · have hk : j.val < k.val := hi.trans_le hik
      simp [hi,hk]
    · by_cases hk : j.val < k.val <;> simp [hi,hk]⟩

def ascendingGaps (ell : AscendingWeight (n+1)) (i : Fin n) : ℕ :=
  (ell.val i.succ - ell.val i.castSucc).toNat

@[simp] theorem weightOfExponents_zeroIndex (exps : Fin n → ℕ) (central : ℤ) :
    (weightOfExponents exps central).val 0 = central := by
  simp [weightOfExponents]

private theorem adjacent_jump_sum (exps : Fin n → ℕ) (i : Fin n) :
    (∑ j : Fin n, if j.val < i.succ.val then (exps j : ℤ) else 0) =
      (∑ j : Fin n, if j.val < i.castSucc.val then (exps j : ℤ) else 0) + (exps i : ℤ) := by
  calc
    _ = ∑ j : Fin n, ((if j.val < i.castSucc.val then (exps j : ℤ) else 0) +
        (if j = i then (exps i : ℤ) else 0)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst j
        simp
      · have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
        change (if j.val < i.val+1 then (exps j : ℤ) else 0) =
          ((if j.val < i.val then (exps j : ℤ) else 0) + (if j = i then (exps i : ℤ) else 0))
        have he : j.val < i.val+1 ↔ j.val < i.val := by omega
        simp [he,hj]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem weightOfExponents_succ (exps : Fin n → ℕ) (central : ℤ) (i : Fin n) :
    (weightOfExponents exps central).val i.succ =
      (weightOfExponents exps central).val i.castSucc + (exps i : ℤ) := by
  change central + (∑ j : Fin n, if j.val < i.succ.val then (exps j : ℤ) else 0) =
    central + (∑ j : Fin n, if j.val < i.castSucc.val then (exps j : ℤ) else 0) + (exps i : ℤ)
  rw [adjacent_jump_sum,add_assoc]

@[simp] theorem ascendingGaps_weightOfExponents (exps : Fin n → ℕ) (central : ℤ) :
    ascendingGaps (weightOfExponents exps central) = exps := by
  funext i
  unfold ascendingGaps
  rw [weightOfExponents_succ]
  omega

@[simp] theorem weightOfExponents_ascendingGaps (ell : AscendingWeight (n+1)) :
    weightOfExponents (ascendingGaps ell) (ell.val 0) = ell := by
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => exact weightOfExponents_zeroIndex _ _
  | succ j ih =>
    rw [weightOfExponents_succ,ih]
    have he : 0 ≤ ell.val j.succ - ell.val j.castSucc :=
      sub_nonneg.mpr (ell.property Fin.castSucc_lt_succ.le)
    rw [ascendingGaps,Int.toNat_of_nonneg he]
    omega

def weightExponentEquiv (n : ℕ) :
    ((Fin n → ℕ) × ℤ) ≃ AscendingWeight (n+1) where
  toFun a := weightOfExponents a.1 a.2
  invFun ell := (ascendingGaps ell,ell.val 0)
  left_inv a := Prod.ext (ascendingGaps_weightOfExponents a.1 a.2)
    (weightOfExponents_zeroIndex a.1 a.2)
  right_inv := weightOfExponents_ascendingGaps

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical

/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Interval.Finset.Fin

/-! Field-independent reversed row coordinates for the real and finite flag calculations. -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

variable {n k : ℕ}

/-- The reversed first rows of a finite coordinate set. -/
def revPrefix (n k:ℕ):Finset (Fin n):=Finset.univ.filter fun i=>i.rev.val<k

/-- Enumerate the reversed prefix in descending row order. -/
def revPrefixEquiv (h:k≤n):Fin k ≃ ↥(revPrefix n k) where
  toFun i:=⟨(i.castLE h).rev,by
    simp only [revPrefix,Finset.mem_filter,Finset.mem_univ,true_and,Fin.rev_rev];exact i.isLt⟩
  invFun i:=⟨i.val.rev.val,by simpa [revPrefix] using i.prop⟩
  left_inv i:=by ext;simp
  right_inv i:=by
    apply Subtype.ext
    change (⟨i.val.rev.val,_⟩:Fin n).rev=i.val
    exact Fin.rev_rev _

/-- A reversed prefix consists of the final rows in the ordinary order. -/
theorem mem_revPrefix_iff_tail (h : k ≤ n) (i : Fin n) :
    i ∈ revPrefix n k ↔ n-k ≤ i.val := by
  simp only [revPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
  have hi := i.isLt
  omega

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

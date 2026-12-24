module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite residue-class sums

The finite-residue enumeration identity is shared by arithmetic and periodic-chain
arguments. Its original public qualified name is retained when moving the proof
out of the many-body package; this module has only lightweight algebra imports.
-/

@[expose] public section

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

variable {m : ℕ} [NeZero m]

theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ZMod m → M) :
    (∑ x, f x) = ∑ j ∈ Finset.range m, f (j : ZMod m) := by
  calc
    _ = ∑ j : Fin m, f (j.val : ZMod m) := by
      symm
      have hn (j : Fin m) : (ZMod.finEquiv m).toEquiv j = (j.val : ZMod m) := by
        have hv : ((ZMod.finEquiv m).toEquiv j).val = j.val := by
          cases m with
          | zero => exact Fin.elim0 j
          | succ m => rfl
        exact (ZMod.natCast_zmod_val ((ZMod.finEquiv m).toEquiv j)).symm.trans
          (congrArg (fun x : ℕ => (x : ZMod m)) hv)
      simpa only [hn] using Equiv.sum_comp (ZMod.finEquiv m).toEquiv f
    _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j : ZMod m)) m

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

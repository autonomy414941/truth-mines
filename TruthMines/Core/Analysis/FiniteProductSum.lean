/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin

/-! # Absolute sums of finite products of summable families -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Analysis

open Finset

variable {k : Type*} [NormedCommRing k] [CompleteSpace k]

private theorem summable_norm_prod_and_tsum_fin {n : ℕ} {β : Type*} (f : Fin n → β → k)
    (h : ∀ i, Summable fun m => ‖f i m‖) :
    (Summable fun a : Fin n → β => ‖∏ i, f i (a i)‖) ∧
      (∑' a : Fin n → β, ∏ i, f i (a i)) = ∏ i, ∑' m, f i m := by
  induction n with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · rw [tsum_fintype]
      simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => β)
    obtain ⟨hs, ht⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    have hp (a : β × (Fin n → β)) :
        (∏ i, f i (e a i)) = f 0 a.1 * ∏ i : Fin n, f i.succ (a.2 i) := by
      rw [Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    constructor
    · apply e.summable_iff.mp
      convert (h 0).mul_norm hs using 1
      funext a
      exact congrArg norm (hp a)
    · rw [← e.tsum_eq (fun a : Fin (n + 1) → β => ∏ i, f i (a i)),
        Fin.prod_univ_succ, ← ht, tsum_mul_tsum_of_summable_norm (h 0) hs]
      exact tsum_congr hp


/-- Absolute Fubini for a finite product of arbitrary index families. -/
theorem summable_norm_prod_and_tsum {ι β : Type*} [Fintype ι] (f : ι → β → k)
    (h : ∀ i, Summable fun m => ‖f i m‖) :
    (Summable fun a : ι → β => ‖∏ i, f i (a i)‖) ∧
      (∑' a : ι → β, ∏ i, f i (a i)) = ∏ i, ∑' m, f i m := by
  classical
  let e := Fintype.equivFin ι
  let E := e.symm.arrowCongr (Equiv.refl β)
  have hp (a : Fin (Fintype.card ι) → β) :
      (∏ i : ι, f i (E a i)) = ∏ j, f (e.symm j) (a j) := by
    rw [← e.symm.prod_comp (fun i => f i (E a i))]
    apply Finset.prod_congr rfl
    intro j _
    simp [E, Equiv.arrowCongr]
  obtain ⟨hs, ht⟩ := summable_norm_prod_and_tsum_fin
    (fun j => f (e.symm j)) (fun j => h (e.symm j))
  constructor
  · apply E.summable_iff.mp
    exact hs.congr fun a => (congrArg norm (hp a)).symm
  · rw [← E.tsum_eq (fun a : ι → β => ∏ i, f i (a i))]
    calc
      _ = ∑' a : Fin (Fintype.card ι) → β, ∏ j, f (e.symm j) (a j) := tsum_congr hp
      _ = ∏ j, ∑' m, f (e.symm j) m := ht
      _ = _ := e.symm.prod_comp (fun i => ∑' m, f i m)

end TruthMines.Core.Analysis

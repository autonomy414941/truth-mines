/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveFlagGeneration

/-! # The hyperplane-power basis for relative projective space

Columns of the integral isomorphism are precisely repeated cap with
the positive universal quotient line after the native flat pullback. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open scoped BigOperators
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

namespace Flag
universe v w
variable {A : Type v} [AddCommGroup A] {P : ℕ → Type w} [∀ n, AddCommGroup (P n)]
  (F : ∀ n, A →+ P n) (I : ∀ n, P n →+ P (n+1)) (C : ∀ n, P n →+ P n)

theorem expansion_eq_sum_powers
    (hCF : ∀ n a, C (n+1) (F (n+1) a) = I n (F n a))
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x)) (n : ℕ) (a : Fin (n+1) → A) :
    expansion F I n a = ∑ j : Fin (n+1), (C n)^[n-j.val] (F n (a j)) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]; rfl
  | succ n ih =>
    change I n (expansion F I n (fun j ↦ a j.castSucc)) + F (n+1) (a (Fin.last _)) = _
    rw [ih,map_sum,Fin.sum_univ_castSucc (fun j : Fin (n+1+1) ↦ (C (n+1))^[n+1-j.val] (F (n+1) (a j)))]
    apply congrArg₂ (·+·)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff : n+1-(j.castSucc.val) = (n-j.val)+1 := by simp only [Fin.val_castSucc]; omega
      rw [hdiff,Function.iterate_succ_apply,hCF]
      have H : Function.Semiconj (I n) (C n) (C (n+1)) := fun x ↦ (hC n x).symm
      exact (H.iterate_right (n-j.val)) _
    · simp

end Flag

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

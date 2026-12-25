/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceChowFormula

/-! # The hyperplane-power basis for relative projective space

Columns of the integral isomorphism are precisely repeated cap with
the positive universal quotient line after the native flat pullback. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open scoped BigOperators
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace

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

namespace StandardFlag
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  [AlgebraicGeometry.IsNoetherian X] [IsSeparated s]

/-- The jth summand is formed by the actual positive hyperplane power
c₁(O(1))^(n-j) applied to the geometric pullback of a class in CH_(p-j)(X). -/
def hyperplanePower (n : ℕ) (p : ℤ) (j : Fin (n+1)) (a : Base k s (p-(j.val : ℤ))) :
    Group k s n p :=
  (cap k s n)^[n-j.val] (flat k s n (Pi.single (p-(j.val : ℤ)) a)) p

/-- Stacks 42.36.2, split in every integral dimension. No smoothness,
purity, algebraic closure, or characteristic assumption on the base. -/
theorem chowEquiv_eq_sum_hyperplanePowers (n : ℕ) (p : ℤ) (a : Coefficients k s n p) :
    chowEquiv k s n p a = ∑ j, hyperplanePower k s n p j (a j) := by
  let A (j : Fin (n+1)) : ∀ q, Base k s q := Pi.single (p-(j.val : ℤ)) (a j)
  have eq := Flag.expansion_eq_sum_powers (flat k s) (closed k s) (cap k s) (cap_flat k s) (cap_closed k s) n A
  have h := congrFun eq p
  rw [expansion_at,Finset.sum_apply] at h
  change gradedExpansion k s n p a = _
  simpa only [A,Pi.single_eq_same,hyperplanePower] using h

end StandardFlag
end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace

/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveBundleSectionMoments

/-! # Exceptional columns and restriction to the divisor

With the quotient convention, intersection with the positive hyperplane moves
each exceptional column one position to the left. Integration forgets every
column except the zeroth. These statements take place in the actual Chow
groups of the polarized projective bundle, including finite residue fields. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
variable {k : Type u} [Field k] {D Z : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian D] [_root_.AlgebraicGeometry.IsNoetherian Z]
  (n : ℕ) (g : D ⟶ Z) [IsProper g] [Flat g] (s : Z ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [IsSeparated s] {M : D.Modules} (hM : IsRankOneSchemeModule M)
  (hr : FibersOfPureDimension g n)
local notation "C" => Graded.cap (g ≫ s) hM
local notation "F" => Graded.pull g s (g ≫ s) rfl hr
local notation "P" => Graded.push g s (g ≫ s) rfl
local notation "S" => Graded.expansion g s (g ≫ s) rfl hr hM

/-- The Gysin self-intersection identity will supply the negative of
the left hand side. The sign here is positive: it is c₁(O(1)). -/
theorem cap_exceptional_columns (a : Fin n → Graded.Family s) :
    C (S (Fin.cons 0 a)) = S (Fin.snoc a 0) := by
  classical
  change C (∑ j : Fin (n+1), C^[n-j.val] (F ((Fin.cons (α := fun _ : Fin (n+1) ↦ Graded.Family s) 0 a) j))) =
    ∑ j : Fin (n+1), C^[n-j.val] (F ((Fin.snoc (α := fun _ : Fin (n+1) ↦ Graded.Family s) a 0) j))
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (f := fun j : Fin (n+1) ↦
    C^[n-j.val] (F ((Fin.snoc (α := fun _ : Fin (n+1) ↦ Graded.Family s) a 0) j)))]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,
    map_zero,Function.iterate_fixed (map_zero C),zero_add,add_zero,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : n-i.castSucc.val = n-i.succ.val+1 := by
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  rw [h,Function.iterate_succ_apply']

/-- Integration recovers the leading coefficient over ℤ, without inverting
a degree or choosing a section of the bundle. -/
theorem push_exceptional_columns (H : IsPolarizedBundle n k g s M)
    (a : Fin (n+1) → Graded.Family s) : P (S a) = a 0 := by
  classical
  change P (∑ j : Fin (n+1), C^[n-j.val] (F (a j))) = a 0
  rw [map_sum,Finset.sum_eq_single (0 : Fin (n+1))]
  · change Graded.integrate g s (g ≫ s) rfl hr hM (n-0) (a 0) = a 0
    simpa using projective_moment_normalization n k g s hM hr H n le_rfl (a 0)
  · intro j _ hj
    have h : 0 < j.val := Nat.pos_iff_ne_zero.mpr (fun e ↦ hj (Fin.ext e))
    change Graded.integrate g s (g ≫ s) rfl hr hM (n-j.val) (a j) = 0
    rw [projective_moment_normalization n k g s hM hr H _ (Nat.sub_le ..),
      ite_eq_right (by omega)]
  · simp

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

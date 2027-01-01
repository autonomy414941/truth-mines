/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernRelation

/-! # Degree of the Grothendieck Chern operators

Coefficient extraction in the genuine projective-bundle formula lowers
Chow dimension by the order of the Chern class on every integral degree.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.ChowChern
universe u
variable {K : Type u} [Field K] {P X : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian X]
  (π : P ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
  {M : P.Modules} {n : ℕ} (h : IsPolarizedBundle n K π s M)
local notation "hr" => polarized_pureDimension n K π s M h
local notation "hM" => h.rankOne n K π s M
local notation "F" => Graded.pull π s (π ≫ s) rfl hr
local notation "C" => Graded.cap (π ≫ s) hM

private theorem recoverAt (q : ℤ) (a : Graded.Family s) :
    bundleHom n K π s M hM hr q (fun i ↦ coefficients π s h a i (q-(i.val : ℤ))) =
      ((C)^[n+1] (F a)) q := by
  calc
    _ = Graded.expansion π s (π ≫ s) rfl hr hM (coefficients π s h a) q := by
      apply expansion_depends n K π s M hM hr
      intro j
      exact Pi.single_eq_same _ _
    _ = _ := congrFun (coefficients_spec π s h a) q

theorem coefficients_depend (j : Fin (n+1)) (q : ℤ) (a b : Graded.Family s)
    (H : a (q+j.val+1) = b (q+j.val+1)) :
    coefficients π s h a j q = coefficients π s h b j q := by
  let p := q+(j.val : ℤ)
  have hh : (C)^[n+1] (F a) p = (C)^[n+1] (F b) p := by
    apply Graded.cap_iterate_depends
    have e : p + ((n+1 : ℕ) : ℤ) = (q+j.val+1)+n := by dsimp [p]; omega
    rw [Graded.pull_apply _ _ _ _ hr _ _ e,Graded.pull_apply _ _ _ _ hr _ _ e,H]
  have h' := (bundleHom_bijective n K π s M hM hr h p).1
    ((recoverAt π s h p a).trans (hh.trans (recoverAt π s h p b).symm))
  have hh' := congrFun h' j
  change coefficients π s h a j (p-(j.val:ℤ)) = coefficients π s h b j (p-(j.val:ℤ)) at hh'
  rwa [show p-(j.val:ℤ)=q from by dsimp [p]; omega] at hh'

theorem positive_depends (j : Fin (n+1)) (q : ℤ) (a b : Graded.Family s)
    (H : a (q+j.val+1) = b (q+j.val+1)) :
    positive π s h j a q = positive π s h j b q :=
  congrArg (fun x ↦ ((-1 : ℤ)^j.val) • x) (coefficients_depend π s h j q a b H)

/-- The Chow operator c_(j+1) as an additive map on a single degree,
already defined modulo every rational equivalence. -/
def capPositive (j : Fin (n+1)) (p : ℤ) :
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) (p-(j.val:ℤ)-1) :=
  (Pi.evalAddMonoidHom _ _).comp ((positive π s h j).comp (Graded.single s p))

/-- The all-degree action is precisely the fixed-degree one. -/
theorem capPositive_evaluate (j : Fin (n+1)) (p : ℤ) (a : Graded.Family s) :
    capPositive π s h j p (a p) = positive π s h j a (p-(j.val:ℤ)-1) := by
  apply positive_depends
  have hp : p-(j.val:ℤ)-1+j.val+1=p := by omega
  rw [hp]
  exact Pi.single_eq_same _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.ChowChern

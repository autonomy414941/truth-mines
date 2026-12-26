/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalSplitting

/-! # Homogeneous columns of the integral blowup decomposition

In dimension p the exceptional coefficients are in CH_(p-i-1) of the
center. The leading projective column is *not* included. The proof uses
the genuine fiber-dimension shift in the projective bundle formula. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient ProjectiveSpace ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {B E Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian B]
  [_root_.AlgebraicGeometry.IsNoetherian E] [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (j : E ⟶ B) [IsClosedImmersion j] (h : LocallyRegularSequence j.ker 1)
  (t : B ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
  (n : ℕ) (g : E ⟶ Z) [IsProper g] [Flat g] (s : Z ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [IsSeparated s] (e : j ≫ t = g ≫ s)
local notation "M" => ((Scheme.Modules.pullback j).obj (ambientIdealModule j.ker))
variable (H : IsPolarizedBundle n k g s (M))
local notation "J" => exceptionalFamilyInjection j t n g s e H
local notation "R" => exceptionalFamilyRetraction j h t n g s e H

abbrev ExceptionalCoefficients (p : ℤ) :=
  (i : Fin n) → ChowGroup (.ofField s) (p-(i.succ.val : ℤ))

def exceptionalSingle (p : ℤ) : ExceptionalCoefficients n s p →+ (Fin n → Graded.Family s) where
  toFun a i := Graded.single s (p-(i.succ.val : ℤ)) (a i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

def exceptionalDegreeInjection (p : ℤ) : ExceptionalCoefficients n s p →+ ChowGroup (.ofField t) p :=
  (Pi.evalAddMonoidHom _ p).comp ((J).comp (exceptionalSingle n s p))

def exceptionalDegreeRetraction (p : ℤ) : ChowGroup (.ofField t) p →+ ExceptionalCoefficients n s p where
  toFun a i := R (Graded.single t p a) i (p-(i.succ.val : ℤ))
  map_zero' := by simp
  map_add' _ _ := by simp

private theorem exceptionalDepends (p : ℤ) (a b : Fin n → Graded.Family s)
    (h : ∀ i : Fin n, a i (p-(i.succ.val : ℤ)) = b i (p-(i.succ.val : ℤ))) :
    J a p = J b p := by
  apply congrArg (properChowPushOver j t (g ≫ s) e p)
  apply expansion_depends n k g s (M) (H.rankOne n k g s (M))
    (polarized_pureDimension n k g s (M) H) p (Fin.cons 0 a) (Fin.cons 0 b)
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simpa only [Fin.cons_succ] using h j

/-- In particular, no claim that an ungraded product is a graded direct
sum is needed: the column map sends an honest homogeneous class to a
family supported in this single target degree. -/
theorem exceptionalSingle_image (p : ℤ) (a : ExceptionalCoefficients n s p) :
    Graded.single t p (exceptionalDegreeInjection j t n g s e H p a) =
      J (exceptionalSingle n s p a) := by
  classical
  funext q
  by_cases hq : q=p
  · subst q; exact Pi.single_eq_same _ _
  · have hz : J (exceptionalSingle n s p a) q = (J) 0 q := by
      apply exceptionalDepends j t n g s e H
      intro i
      exact Pi.single_eq_of_ne (show q-(i.succ.val:ℤ) ≠ p-(i.succ.val:ℤ) by omega) _
    rw [map_zero] at hz
    exact (Pi.single_eq_of_ne hq _).trans hz.symm

theorem exceptionalDegree_recover (p : ℤ) (a : ExceptionalCoefficients n s p) :
    exceptionalDegreeRetraction j h t n g s e H p (exceptionalDegreeInjection j t n g s e H p a) = a := by
  funext i
  change R (Graded.single t p (exceptionalDegreeInjection j t n g s e H p a)) i _ = a i
  rw [exceptionalSingle_image,exceptionalFamily_recover]
  exact Pi.single_eq_same _ _

theorem exceptionalDegree_of_family (p : ℤ) (a : Fin n → Graded.Family s) :
    exceptionalDegreeInjection j t n g s e H p (fun i ↦ a i (p-(i.succ.val:ℤ))) = (J) a p :=
  exceptionalDepends j t n g s e H p _ _ (fun i ↦ Pi.single_eq_same _ _)

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

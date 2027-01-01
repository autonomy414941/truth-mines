/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundleChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernHomogeneous

/-! # Integral Chow Chern operators of an actual vector sheaf

These operate on the Chow groups of the base itself, not on a replacement
by a formal polynomial ring. Order zero is the identity, all orders above
the rank vanish, and for positive orders through the rank the projective
relation supplies the operator on every integer degree.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (E : X.Modules) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (d : ℕ) (h : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Integral Chow families on a finite-type scheme; no extra noetherian hypothesis. -/
abbrev fieldChowFamily (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] :=
  letI := noetherianOverField s
  Graded.Family s

/-- The homogeneous integral Chow group, with the finite-type hypothesis
supplying noetherianity as in the projective bundle formula. -/
abbrev fieldChow (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] (p : ℤ) :=
  letI := noetherianOverField s
  ChowGroup (.ofField s) p

def sheafFamilyPositive {n : ℕ} (he : HasLocalFrames E (n+1)) (j : Fin (n+1)) :
    fieldChowFamily s →+ fieldChowFamily s :=
  letI := noetherianOverField s
  let H := isPolarizedBundle E n he s
  letI : IsProper (projection E (n+1) he) := (H.proper_flat n K _ s _).1
  letI : Flat (projection E (n+1) he) := (H.proper_flat n K _ s _).2
  letI := noetherianOverField (projection E (n+1) he ≫ s)
  ChowChern.positive (projection E (n+1) he) s H j

/-- All Chern operators on the family of genuine integral Chow groups.
Order zero is the identity, including for a rank-zero sheaf. -/
def chowChernFamily (i : ℕ) : fieldChowFamily s →+ fieldChowFamily s :=
  match i,d,h with
  | 0,_,_ => AddMonoidHom.id _
  | _+1,0,_ => 0
  | j+1,n+1,he => if hj : j < n+1 then sheafFamilyPositive E s he ⟨j,hj⟩ else 0

@[simp] theorem chowChernFamily_zero : chowChernFamily E s d h 0 = AddMonoidHom.id _ := by
  cases d <;> rfl

theorem chowChernFamily_above_rank {i : ℕ} (hi : d < i) : chowChernFamily E s d h i = 0 := by
  cases i with
  | zero => omega
  | succ j =>
    cases d with
    | zero => rfl
    | succ n => simp only [chowChernFamily,dite_eq_right (show ¬ j < n+1 from by omega)]

@[simp] theorem chowChernFamily_succ {n : ℕ} (he : HasLocalFrames E (n+1)) (j : Fin (n+1)) :
    chowChernFamily E s (n+1) he (j.val+1) = sheafFamilyPositive E s he j := by
  simp only [chowChernFamily,dite_eq_left j.isLt]

/-- The operator on a single degree is evaluated without transporting a
map across arithmetic equalities in its definition. -/
def chowChern (i : ℕ) (p : ℤ) : fieldChow s p →+ fieldChow s (p-(i:ℤ)) :=
  letI := noetherianOverField s
  (Pi.evalAddMonoidHom _ _).comp ((chowChernFamily E s d h i).comp (Graded.single s p))

/-- The order-zero operation is the identity after the canonical equality
of integer degrees. -/
theorem chowChern_zero_apply (p : ℤ) (a : fieldChow s p) :
    chowChern E s d h 0 p a =
      cast (congrArg (fieldChow s) (show p = p - ((0 : ℕ) : ℤ) by simp)) a := by
  let := noetherianOverField s
  have H (q : ℤ) (e : p = q) :
      Graded.single s p a q = cast (congrArg (fieldChow s) e) a := by
    subst q
    exact Pi.single_eq_same p a
  simp [chowChern, Graded.single]
  exact H (p-0) (by omega)

theorem chowChern_above_rank {i : ℕ} (hi : d < i) (p : ℤ) : chowChern E s d h i p = 0 := by
  simp only [chowChern,chowChernFamily_above_rank E s d h hi,AddMonoidHom.zero_comp,AddMonoidHom.comp_zero]

theorem chowChern_evaluate (i : ℕ) (p : ℤ) (a : fieldChowFamily s) :
    chowChern E s d h i p (a p) = chowChernFamily E s d h i a (p-(i:ℤ)) := by
  let := noetherianOverField s
  cases i with
  | zero =>
    simp [chowChern,Graded.single]
    rw [show p-0=p from by omega]
    exact Pi.single_eq_same _ _
  | succ j =>
    by_cases hj : j+1 ≤ d
    · cases d with
      | zero => omega
      | succ n =>
        let H := isPolarizedBundle E n h s
        let : IsProper (projection E (n+1) h) := (H.proper_flat n K _ s _).1
        let : Flat (projection E (n+1) h) := (H.proper_flat n K _ s _).2
        let := noetherianOverField (projection E (n+1) h ≫ s)
        let z : Fin (n+1) := ⟨j,by omega⟩
        change chowChern E s (n+1) h (z.val+1) p _ = chowChernFamily E s (n+1) h (z.val+1) a (p-((z.val+1:ℕ):ℤ))
        simp only [chowChern,chowChernFamily_succ,AddMonoidHom.comp_apply,Pi.evalAddMonoidHom_apply]
        apply ChowChern.positive_depends (projection E (n+1) h) s H z
        change Pi.single p (a p) ((p-((z.val+1:ℕ):ℤ))+(z.val:ℤ)+1) = a _
        rw [show (p-((z.val+1:ℕ):ℤ))+(z.val:ℤ)+1=p from by omega]
        exact Pi.single_eq_same _ _
    · rw [chowChern_above_rank E s d h (by omega),chowChernFamily_above_rank E s d h (by omega)]
      rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative

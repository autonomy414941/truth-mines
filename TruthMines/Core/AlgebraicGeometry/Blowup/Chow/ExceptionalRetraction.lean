/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.CartierRestriction
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalColumns
public import TruthMines.Core.Geometry.EtaleMotives.ChowChernRelation

/-! # Recovery of exceptional coordinates by Cartier restriction

In a blowup the exceptional conormal is the positive hyperplane. Restricting
a class from the blowup to the divisor recovers every exceptional coefficient
by the projective bundle theorem over the center. The leading pushforward
coefficient is not part of the exceptional summand. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient ProjectiveSpace ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {B E Z : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian E]
  [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (j : E ⟶ B) [IsClosedImmersion j] (h : LocallyRegularSequence j.ker 1)
variable (t : B ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]

def restrictFamily (u : E ⟶ Spec (.of k)) [LocallyOfFiniteType u] (eu : j ≫ t = u) :
    Graded.Family t →+ Graded.Family u := by
  subst u
  exact { toFun := fun a p ↦ divisorRestriction j h t p (a (p+1))
          map_zero' := funext fun p ↦ map_zero _
          map_add' := fun a b ↦ funext fun p ↦ map_add _ _ _ }

theorem restrictFamily_push (u : E ⟶ Spec (.of k)) [LocallyOfFiniteType u] [IsSeparated u]
    (eu : j ≫ t = u) (a : Graded.Family u) :
    restrictFamily j h t u eu (Graded.push j t u eu a) =
      -Graded.cap u (immersionConormal_rankOne j h) a := by
  subst u
  funext p
  exact divisorRestriction_push j h t p (a (p+1))

/-- Insert the zero leading projective coefficient as an additive map. -/
def zeroCons (n : ℕ) (A : Type*) [AddCommGroup A] :
    (Fin n → A) →+ (Fin (n+1) → A) where
  toFun := Fin.cons 0
  map_zero' := by funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_add' a b := by funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Retain exactly the nonterminal projective coefficients. -/
def discardLast (n : ℕ) (A : Type*) [AddCommGroup A] :
    (Fin (n+1) → A) →+ (Fin n → A) where
  toFun a j := a j.castSucc
  map_zero' := rfl
  map_add' _ _ := rfl

variable (n : ℕ) (g : E ⟶ Z) [IsProper g] [Flat g] (s : Z ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [IsSeparated s] (e : j ≫ t = g ≫ s)
local notation "M" => ((Scheme.Modules.pullback j).obj (ambientIdealModule j.ker))
variable (H : IsPolarizedBundle n k g s (M))
local notation "S" => (ChowChern.expansionIso g s H)

/-- Send each nonleading projective column to the ambient by the divisor
pushforward. The leading column is reserved for the push to the center. -/
def exceptionalFamilyInjection : (Fin n → Graded.Family s) →+ Graded.Family t :=
  (Graded.push j t (g ≫ s) e).comp ((S).toAddMonoidHom.comp (zeroCons n _))

/-- Negative nonterminal projective coordinates of the genuine restriction. -/
def exceptionalFamilyRetraction : Graded.Family t →+ (Fin n → Graded.Family s) :=
  -((discardLast n _).comp ((S).symm.toAddMonoidHom.comp (restrictFamily j h t (g ≫ s) e)))

theorem exceptionalFamily_recover (a : Fin n → Graded.Family s) :
    exceptionalFamilyRetraction j h t n g s e H (exceptionalFamilyInjection j t n g s e H a) = a := by
  change -(discardLast n _ ((S).symm (restrictFamily j h t (g ≫ s) e
    (Graded.push j t (g ≫ s) e ((S) (Fin.cons 0 a)))))) = a
  rw [restrictFamily_push,map_neg,map_neg,neg_neg]
  have z : Graded.cap (g ≫ s) (immersionConormal_rankOne j h) ((S) (Fin.cons 0 a)) =
      (S) (Fin.snoc a 0) :=
    cap_exceptional_columns n g s (H.rankOne n k g s (M))
      (polarized_pureDimension n k g s (M) H) a
  rw [z,AddEquiv.symm_apply_apply]
  funext i
  exact Fin.snoc_castSucc a 0 i

/-- The terminal projective column is the actual flat pullback in the
quotient convention, without any choice of coordinates on the centre. -/
theorem terminalProjectiveColumn (y : Graded.Family s) :
    (S) (Fin.snoc (0 : Fin n → Graded.Family s) y) =
      Graded.pull g s (g ≫ s) rfl (polarized_pureDimension n k g s (M) H) y := by
  let C := Graded.cap (g ≫ s) (H.rankOne n k g s (M))
  let F := Graded.pull g s (g ≫ s) rfl (polarized_pureDimension n k g s (M) H)
  change (∑ i : Fin (n+1), C^[n-i.val] (F ((Fin.snoc (0 : Fin n → Graded.Family s) y) i))) = _
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc,Fin.snoc_last,Function.iterate_fixed (map_zero C)]

/-- The exceptional coordinates vanish precisely when the actual Cartier
restriction is a flat pullback from the centre. This characterizes
the normalized lift geometrically, without choosing a basis on the bundle. -/
theorem exceptionalFamilyRetraction_zero_iff (a : Graded.Family t) :
    exceptionalFamilyRetraction j h t n g s e H a = 0 ↔
      ∃ y : Graded.Family s, restrictFamily j h t (g ≫ s) e a =
        Graded.pull g s (g ≫ s) rfl (polarized_pureDimension n k g s (M) H) y := by
  classical
  let F := Graded.pull g s (g ≫ s) rfl (polarized_pureDimension n k g s (M) H)
  let z : Fin n → Graded.Family s := 0
  have terminal := terminalProjectiveColumn j n g s H
  let v := restrictFamily j h t (g ≫ s) e a
  let A := (S).symm v
  constructor
  · intro ha
    have hz (i : Fin n) : A i.castSucc = 0 := by
      have hi := congrFun ha i
      change -A i.castSucc = 0 at hi
      exact neg_eq_zero.mp hi
    let y := A (Fin.last n)
    have eq : A = Fin.snoc z y := by
      funext i
      refine Fin.lastCases ?_ (fun q ↦ ?_) i
      · simp [y]
      · simpa only [Fin.snoc_castSucc] using hz q
    refine ⟨y,?_⟩
    change v = F y
    exact ((S).apply_symm_apply v).symm.trans ((congrArg (S) eq).trans (terminal y))
  · rintro ⟨y,hy⟩
    change -(discardLast n _ ((S).symm (restrictFamily j h t (g ≫ s) e a))) = 0
    rw [hy,←terminal y,AddEquiv.symm_apply_apply]
    funext i
    change -(Fin.snoc z y i.castSucc) = 0
    simp [z,Fin.snoc_castSucc]

/-- If the positive hyperplane cap of an exceptional class is pulled
back from the center, the divisor push has no exceptional coordinates.
In particular, this applies to the excess top Chern column by Whitney. -/
theorem exceptionalRetraction_of_cap_pull (x : Graded.Family (g ≫ s)) (y : Graded.Family s)
    (hy : Graded.cap (g ≫ s) (immersionConormal_rankOne j h) x =
      Graded.pull g s (g ≫ s) rfl (polarized_pureDimension n k g s (M) H) y) :
    exceptionalFamilyRetraction j h t n g s e H (Graded.push j t (g ≫ s) e x) = 0 := by
  apply (exceptionalFamilyRetraction_zero_iff j h t n g s e H _).mpr
  refine ⟨-y,?_⟩
  rw [restrictFamily_push,hy,map_neg]

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

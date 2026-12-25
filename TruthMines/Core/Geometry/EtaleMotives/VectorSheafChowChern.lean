/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.RelativeProjectiveBundleChow
public import TruthMines.Core.Geometry.EtaleMotives.ChowChernHomogeneous

/-! # Integral Chow Chern operators of an actual vector sheaf

These operate on the Chow groups of the base itself, not on a replacement
by a formal polynomial ring. Order zero is the identity, all orders above
the rank vanish, and for positive orders through the rank the projective
relation supplies the operator on every integer degree.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
  (E : X.Modules) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (d : ℕ) (h : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false

/-- The positive-order operation, with the genuine twisting line of P(E). -/
def sheafChernPositive {n : ℕ} (he : HasLocalFrames E (n+1)) (j : Fin (n+1)) (p : ℤ) :
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) (p-(j.val:ℤ)-1) :=
  let H := isPolarizedBundle E n he s
  letI : IsProper (projection E (n+1) he) := (H.proper_flat n K _ s _).1
  letI : Flat (projection E (n+1) he) := (H.proper_flat n K _ s _).2
  letI := noetherianOverField (projection E (n+1) he ≫ s)
  ChowChern.capPositive (projection E (n+1) he) s (isPolarizedBundle E n he s) j p

/-- The ith Chern operator of a finite rank vector sheaf, acting integrally on CH_p. -/
def chowChern (i : ℕ) (p : ℤ) : ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) (p-(i:ℤ)) := by
  cases i with
  | zero => rw [show p-((0:ℕ):ℤ) = p from by omega]; exact AddMonoidHom.id _
  | succ j =>
    cases d with
    | zero => exact 0
    | succ n =>
      by_cases hj : j < n+1
      · rw [show p-((j+1:ℕ):ℤ) = p-(j:ℤ)-1 from by omega]
        exact sheafChernPositive E s h ⟨j,hj⟩ p
      · exact 0

theorem chowChern_above_rank {i : ℕ} (hi : d < i) (p : ℤ) : chowChern E s d h i p = 0 := by
  cases i with
  | zero => omega
  | succ j =>
    cases d with
    | zero => rfl
    | succ n => simp only [chowChern,dite_eq_right (show ¬ j < n+1 from by omega)]

theorem chowChern_succ {n : ℕ} (he : HasLocalFrames E (n+1)) (j : Fin (n+1)) (p : ℤ) :
    chowChern E s (n+1) he (j.val+1) p =
      (show ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) (p-((j.val+1:ℕ):ℤ)) by
        rw [show p-((j.val+1:ℕ):ℤ) = p-(j.val:ℤ)-1 from by omega]
        exact sheafChernPositive E s he j p) := by
  simp only [chowChern,dite_eq_left j.isLt]

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative

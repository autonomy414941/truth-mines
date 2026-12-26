/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.DiagonalExteriorFace
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TripleExteriorSwap
/-! # Associativity of integral Chow intersection
Interchange of the first-second and first-third diagonal cuts on the actual
triple product, applied to three arbitrary classes. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
  [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
  [AlgebraicGeometry.IsNoetherian X]
local notation "t" => pullback.fst s s≫s
local notation "w" => pullback.fst (t) s≫(t)
local instance assocDiagSqNoeth : AlgebraicGeometry.IsNoetherian (pullback s s) := noetherianOverField (t)
local instance assocDiagTripleNoeth : AlgebraicGeometry.IsNoetherian (pullback (t) s) := noetherianOverField (w)

private theorem first_exteriorAt (p q i n : ℤ) (hi : i=p+q) (hn : n=i+d)
    (x : ChowGroup (.ofField (t)) (p+d)) (y : ChowGroup (.ofField s) q) :
    cutFirstFace s d i n hn (exteriorAtField (t) s (p+d) q n (by omega) x y) =
      exteriorAtField s s p q i hi (diagonalPull s d p (p+d) rfl x) y := by
  subst i
  subst n
  exact cutFirstFace_exterior s d p q x y

private theorem right_factors (p q r i j m : ℤ) (hpq : i+d=p+q) (hpr : j+d=p+r)
    (hA : m+d=i+r) (hB : m+d=j+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    intersectionAt s d i r m (m+d) hA rfl (intersectionAt s d p q i (i+d) hpq rfl x y) z =
    intersectionAt s d j q m (m+d) hB rfl (intersectionAt s d p r j (j+d) hpr rfl x z) y := by
  let ab := exteriorAtField s s p q (i+d) hpq x y
  let ac := exteriorAtField s s p r (j+d) hpr x z
  let L := exteriorAtField (t) s (i+d) r (m+d+d) (by omega) ab z
  have e := diagonalTower_interchange s d m (m+d+d) rfl L
  change diagonalPull s d m (m+d) rfl (cutOtherFace s d (m+d) (m+d+d) rfl L) =
    diagonalPull s d m (m+d) rfl (cutFirstFace s d (m+d) (m+d+d) rfl L) at e
  rw [cutOtherFace_via_flip] at e
  have flip := chowExterior_last_swap s p q r (i+d) (j+d) (m+d+d) hpq hpr
    (by omega) (by omega) x y z
  change properChowPushOver (tripleFlip s) (w) (w) _ (m+d+d) L =
    exteriorAtField (t) s (j+d) q (m+d+d) _ ac y at flip
  rw [flip,first_exteriorAt s d j q (m+d) (m+d+d) hB rfl ac y] at e
  change diagonalPull s d m (m+d) rfl _ = diagonalPull s d m (m+d) rfl
    (cutFirstFace s d (m+d) (m+d+d) rfl (exteriorAtField (t) s (i+d) r _ _ ab z)) at e
  rw [first_exteriorAt s d i r (m+d) (m+d+d) hA rfl ab z] at e
  exact e.symm

/-- Fulton §8.1, Stacks §42.62: geometric intersection is associative on a
smooth separated scheme of constant dimension over an arbitrary field.
The auxiliary integer indices avoid transports of Chow classes. -/
theorem intersection_assoc (p q r i j m : ℤ) (hpq : i+d=p+q) (hqr : j+d=q+r)
    (hA : m+d=i+r) (hB : m+d=p+j)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    intersectionAt s d i r m (m+d) hA rfl (intersectionAt s d p q i (i+d) hpq rfl x y) z =
    intersectionAt s d p j m (m+d) hB rfl x (intersectionAt s d q r j (j+d) hqr rfl y z) := by
  have c := right_factors s d q p r i j m (by omega) hqr hA (by omega) y x z
  rw [intersection_comm s d p q i (i+d) hpq (by omega) rfl x y]
  exact c.trans (intersection_comm s d j p m (m+d) (by omega) hB rfl _ _)
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal

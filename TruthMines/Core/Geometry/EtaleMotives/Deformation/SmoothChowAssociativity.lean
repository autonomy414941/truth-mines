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

private theorem evaluateCuts {V W L R A : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup L] [AddCommGroup R] (F : W → A)
    {f₁ f₂ : V →+ W} {k₁ : V →+ L} {k₂ : V →+ R} {m₁ : L →+ W} {m₂ : R →+ W}
    (e₁ : f₁=m₁.comp k₁) (e₂ : f₂=m₂.comp k₂) {x : V}
    (H : F (m₂ (k₂ x)) = F (m₁ (k₁ x))) : F (f₂ x) = F (f₁ x) := by
  subst f₁; subst f₂; exact H

private def ringFaces (p n : ℤ) (hn : n=p+d+d) (x : ChowGroup (.ofField (w)) n) :=
  evaluateCuts (diagonalPull s d p (p+d) rfl)
    (f₁ := cutFirstFace s d (p+d) n hn) (f₂ := cutOtherFace s d (p+d) n hn)
    rfl rfl (diagonalTower_interchange s d p n hn x)

private theorem factorInterchange {U V W : Type*} (F : V → W) (C C' : U → V) (swap : U → U)
    {x y : U} {a b : V} (comm : F (C' x)=F (C x)) (move : C' x=C (swap x))
    (perm : swap x=y) (hx : C x=a) (hy : C y=b) : F a=F b := by
  rw [←hx,←hy,←perm,←move]; exact comm.symm

private theorem oneValue (p q r n : ℤ) (e : n=p+q) (h : n=r+d)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) :
    intersectionAt s d p q r n e h x y =
      diagonalPull s d r n h (exteriorAtField s s p q n e x y) := rfl

private def right_factors (p q r i j m : ℤ) (hpq : i+d=p+q) (hpr : j+d=p+r)
    (hA : m+d=i+r) (hB : m+d=j+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :=
  let ab := exteriorAtField s s p q (i+d) hpq x y
  let ac := exteriorAtField s s p r (j+d) hpr x z
  let source := exteriorAtField (t) s (i+d) r (m+d+d) (by omega) ab z
  let H := factorInterchange (diagonalPull s d m (m+d) rfl)
    (cutFirstFace s d (m+d) (m+d+d) rfl) (cutOtherFace s d (m+d) (m+d+d) rfl)
    (properChowPushOver (tripleFlip s) (w) (w) (by simp) (m+d+d))
    (ringFaces s d m (m+d+d) rfl source) (cutOtherFace_via_flip s d (m+d) (m+d+d) rfl source)
    (chowExterior_last_swap s p q r (i+d) (j+d) (m+d+d) hpq hpr (by omega) (by omega) x y z)
    (cutFirstFace_exterior s d i r (m+d) (m+d+d) hA rfl ab z)
    (cutFirstFace_exterior s d j q (m+d) (m+d+d) hB rfl ac y)
  let L := (oneValue s d i r m (m+d) hA rfl (intersectionAt s d p q i (i+d) hpq rfl x y) z).trans
    (congrArg (fun v ↦ diagonalPull s d m (m+d) rfl (exteriorAtField s s i r (m+d) hA v z)) (oneValue s d p q i (i+d) hpq rfl x y))
  let R := (oneValue s d j q m (m+d) hB rfl (intersectionAt s d p r j (j+d) hpr rfl x z) y).trans
    (congrArg (fun v ↦ diagonalPull s d m (m+d) rfl (exteriorAtField s s j q (m+d) hB v y)) (oneValue s d p r j (j+d) hpr rfl x z))
  L.trans (H.trans R.symm)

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

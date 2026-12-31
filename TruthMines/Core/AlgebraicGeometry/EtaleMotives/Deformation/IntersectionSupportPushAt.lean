/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.IntersectionPush

/-! # The proper support formula in a displayed intersection degree -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} (s : X ⟶ Spec (.of k))
  (f : Y ⟶ X) (g : Z ⟶ X) (d : ℕ) [IsProper f] [IsProper g]
  [IsSeparated s] [SmoothOfRelativeDimension d s] [LocallyOfFiniteType s] [QuasiCompact s]
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (δ)
local notation "m" => pairTest s f g
local notation "T" => pullback.fst (f≫s) (g≫s)≫f≫s
local notation "w" => pullback.fst f g≫f
local notation "C" => pullback.fst f g≫f≫s
local notation "J" => (I).comap (m)
local notation "E" => pairCenterIso s f g
/-- This is the ordinary support-push theorem in an arbitrary equal output
degree, without casting a large dependent Chow expression. -/
theorem integralSupportPushAt (p q r : ℤ) (e : p+q=r+d) :
    letI := noetherianOverField s
    letI := noetherianOverField (pullback.fst s s≫s)
    letI := noetherianOverField (f≫s)
    letI := noetherianOverField (g≫s)
    letI := noetherianOverField (T)
    letI := noetherianOverField (C)
    ∀ (x : ChowGroup (.ofField (f≫s)) p) (y : ChowGroup (.ofField (g≫s)) q),
      properChowPushOver (w) s (C) (Category.assoc ..) r
        (properChowPushOver (E).hom (C) _ (pairCenterIso_over s f g) r
          (gysinOnAt (m) (I) (J) rfl d (locallyRegularSequence_diagonal s d) (T) r (p+q) e
            (chowExterior (f≫s) (g≫s) p q x y))) =
      intersectionAt s d p q r (p+q) rfl e (properChowPush f s p x) (properChowPush g s q y) := by
  have h : p+q-d = r := by omega
  subst r
  exact refinedIntersection_push_to_ambient s f g d p q
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal

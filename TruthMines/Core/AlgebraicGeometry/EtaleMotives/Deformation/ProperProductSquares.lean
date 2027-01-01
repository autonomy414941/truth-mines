/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalConeBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ChowSpecialization

/-! # Both Cartesian squares of the punctured deformation and its torus coordinates -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (f : Y ⟶ X) (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
local notation "J" => I.comap f
local notation "T" => torusBase k
local notation "pX" => productInclusion I s
local notation "pY" => productInclusion (J) (f ≫ s)
theorem productTimeCartesian : IsPullback (pX) (pullback.snd s T) (globalTime s I) (torusInclusion k) := by
  apply (IsPullback.of_hasPullback (globalTime s I) (torusInclusion k)).of_iso
    (puncturedProductIso s I) (.refl _) (.refl _) (.refl _)
  · simp [productInclusion]
  · simp [puncturedToTorus]
  · simp
  · simp

/-- The morphism of punctured families, obtained over the same nonzero time. -/
def productMap : pullback (f ≫ s) (T) ⟶ pullback s (T) :=
  (productTimeCartesian s I).lift ((pY) ≫ morphism f I) (pullback.snd _ _) (by
    rw [Category.assoc,morphism_time]; exact (productTimeCartesian (f ≫ s) (J)).w)
@[reassoc] theorem productMap_inclusion : productMap f s I ≫ (pX) = (pY) ≫ morphism f I :=
  (productTimeCartesian s I).lift_fst ..
@[reassoc] theorem productMap_snd : productMap f s I ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (productTimeCartesian s I).lift_snd ..
@[reassoc] theorem productMap_fst : productMap f s I ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := by
  rw [←productInclusion_toOriginal s I,productMap_inclusion_assoc,morphism_over,
    ←Category.assoc,productInclusion_toOriginal]
theorem productMap_projectionCartesian : IsPullback (productMap f s I) (pullback.fst _ _)
    (pullback.fst _ _) f := by
  apply IsPullback.of_right _ (productMap_fst f s I) (IsPullback.of_hasPullback s (T)).flip
  rw [productMap_snd]
  exact (IsPullback.of_hasPullback (f ≫ s) (T)).flip
theorem productMap_inclusionCartesian : IsPullback (productMap f s I) (pY) (pX) (morphism f I) := by
  apply IsPullback.of_right _ (productMap_inclusion f s I) (productTimeCartesian s I).flip
  rw [productMap_snd,morphism_time]
  exact (productTimeCartesian (f ≫ s) (J)).flip
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient

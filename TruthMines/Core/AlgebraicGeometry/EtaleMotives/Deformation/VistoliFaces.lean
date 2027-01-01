/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliCorner

/-! # Changing one factor of a deformation product
The resulting face square is Cartesian for arbitrary changes of the other
factor; no associated-graded base-change assertion is used. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.Vistoli
@[expose] public noncomputable section
universe u
variable {Z L R S T : Scheme.{u}} (p : L ⟶ Z) (q : R ⟶ Z)

def fromLeft (f : S ⟶ L) : pullback (f ≫ p) q ⟶ pullback p q :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _) (by rw [Category.assoc,pullback.condition])

def fromRight (g : T ⟶ R) : pullback p (g ≫ q) ⟶ pullback p q :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by rw [Category.assoc,pullback.condition])

@[reassoc (attr := simp)] theorem fromLeft_fst (f : S ⟶ L) :
    fromLeft p q f ≫ pullback.fst p q = pullback.fst _ _ ≫ f := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem fromLeft_snd (f : S ⟶ L) :
    fromLeft p q f ≫ pullback.snd p q = pullback.snd _ _ := pullback.lift_snd ..
@[reassoc (attr := simp)] theorem fromRight_fst (g : T ⟶ R) :
    fromRight p q g ≫ pullback.fst p q = pullback.fst _ _ := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem fromRight_snd (g : T ⟶ R) :
    fromRight p q g ≫ pullback.snd p q = pullback.snd _ _ ≫ g := pullback.lift_snd ..

theorem leftSquare (f : S ⟶ L) :
    IsPullback (fromLeft p q f) (pullback.fst (f ≫ p) q) (pullback.fst p q) f := by
  apply IsPullback.of_right _ (fromLeft_fst p q f) (IsPullback.of_hasPullback p q).flip
  rw [fromLeft_snd]
  exact (IsPullback.of_hasPullback (f ≫ p) q).flip

theorem rightSquare (g : T ⟶ R) :
    IsPullback (fromRight p q g) (pullback.snd p (g ≫ q)) (pullback.snd p q) g := by
  apply IsPullback.of_right _ (fromRight_snd p q g) (IsPullback.of_hasPullback p q)
  rw [fromRight_fst]
  exact IsPullback.of_hasPullback p (g ≫ q)

instance (f : S ⟶ L) [IsOpenImmersion f] : IsOpenImmersion (fromLeft p q f) := by
  rw [←(leftSquare p q f).isoPullback_hom_fst]; infer_instance
instance (g : T ⟶ R) [IsOpenImmersion g] : IsOpenImmersion (fromRight p q g) := by
  rw [←(rightSquare p q g).isoPullback_hom_fst]; infer_instance
instance (f : S ⟶ L) [IsClosedImmersion f] : IsClosedImmersion (fromLeft p q f) := by
  rw [←(leftSquare p q f).isoPullback_hom_fst]; infer_instance
instance (g : T ⟶ R) [IsClosedImmersion g] : IsClosedImmersion (fromRight p q g) := by
  rw [←(rightSquare p q g).isoPullback_hom_fst]; infer_instance

abbrev fromBoth (f : S ⟶ L) (g : T ⟶ R) :=
  fromLeft p (g ≫ q) f ≫ fromRight p q g

theorem fromBoth_range (f : S ⟶ L) (g : T ⟶ R) :
    Set.range (fromBoth p q f g) =
      (pullback.fst p q ⁻¹' Set.range f) ∩ (pullback.snd p q ⁻¹' Set.range g) := by
  have l := range_of_pullback_square (leftSquare p (g ≫ q) f)
  have r := range_of_pullback_square (rightSquare p q g)
  have e (z : (pullback p (g ≫ q) : Scheme.{u})) : pullback.fst p q (fromRight p q g z) = pullback.fst p (g ≫ q) z :=
    congrArg (fun m : pullback p (g ≫ q) ⟶ L ↦ m z) (fromRight_fst p q g)
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    constructor
    · change pullback.fst p q (fromRight p q g (fromLeft p (g ≫ q) f w)) ∈ Set.range f
      rw [e]
      exact (Set.ext_iff.mp l _).mp ⟨w,rfl⟩
    · exact (Set.ext_iff.mp r _).mp ⟨fromLeft p (g ≫ q) f w,rfl⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨v,rfl⟩ := (Set.ext_iff.mp r _).mpr hr
    have hv : v ∈ Set.range (fromLeft p (g ≫ q) f) := by
      rw [l]
      change pullback.fst p (g ≫ q) v ∈ Set.range f
      exact e v ▸ hl
    obtain ⟨w,rfl⟩ := hv
    exact ⟨w,rfl⟩
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.Vistoli
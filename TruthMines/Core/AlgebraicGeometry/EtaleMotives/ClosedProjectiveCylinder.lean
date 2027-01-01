/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveCylinderCap

/-! # Compatibility of the marked projective cylinder with closed subschemes -/

open _root_.AlgebraicGeometry CategoryTheory Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K] {X Y : Scheme.{u}} (s : X ⟶ Spec (.of K)) (i : Y ⟶ X)

/-- The map between the two genuine projective cylinders over a morphism
of base schemes. -/
def overMap : overScheme K (i ≫ s) ⟶ overScheme K s :=
  pullback.lift (first K (i ≫ s)) (projection K (i ≫ s) ≫ i)
    (by rw [Category.assoc]; exact pullback.condition)

@[reassoc (attr := simp)] theorem overMap_first : overMap K s i ≫ first K s = first K (i ≫ s) :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem overMap_projection :
    overMap K s i ≫ projection K s = projection K (i ≫ s) ≫ i := pullback.lift_snd ..

theorem overMap_cartesian : IsPullback (overMap K s i) (projection K (i ≫ s)) (projection K s) i := by
  apply IsPullback.of_right _ (overMap_projection K s i) (IsPullback.of_hasPullback (toBase K) s)
  rw [overMap_first]
  exact IsPullback.of_hasPullback (toBase K) (i ≫ s)

instance [IsClosedImmersion i] : IsClosedImmersion (overMap K s i) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (overMap_cartesian K s i).flip inferInstance

@[reassoc] theorem marked_overMap (b : Bool) : marked K (i ≫ s) b ≫ overMap K s i = i ≫ marked K s b := by
  apply pullback.hom_ext
  · change _ ≫ first K s = _ ≫ first K s
    simp only [Category.assoc,overMap_first,marked_first]
  · change _ ≫ projection K s = _ ≫ projection K s
    simp only [Category.assoc,overMap_projection,marked_projection_assoc,marked_projection,Category.comp_id]

namespace Closed
variable [IsClosedImmersion i] [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian Y]

omit [LocallyOfFiniteType s] in
theorem marked_cycleExtend (b : Bool) (c : AlgebraicCycle Y ℤ) :
    cycleExtend (X := X) (Y := overScheme K s) ⟨marked K s b,(marked K s b).isClosedEmbedding.injective⟩
      (cycleExtend (X := Y) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩ c) =
    cycleExtend (X := overScheme K (i ≫ s)) (Y := overScheme K s) ⟨overMap K s i,(overMap K s i).isClosedEmbedding.injective⟩
      (cycleExtend (X := Y) (Y := overScheme K (i ≫ s)) ⟨marked K (i ≫ s) b,(marked K (i ≫ s) b).isClosedEmbedding.injective⟩ c) := by
  rw [cycleExtend_comp,cycleExtend_comp]
  apply congrArg (fun e : Y ↪ overScheme K s ↦ cycleExtend e c)
  ext y
  exact congrArg (fun h : Y ⟶ overScheme K s ↦ h y) (marked_overMap K s i b).symm

end Closed
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine

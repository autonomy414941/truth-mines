/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveRelativeHyperplaneCap

/-! # Projective-space bundles over closed subvarieties of the base -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable {B P X Y : Scheme.{u}}

/-- Pull a change of base across a fixed left factor. -/
def productBaseChange (g : P ⟶ B) (s : X ⟶ B) (i : Y ⟶ X) :
    pullback g (i ≫ s) ⟶ pullback g s :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
    (by rw [Category.assoc]; exact pullback.condition)

@[reassoc (attr := simp)] theorem productBaseChange_fst (g : P ⟶ B) (s : X ⟶ B) (i : Y ⟶ X) :
    productBaseChange g s i ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem productBaseChange_snd (g : P ⟶ B) (s : X ⟶ B) (i : Y ⟶ X) :
    productBaseChange g s i ≫ pullback.snd _ _ = pullback.snd _ _ ≫ i := pullback.lift_snd ..

theorem productBaseChange_square (g : P ⟶ B) (s : X ⟶ B) (i : Y ⟶ X) :
    IsPullback (productBaseChange g s i) (pullback.snd g (i ≫ s)) (pullback.snd g s) i := by
  apply IsPullback.of_right _ (productBaseChange_snd g s i) (IsPullback.of_hasPullback g s)
  rw [productBaseChange_fst]
  exact IsPullback.of_hasPullback g (i ≫ s)

instance (g : P ⟶ B) (s : X ⟶ B) (i : Y ⟶ X) [IsClosedImmersion i] :
    IsClosedImmersion (productBaseChange g s i) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (productBaseChange_square g s i).flip inferInstance

variable (ι k : Type u) [Field k] (s : X ⟶ Spec (.of k)) (i : Y ⟶ X)

@[reassoc] theorem overHyperplane_fst :
    overHyperplane ι k s ≫ pullback.fst (projection (Option ι) k) s =
    pullback.fst (projection ι k) s ≫ hyperplane ι k := pullback.lift_fst ..

@[reassoc] theorem overHyperplane_snd :
    overHyperplane ι k s ≫ overProjection (Option ι) k s = overProjection ι k s := pullback.lift_snd ..

theorem overHyperplane_baseChange :
    overHyperplane ι k (i ≫ s) ≫ productBaseChange (projection (Option ι) k) s i =
      productBaseChange (projection ι k) s i ≫ overHyperplane ι k s := by
  apply pullback.hom_ext
  · simp only [Category.assoc,productBaseChange_fst,overHyperplane_fst,productBaseChange_fst_assoc]
  · change _ ≫ overProjection (Option ι) k s = _ ≫ overProjection (Option ι) k s
    simp only [Category.assoc,overHyperplane_snd,productBaseChange_snd]
    change overHyperplane ι k (i ≫ s) ≫ overProjection (Option ι) k (i ≫ s) ≫ i = _
    rw [overHyperplane_snd_assoc]

section
variable [IsClosedImmersion i] [Fintype ι] [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
local instance noethOver (I : Type u) [Fintype I] : _root_.AlgebraicGeometry.IsNoetherian (over I k s) :=
  noetherianOverField (overProjection I k s ≫ s)
local instance noethOverClosed (I : Type u) [Fintype I] :
    _root_.AlgebraicGeometry.IsNoetherian (over I k (i ≫ s)) :=
  noetherian_of_immersion (productBaseChange (projection I k) s i)

omit [LocallyOfFiniteType s] in
/-- Pushing the hyperplane after a closed base change commutes with first
pushing the subscheme of the base. No pure-dimensionality is imposed. -/
theorem overHyperplane_cycleExtend (c : AlgebraicCycle (over ι k (i ≫ s)) ℤ) :
    cycleExtend (X := over ι k s) (Y := over (Option ι) k s)
      ⟨overHyperplane ι k s,(overHyperplane ι k s).isClosedEmbedding.injective⟩
      (cycleExtend (X := over ι k (i ≫ s)) (Y := over ι k s)
        ⟨productBaseChange (projection ι k) s i,(productBaseChange (projection ι k) s i).isClosedEmbedding.injective⟩ c) =
    cycleExtend (X := over (Option ι) k (i ≫ s)) (Y := over (Option ι) k s)
      ⟨productBaseChange (projection (Option ι) k) s i,(productBaseChange (projection (Option ι) k) s i).isClosedEmbedding.injective⟩
      (cycleExtend (X := over ι k (i ≫ s)) (Y := over (Option ι) k (i ≫ s))
        ⟨overHyperplane ι k (i ≫ s),(overHyperplane ι k (i ≫ s)).isClosedEmbedding.injective⟩ c) := by
  rw [cycleExtend_comp,cycleExtend_comp]
  apply congrArg (fun e : over ι k (i ≫ s) ↪ over (Option ι) k s ↦ cycleExtend e c)
  ext x
  exact congrArg (fun f : over ι k (i ≫ s) ⟶ over (Option ι) k s ↦ f x) (overHyperplane_baseChange ι k s i).symm
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivePushNormalization

/-! # Projection to the base along a relative projective flag -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u

section
variable {k : Type u} [Field k] {A B X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A]
  [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian X]

private theorem push_closed_over (i : A ⟶ B) [IsClosedImmersion i] (π : B ⟶ X) [IsProper π]
    (σ : A ⟶ X) [IsProper σ] (h : i ≫ π = σ) (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (p : ℤ) (a : ChowGroup (.ofField (σ ≫ s)) p)
    (hd : ∀ z, (CycleDimensionFunction.ofField (π ≫ s)).dim (i z) =
      (CycleDimensionFunction.ofField (σ ≫ s)).dim z) :
    ChowPush.properChowPush π s p (closedChowPushCompatible i _ _ p hd a) =
      ChowPush.properChowPush σ s p a := by
  subst σ
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  let δ := CycleDimensionFunction.ofField (π ≫ s)
  let ε := CycleDimensionFunction.ofField s
  change ChowPush.nativePushHom π δ.dim ε.dim (cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ c.val) =
    ChowPush.nativePushHom (i ≫ π) _ ε.dim c.val
  have H := ChowPush.nativePushHom_comp_ofField i π s c.val
  rw [← closedCyclePush_eq_extend i δ.dim c.val]
  have e : (CycleDimensionFunction.ofField (i ≫ π ≫ s)).dim = δ.dim ∘ i := by
    rw [← ofField_onClosed i (π ≫ s)]; rfl
  have d : (CycleDimensionFunction.ofField ((i ≫ π) ≫ s)).dim = δ.dim ∘ i :=
    (congrArg CycleDimensionFunction.dim (ofField_congr (Category.assoc i π s))).trans e
  rw [e] at H
  rw [d]
  exact H

/-- An isomorphism has flat pullback inverse to its proper pushforward,
on actual cycles before passage to rational equivalence. -/
theorem push_pull_of_iso (f : A ⟶ X) [IsIso f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (q : ℤ) (a : ChowGroup (.ofField s) q) :
    ChowPush.properChowPush f s q
      (fieldFlatChowPull f s (f ≫ s) rfl (pureDimension_openOverField f s) q q (by simp) a) = a := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change AlgebraicCycle.map f (CycleDimensionFunction.ofField (f ≫ s)).dim
    (CycleDimensionFunction.ofField s).dim (fiberPullCycle f c.val) = c.val
  rw [← ofField_onClosed f s]
  change AlgebraicCycle.map f ((CycleDimensionFunction.ofField s).dim ∘ f) (CycleDimensionFunction.ofField s).dim (fiberPullCycle f c.val) = c.val
  rw [closedCyclePush_eq_extend f (CycleDimensionFunction.ofField s).dim]
  ext y
  obtain ⟨x,rfl⟩ := f.homeomorph.surjective y
  exact (cycleExtend_apply_image ⟨f,f.isClosedEmbedding.injective⟩ _ x).trans (fiberPullCycle_apply_open f c.val x)

end

variable (ι k : Type u) [Fintype ι] [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
local instance noethFlagProjective (I : Type u) [Fintype I] :
    _root_.AlgebraicGeometry.IsNoetherian (over I k s) := noetherianOverField (overProjection I k s ≫ s)

/-- Pushing a class from a hyperplane and then to the base agrees with
its own structural pushforward, in its intrinsic dimension grading. -/
theorem push_hyperplanePush (p : ℤ) (a : ChowGroup (.ofField (baseStructure ι k s)) p) :
    ChowPush.properChowPush (overProjection (Option ι) k s) s p (hyperplanePush ι k s p a) =
      ChowPush.properChowPush (overProjection ι k s) s p a :=
  push_closed_over _ _ _ (overHyperplane_snd ι k s) s p a _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

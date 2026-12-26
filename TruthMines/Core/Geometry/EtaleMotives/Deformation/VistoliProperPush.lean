/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VistoliInterchange
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedGysin
/-! # Intrinsic field-graded proper pushforward in the Vistoli equivalence -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k]
theorem closedCompatible_eq_properOver {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : i ≫ s=t) (p : ℤ)
    (hd : ∀ x, (CycleDimensionFunction.ofField s).dim (i x) = (CycleDimensionFunction.ofField t).dim x) :
    closedChowPushCompatible i (.ofField t) (.ofField s) p hd = properChowPushOver i s t e p := by
  subst t
  apply ChowGroup.hom_ext
  intro z
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ z.val =
    AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim (CycleDimensionFunction.ofField s).dim z.val
  exact (closedCyclePush_eq_extend i (CycleDimensionFunction.ofField s).dim z.val).symm.trans
    (congrArg (fun D : X → ℤ ↦ AlgebraicCycle.map i D (CycleDimensionFunction.ofField s).dim z.val) (funext hd))

theorem field_closed_regraded {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : i ≫ s=t) (p : ℤ)
    (δ : CycleDimensionFunction Y) (hY : δ = .ofField s) (hX : δ.onClosed i = .ofField t) :
    (specializationChowRegrade hY p).comp
        ((closedChowPush i δ p).comp (specializationChowRegrade hX.symm p)) =
      properChowPushOver i s t e p := by
  subst δ
  have hd : ∀ x, (CycleDimensionFunction.ofField s).dim (i x) = (CycleDimensionFunction.ofField t).dim x :=
    fun x ↦ congrArg (fun D : CycleDimensionFunction X ↦ D.dim x) hX
  rw [←closedCompatible_eq_properOver i s t e p hd]
  have compat (D : CycleDimensionFunction X) (he : (CycleDimensionFunction.ofField s).onClosed i = D) :
      (closedChowPush i (.ofField s) p).comp (specializationChowRegrade he.symm p) =
      closedChowPushCompatible i D (.ofField s) p
        (fun x ↦ congrArg (fun G : CycleDimensionFunction X ↦ G.dim x) he) := by
    subst D
    rfl
  exact compat _ hX
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalizedDoubleCut
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedSquareCycleRestriction

/-! # Transport of simultaneous cuts under closed Cartesian comparisons -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y C D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
  [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]

theorem normalizedDoubleCut_closed_square
    (i : C ⟶ X) [IsClosedImmersion i] (j : D ⟶ Y) [IsClosedImmersion j]
    (f : X ⟶ Y) [IsClosedImmersion f] (g : C ⟶ D) [IsClosedImmersion g] (sq : IsPullback i g f j)
    (δX : CycleDimensionFunction X) (δY : CycleDimensionFunction Y)
    (εC : CycleDimensionFunction C) (εD : CycleDimensionFunction D)
    (hi : ∀ x,δX.dim (i x) = εC.dim x) (hj : ∀ y,δY.dim (j y) = εD.dim y)
    (hf : ∀ x,δY.dim (f x) = δX.dim x) (hg : ∀ x,εD.dim (g x) = εC.dim x)
    (a b : Γ(Y,⊤)) (n : ℤ) (v : degreeCycles δX (n+1+1)) :
    closedChowPushCompatible g εC εD n hg
      (normalizedDoubleCut i δX εC hi (f.appTop a) (f.appTop b) n v) =
    normalizedDoubleCut j δY εD hj a b n
      (extendGraded δX δY (n+1+1) ⟨f,f.isClosedEmbedding.injective⟩ hf v) := by
  apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences εD n))
  apply Subtype.ext
  let H : X ↪ Y := ⟨f,f.isClosedEmbedding.injective⟩
  let G : C ↪ D := ⟨g,g.isClosedEmbedding.injective⟩
  let L : C ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let J : D ↪ Y := ⟨j,j.isClosedEmbedding.injective⟩
  change cycleExtend G (cycleRestrict L (scalarCut (f.appTop a) (scalarCut (f.appTop b) v.val))) =
    cycleRestrict J (scalarCut a (scalarCut b (cycleExtend H v.val)))
  rw [scalarCut_closed,scalarCut_closed]
  exact (cycleRestrict_extend_closed_square sq _).symm
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

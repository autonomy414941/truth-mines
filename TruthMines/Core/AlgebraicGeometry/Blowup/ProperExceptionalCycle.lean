/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ProperCartierTransfer
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveHyperplaneChern
/-! # Proper transfer inside the scheme-theoretic Cartier inverse image -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open ChowPush ProjectiveSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {A B X Y : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [IsIntegral X] [IsIntegral Y]
/-- For any proper dominant map of integral schemes, the fundamental cycle
of the genuine inverse-image Cartier scheme pushes to the generic field
degree times the Cartier scheme's fundamental cycle. The identity is on the
closed scheme itself: pushing out of the support is not used for cancellation. -/
theorem closed_cartier_transfer (f : Y ⟶ X) [IsProper f] [IsDominant f] (j : B ⟶ X) [IsClosedImmersion j]
    (i : A ⟶ Y) [IsClosedImmersion i] (g : A ⟶ B) (sq : IsPullback i g f j)
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (h : IsEffectiveCartierIdeal j.ker) :
    letI := noetherian_of_immersion i
    letI := noetherian_of_immersion j
    letI : IsProper g := MorphismProperty.of_isPullback sq inferInstance
    overPush g (j ≫ s) (fundamentalCycle A) = f.residueDegree (genericPoint Y) • fundamentalCycle B := by
  let := noetherian_of_immersion i
  let := noetherian_of_immersion j
  let : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have eq : j.ker.comap f = i.ker := by
    rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←sq.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso]
  have H := proper_effectiveCartierCycle f s j.ker h
  rw [eq,closedSubschemeCycle_kernel i,closedSubschemeCycle_kernel j] at H
  let e : B ↪ X := ⟨j,j.isClosedEmbedding.injective⟩
  have HH := congrArg (cycleRestrict e) H
  rw [cycleRestrict_overPush_immersion i g f j sq,map_nsmul,cycleRestrict_extend,cycleRestrict_extend] at HH
  exact HH
end TruthMines.Core.AlgebraicGeometry.Blowup
end

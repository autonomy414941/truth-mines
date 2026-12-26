/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlagDoubleFamily
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperProductSquares

/-! # Punctured strips and scheme-theoretic boundary faces of the flag deformation
Flatness of the old punctured inclusion gives a cartesian strip. At its
closed boundary the canonical comparison is only claimed to be a closed immersion. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z X : Scheme.{u}} (s : Z ⟶ Spec (.of k)) (I : Z.IdealSheafData)
variable (i : X ⟶ I.subscheme) [IsClosedImmersion i]
local notation "K" => flagSecondIdeal s I i
local notation "q" => globalToOriginal I ≫ s
local notation "j" => productInclusion I s
local notation "c" => globalConeInclusion I

theorem flagNewTime_puncturedCartesian :
    IsPullback (productInclusion (K) (q)) (pullback.snd (q) (torusBase k))
      (flagNewTime s I i) (torusInclusion k) :=
  productTimeCartesian (q) (K)

theorem flagNewTime_zeroCartesian :
    IsPullback (globalConeInclusion (K)) (normalConeToOrigin (K) (q))
      (flagNewTime s I i) (originInclusion k) :=
  normalConeOriginCartesian (K) (q)

theorem flagOldTime_puncturedCartesian :
    IsPullback (ChangeAmbient.morphism (j) (K)) (globalToOriginal ((K).comap (j)) ≫ pullback.snd s (torusBase k))
      (flagOldTime s I i) (torusInclusion k) := by
  have H : IsPullback (globalToOriginal ((K).comap (j))) (ChangeAmbient.morphism (j) (K)) (j) (globalToOriginal (K)) :=
    IsPullback.of_iso_pullback ⟨(ChangeAmbient.morphism_over (j) (K)).symm⟩ (asIso (comparison (j) (K)))
      (comparison_fst (j) (K)) (comparison_snd (j) (K))
  exact H.flip.paste_vert (productTimeCartesian s I)

/-- The old zero fibre is obtained by pulling the *first* normal cone
back to the second deformation. This does not assert that formation of
the second deformation commutes with this generally nonflat base change. -/
theorem flagOldTime_zeroCartesian :
    IsPullback (pullback.snd (c) (globalToOriginal (K)))
      (pullback.fst (c) (globalToOriginal (K)) ≫ normalConeToOrigin I s)
      (flagOldTime s I i) (originInclusion k) :=
  (IsPullback.of_hasPullback (c) (globalToOriginal (K))).flip.paste_vert (normalConeOriginCartesian I s)

/-- From the deformation of the restricted centre in the first cone
to the true old zero fibre. -/
def flagOldBoundaryComparison :
    globalDeformation ((K).comap (c)) ⟶ pullback (flagOldTime s I i) (originInclusion k) :=
  comparison (c) (K) ≫ (flagOldTime_zeroCartesian s I i).isoPullback.hom

instance : IsClosedImmersion (flagOldBoundaryComparison s I i) := by
  unfold flagOldBoundaryComparison; infer_instance

@[reassoc] theorem flagOldBoundaryComparison_fst :
    flagOldBoundaryComparison s I i ≫ pullback.fst _ _ = ChangeAmbient.morphism (c) (K) := by
  rw [flagOldBoundaryComparison,Category.assoc,(flagOldTime_zeroCartesian s I i).isoPullback_hom_fst]
  exact comparison_snd (c) (K)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

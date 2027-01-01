/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.PureCartierProjection
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AffineSegreTransfer
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneChern
/-! # Proper degree on the completed normal cone with arbitrary generic lengths -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open ChowPush ProjectiveSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {A B X Y : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
theorem closed_cartier_transfer_pure (f : Y ⟶ X) [IsProper f] (j : B ⟶ X) [IsClosedImmersion j]
    (i : A ⟶ Y) [IsClosedImmersion i] (g : A ⟶ B) (sq : IsPullback i g f j)
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {m n : ℕ}
    (hp : PureFieldDimension s m) (hq : PureFieldDimension (f ≫ s) n)
    (c d : ℕ) (hd : c • overPush f s (fundamentalCycle Y) = d • fundamentalCycle X)
    (h : IsEffectiveCartierIdeal j.ker) (hA : IsEffectiveCartierIdeal i.ker) :
    letI := noetherian_of_immersion i
    letI := noetherian_of_immersion j
    letI : IsProper g := MorphismProperty.of_isPullback sq inferInstance
    c • overPush g (j ≫ s) (fundamentalCycle A) = d • fundamentalCycle B := by
  let := noetherian_of_immersion i
  let := noetherian_of_immersion j
  let : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have eq : j.ker.comap f = i.ker := by
    rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←sq.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso]
  have H := proper_effective_pure f s hp hq c d hd j.ker h (eq.symm ▸ hA)
  rw [eq,closedSubschemeCycle_kernel i,closedSubschemeCycle_kernel j] at H
  let e : B ↪ X := ⟨j,j.isClosedEmbedding.injective⟩
  have HH := congrArg (cycleRestrict e) H
  rw [map_nsmul,cycleRestrict_overPush_immersion i g f j sq,map_nsmul,cycleRestrict_extend,cycleRestrict_extend] at HH
  exact HH

end TruthMines.Core.AlgebraicGeometry.Blowup
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open ChowPush NormalDeformation
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
set_option quotPrecheck false
variable (I : X.IdealSheafData) (f : Y ⟶ X) [IsProper f]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
local notation "L" => I.map (axisZero X)
local notation "L'" => (I.comap f).map (axisZero Y)
local notation "G" => affineSegreMap I f
local notation "F" => affineTimeBlowupMap I f
local notation "a" => affineTimeBase X
local notation "b" => affineTimeBase Y
local notation "tX" => projection L ≫ a ≫ s
local notation "tY" => projection L' ≫ b ≫ f ≫ s
/-- Every scheme-theoretic component of the exceptional Cartier divisor is
carried with its actual generic length. In particular this is equality on
the exceptional scheme, not merely its image in the ambient Chow group. -/
theorem affine_exceptional_push_pure {m n : ℕ} (hp : PureFieldDimension s m)
    (hq : PureFieldDimension (f ≫ s) n) (c d : ℕ)
    (hd : letI := noetherianOverField s
          letI := noetherianOverField (f ≫ s)
          c • overPush f s (fundamentalCycle Y) = d • fundamentalCycle X) :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField (a ≫ s)
    letI := noetherianOverField (b ≫ f ≫ s)
    letI := noetherianProjectionProper L
    letI := noetherianProjectionProper L'
    letI := noetherianOverField tX
    letI := noetherianOverField tY
    letI := noetherian_of_immersion (divisorInBlowup L)
    letI := noetherian_of_immersion (divisorInBlowup L')
    letI := affineTimeBlowupMap_proper I f
    letI : IsProper G := MorphismProperty.of_isPullback (affineSegreMap_cartesianInBlowup I f) inferInstance
    c • overPush G (divisorInBlowup L ≫ tX) (fundamentalCycle _) =
      d • fundamentalCycle _ := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField (a ≫ s)
  let := noetherianOverField (b ≫ f ≫ s)
  let := noetherianProjectionProper L
  let := noetherianProjectionProper L'
  let := noetherianOverField tX
  let := noetherianOverField tY
  let := affineTimeBlowupMap_proper I f
  have ha : PureFieldDimension (a ≫ s) (m+1) := by
    simpa using pureFieldDimension_flat a s hp (affineBundle_pureDimension PUnit.{u+1} X)
  have hb : PureFieldDimension (b ≫ f ≫ s) (n+1) := by
    simpa using pureFieldDimension_flat b (f ≫ s) hq (affineBundle_pureDimension PUnit.{u+1} Y)
  have hw : F ≫ tX = tY := by
    rw [←Category.assoc,affineTimeBlowupMap_projection,Category.assoc]
    exact congrArg (projection L' ≫ ·) (by rw [←Category.assoc,AffineSpace.map_over,Category.assoc])
  have hq' : PureFieldDimension (F ≫ tX) (n+1) := by
    intro z
    exact (congrArg (fun D : CycleDimensionFunction (scheme L') ↦ D.dim z.val) (ofField_congr hw)).trans
      (pureFieldDimension_blowup L' (b ≫ f ≫ s) hb z)
  exact closed_cartier_transfer_pure F (divisorInBlowup L) (divisorInBlowup L') G
    (affineSegreMap_cartesianInBlowup I f) tX (pureFieldDimension_blowup L (a ≫ s) ha) hq' c d
    (affineTimeBlowupMap_push I f s c d hd)
    (divisorInBlowup_ker L ▸ exceptional_ideal_effective L)
    (divisorInBlowup_ker L' ▸ exceptional_ideal_effective L')
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

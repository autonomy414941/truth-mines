/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AxisCenter
public import TruthMines.Core.Geometry.EtaleMotives.FundamentalPartFunctoriality
public import TruthMines.Core.Geometry.EtaleMotives.ProperFlatCycleSquare
public import TruthMines.Core.Geometry.EtaleMotives.PointCycleExpansion
/-! # Fundamental cycles of the affine-time family under proper change -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open ChowPush
universe u
variable {X Y : Scheme.{u}} (I : X.IdealSheafData)
open scoped Classical
variable {k : Type u} [Field k]
/-- No field arithmetic is needed for polynomial extension of the base.
The equality retains the generic lengths of both ambient schemes. -/
theorem axis_push_fundamental (f : Y ⟶ X) [IsProper f]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (hd : letI := noetherianOverField s
              letI := noetherianOverField (f ≫ s)
              overPush f s (fundamentalCycle Y) = d • fundamentalCycle X) :
    let v := AffineSpace.map PUnit.{u+1} f
    let bx := 𝔸(PUnit.{u+1}; X) ↘ X
    let by' := 𝔸(PUnit.{u+1}; Y) ↘ Y
    let sq := AffineSpace.isPullback_map (n := PUnit.{u+1}) f
    letI : IsProper v := MorphismProperty.of_isPullback sq.flip inferInstance
    letI := noetherianOverField (bx ≫ s)
    letI := noetherianOverField (by' ≫ f ≫ s)
    overPush v (bx ≫ s) (fundamentalCycle _) = d • fundamentalCycle _ := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let v := AffineSpace.map PUnit.{u+1} f
  let bx := 𝔸(PUnit.{u+1}; X) ↘ X
  let by' := 𝔸(PUnit.{u+1}; Y) ↘ Y
  let sq := AffineSpace.isPullback_map (n := PUnit.{u+1}) f
  let : IsProper v := MorphismProperty.of_isPullback sq.flip inferInstance
  let := noetherianOverField (bx ≫ s)
  let := noetherianOverField (by' ≫ f ≫ s)
  have H := properFlat_cycle_square sq s (fundamentalCycle Y)
  change overPush v (bx ≫ s) (fiberPullCycle by' (fundamentalCycle Y)) =
    fiberPullCycle bx (overPush f s (fundamentalCycle Y)) at H
  rwa [fiberPullCycle_fundamental,hd,map_nsmul,fiberPullCycle_fundamental] at H
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

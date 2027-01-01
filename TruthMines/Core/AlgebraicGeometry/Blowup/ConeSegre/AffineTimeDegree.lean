/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AxisCenter
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalPartFunctoriality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFlatCycleSquare
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointCycleExpansion
/-! # Fundamental cycles of the affine-time family under proper change -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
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
    (c d : ℕ) (hd : letI := noetherianOverField s
              letI := noetherianOverField (f ≫ s)
              c • overPush f s (fundamentalCycle Y) = d • fundamentalCycle X) :
    let v := AffineSpace.map PUnit.{u+1} f
    let bx := 𝔸(PUnit.{u+1}; X) ↘ X
    let by' := 𝔸(PUnit.{u+1}; Y) ↘ Y
    let sq := AffineSpace.isPullback_map (n := PUnit.{u+1}) f
    letI : IsProper v := MorphismProperty.of_isPullback sq.flip inferInstance
    letI := noetherianOverField (bx ≫ s)
    letI := noetherianOverField (by' ≫ f ≫ s)
    c • overPush v (bx ≫ s) (fundamentalCycle _) = d • fundamentalCycle _ := by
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
  rw [fiberPullCycle_fundamental] at H
  change c • overPush v (bx ≫ s) (fundamentalCycle _) = d • fundamentalCycle _
  rw [H,←map_nsmul,hd,map_nsmul,fiberPullCycle_fundamental]
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

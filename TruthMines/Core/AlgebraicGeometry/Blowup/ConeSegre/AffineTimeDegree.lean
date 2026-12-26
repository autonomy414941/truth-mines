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
/-- On an integral base the time-zero center, even when it is the whole zero
section with all scheme multiplicities, never contains the generic point of
the affine line. The section with time one witnesses nonemptiness at all
characteristics. -/
theorem generic_outside_axis_center [IsIntegral X] :
    genericPoint 𝔸(PUnit.{u+1}; X) ∉ (I.map (axisZero X)).support := by
  let A := 𝔸(PUnit.{u+1}; X)
  let t := AffineSpace.coord X (PUnit.unit : PUnit.{u+1})
  let u : X ⟶ A := AffineSpace.homOfVector (𝟙 X) (fun _ ↦ 1)
  let v := axisZero X
  let U := A.basicOpen t
  have eu : u ⁻¹ᵁ U = ⊤ := by
    rw [Scheme.preimage_basicOpen]; change X.basicOpen ((u).appTop t) = ⊤
    rw [show u.appTop t = 1 from AffineSpace.homOfVector_appTop_coord ..,Scheme.basicOpen_one]
  have ev : v ⁻¹ᵁ U = ⊥ := by
    rw [Scheme.preimage_basicOpen]; change X.basicOpen ((v).appTop t) = ⊥
    rw [axisZero_coordinate,Scheme.basicOpen_zero]
  have mem : u (genericPoint X) ∈ U := by
    change genericPoint X ∈ u ⁻¹ᵁ U; rw [eu]; trivial
  have h := nonemptyPointGenericOpen U ⟨⟨_,mem⟩⟩
  intro bad
  change genericPoint A ∈ ((I.subschemeι ≫ v).ker.support : Set A) at bad
  rw [Scheme.Hom.support_ker,(I.subschemeι ≫ v).isClosedEmbedding.isClosed_range.closure_eq] at bad
  obtain ⟨z,ez⟩ := bad
  have hh : I.subschemeι z ∈ v ⁻¹ᵁ U := by
    change (I.subschemeι ≫ v) z ∈ U; simpa only [ez] using h
  rw [ev] at hh; exact hh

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

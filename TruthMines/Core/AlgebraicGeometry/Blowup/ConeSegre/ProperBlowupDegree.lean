/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.IntegralBlowup
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AffineTimeDegree
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedConeChange
public import TruthMines.Core.AlgebraicGeometry.Blowup.ProperExceptionalCycle
/-! # Residue degrees in the proper map of blown-up affine-time families -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open ChowPush NormalDeformation
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{u}}
theorem noetherianProjectionProper {T : Scheme.{u}} [IsLocallyNoetherian T] (J : T.IdealSheafData) :
    IsProper (projection J) := projection_proper _ fun U ↦ by
  let := IsLocallyNoetherian.component_noetherian U
  exact Ideal.fg_of_isNoetherianRing _
variable (I : X.IdealSheafData) (f : Y ⟶ X) [IsProper f]
local notation "L" => I.map (axisZero X)
local notation "L'" => (I.comap f).map (axisZero Y)
local notation "v" => affineTimeMap f
local notation "F" => affineTimeBlowupMap I f
instance affineTimeMap_proper : IsProper (affineTimeMap f) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) f).flip inferInstance

theorem affineTimeBlowupMap_proper [IsLocallyNoetherian X] [IsLocallyNoetherian Y] : IsProper F := by
  let : IsLocallyNoetherian 𝔸(PUnit.{u+1}; X) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(PUnit.{u+1}; X) ↘ X)
  let : IsLocallyNoetherian 𝔸(PUnit.{u+1}; Y) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(PUnit.{u+1}; Y) ↘ Y)
  let := noetherianProjectionProper L
  let := noetherianProjectionProper L'
  have he : IsProper (F ≫ projection L) := by rw [affineTimeBlowupMap_projection]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) F (projection L) inferInstance he

variable [IsIntegral X] [IsIntegral Y] [IsDominant f]
omit [IsIntegral X] [IsIntegral Y] in
theorem affineTimeMap_dominant : IsDominant v := by
  let : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : Surjective v := MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) f).flip inferInstance
  infer_instance

private theorem push_integral {Z T : Scheme.{u}} [IsIntegral Z] [IsIntegral T]
    [AlgebraicGeometry.IsNoetherian Z] [AlgebraicGeometry.IsNoetherian T] (g : Z ⟶ T)
    [IsProper g] [IsDominant g] {k : Type u} [Field k] (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    overPush g s (fundamentalCycle Z) = g.residueDegree (genericPoint Z) • fundamentalCycle T := by
  rw [fundamentalCycle_eq_pointBasisOne,fundamentalCycle_eq_pointBasisOne]
  change nativePushHom _ _ _ _ = _
  rw [push_pointBasisOne,field_mapCoeff_eq_residueDegree,map_generic_of_dominant g]

/-- Adjoining the independent affine coordinate preserves the actual finite
residue degree, with value zero for a transcendental generic extension. -/
theorem affineTimeMap_generic_degree {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] :
    (v).residueDegree (genericPoint 𝔸(PUnit.{u+1}; Y)) = f.residueDegree (genericPoint Y) := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let a := 𝔸(PUnit.{u+1}; X) ↘ X
  let b := 𝔸(PUnit.{u+1}; Y) ↘ Y
  let := noetherianOverField (a ≫ s)
  let := noetherianOverField (b ≫ f ≫ s)
  let := affineTimeMap_dominant f
  have H := axis_push_fundamental f s _ (push_integral f s)
  change overPush v (a ≫ s) (fundamentalCycle _) = _ at H
  rw [push_integral v, fundamentalCycle_eq_pointBasisOne] at H
  let z := genericPoint 𝔸(PUnit.{u+1}; X)
  have h := congrArg (fun c : AlgebraicCycle 𝔸(PUnit.{u+1}; X) ℤ ↦ c z) H
  simp only [Function.locallyFinsuppWithin.coe_nsmul,Pi.smul_apply,z,pointBasisOne_apply,ite_true,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem affineTimeBlowupMap_generic :
    letI := integral_of_generic_outside L (generic_outside_axis_center I)
    letI := integral_of_generic_outside L' (generic_outside_axis_center (I.comap f))
    F (genericPoint (scheme L')) = genericPoint (scheme L) := by
  let := integral_of_generic_outside L (generic_outside_axis_center I)
  let := integral_of_generic_outside L' (generic_outside_axis_center (I.comap f))
  let := affineTimeMap_dominant f
  have hx := (projection_generic_degree L (generic_outside_axis_center I)).1
  have hy := (projection_generic_degree L' (generic_outside_axis_center (I.comap f))).1
  let y := genericPoint (scheme L')
  have he := congrArg (fun m : scheme L' ⟶ 𝔸(PUnit.{u+1}; X) ↦ m y) (affineTimeBlowupMap_projection I f)
  change projection L (F y) = v (projection L' y) at he
  rw [hy,map_generic_of_dominant v] at he
  exact projection_inj_outside L (he.trans hx.symm) (he ▸ generic_outside_axis_center I)

theorem affineTimeBlowupMap_generic_degree {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] :
    letI := integral_of_generic_outside L' (generic_outside_axis_center (I.comap f))
    (F).residueDegree (genericPoint (scheme L')) = f.residueDegree (genericPoint Y) := by
  let := integral_of_generic_outside L (generic_outside_axis_center I)
  let := integral_of_generic_outside L' (generic_outside_axis_center (I.comap f))
  let y := genericPoint (scheme L')
  obtain ⟨hy,dy⟩ := projection_generic_degree L' (generic_outside_axis_center (I.comap f))
  have dx := (projection_generic_degree L (generic_outside_axis_center I)).2
  have H := congrArg (fun g : scheme L' ⟶ 𝔸(PUnit.{u+1}; X) ↦ g.residueDegree y) (affineTimeBlowupMap_projection I f)
  dsimp only [y] at H
  rw [scheme_residueDegree_comp,scheme_residueDegree_comp,affineTimeBlowupMap_generic I f,hy,dx,dy,one_mul,mul_one,affineTimeMap_generic_degree f s] at H
  exact H
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

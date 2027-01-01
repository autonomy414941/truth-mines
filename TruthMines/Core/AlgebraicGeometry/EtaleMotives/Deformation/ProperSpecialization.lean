/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperPuncturedChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeFundamental

/-! # Proper functoriality of specialization to the normal cone
This includes identification of the specialization of every integral closed
subvariety with its own scheme-theoretic normal cone, with the actual generic lengths. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (I : X.IdealSheafData)
attribute [local instance] morphism_proper_of_proper coneMap_proper_of_proper
local notation "J" => I.comap f
local notation "M" => morphism f I
local notation "C" => coneMap f I
local notation "i" => globalConeInclusion I
local notation "j" => globalConeInclusion (J)
local notation "sX" => globalToOriginal I ≫ s
local notation "sY" => globalToOriginal (J) ≫ f ≫ s

/-- Fulton, §5.2: proper pushforward commutes with specialization on the intrinsic cones.
The proper morphism need not be dominant, finite, flat or equidimensional. -/
theorem specializationToNormalCone_proper (p : ℤ) (a : ChowGroup (.ofField (f ≫ s)) p) :
    properChowPushOver (C) ((i) ≫ sX) ((j) ≫ sY) (coneMap_base f s I) p
      (specializationToNormalCone (f ≫ s) (J) p a) =
    specializationToNormalCone s I p (properChowPush f s p a) := by
  obtain ⟨b,hb,hs⟩ := specializationToNormalCone_exists_lift (f ≫ s) (J) p a
  let b' := properChowPushOver (M) (sX) (sY) (morphism_over_assoc f I s) (p+1) b
  have hres := DFunLike.congr_fun (productProperPush_openRestrict f s I (p+1)) b
  have hflat := DFunLike.congr_fun (productProperPush_pullToPunctured f s I p) a
  simp only [AddMonoidHom.comp_apply] at hres hflat
  have hlift : openChowRestrict (productInclusion I s) (.ofField (sX)) (p+1) b' =
      pullToPunctured s I p (properChowPush f s p a) := hres.symm.trans ((congrArg (productProperPush f s I (p+1)) hb).trans hflat)
  rw [specializationToNormalCone_of_lift (f ≫ s) (J) p a b hb,
    specializationToNormalCone_of_lift s I p (properChowPush f s p a) b' hlift]
  exact DFunLike.congr_fun (specializeAmbientClass_proper f s I p) b

/-- In the normal cone of X, every integral closed generator V specializes to
the pushforward of the full fundamental cycle of its intrinsic cone along V∩Z.
No regularity, reduction or proper intersection assumption on V∩Z is imposed. -/
theorem specialization_integralSubscheme_intrinsic (V : IntegralSubscheme X) (p : ℤ)
    (hv : (CycleDimensionFunction.ofField s).dim (V.inclusion (genericPoint V.carrier)) = p) :
    let v := V.inclusion
    let K := I.comap v
    ∃ hc : fundamentalCycle (globalNormalCone K) ∈
           degreeCycles (.ofField (globalConeInclusion K ≫ globalToOriginal K ≫ v ≫ s)) p,
      specializationToNormalCone s I p
        (QuotientAddGroup.mk (⟨pointBasisOne X (v (genericPoint V.carrier)),
          pointBasisOne_mem_degree _ _ _ hv⟩ : degreeCycles (.ofField s) p)) =
      properChowPushOver (coneMap v I) ((i) ≫ sX)
        (globalConeInclusion K ≫ globalToOriginal K ≫ v ≫ s) (coneMap_base v s I) p
        (QuotientAddGroup.mk (⟨_,hc⟩ : degreeCycles (.ofField _) p)) := by
  dsimp only
  have h : fundamentalCycle V.carrier ∈ degreeCycles (.ofField (V.inclusion ≫ s)) p := by
    rw [fundamentalCycle_eq_pointBasisOne]
    apply pointBasisOne_mem_degree
    rw [←ofField_onClosed V.inclusion s]
    exact hv
  let a : ChowGroup (.ofField (V.inclusion ≫ s)) p := QuotientAddGroup.mk (⟨_,h⟩ : degreeCycles _ p)
  have hx : properChowPush V.inclusion s p a =
      QuotientAddGroup.mk (⟨pointBasisOne X (V.inclusion (genericPoint V.carrier)),
        pointBasisOne_mem_degree _ _ _ hv⟩ : degreeCycles (.ofField s) p) := by
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    change nativePushHom V.inclusion _ _ (fundamentalCycle V.carrier) = _
    rw [fundamentalCycle_eq_pointBasisOne,push_pointBasisOne V.inclusion
      (.ofField (V.inclusion ≫ s)) (.ofField s),field_mapCoeff_eq_residueDegree,
      residueDegree_of_surjective_stalk,one_nsmul]
  obtain ⟨hc,hc'⟩ := specializationToNormalCone_fundamental (V.inclusion ≫ s) (I.comap V.inclusion) p h
  refine ⟨hc,?_⟩
  rw [←hx,←specializationToNormalCone_proper V.inclusion s I]
  rw [hc']

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient

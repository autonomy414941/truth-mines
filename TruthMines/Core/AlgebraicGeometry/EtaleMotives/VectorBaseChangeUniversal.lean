/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorUniversalTest
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # Base change of the universal linear form on a vector bundle
The canonical Cartesian morphism of total spaces represents the adjoint
of the tautological form of the inverse-image sheaf, without flatness. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
open Projectivization Projectivization.Relative Projectivization.ChangeBase
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y T : Scheme.{u}} (f : Y ⟶ X) {E : X.Modules} {d : ℕ} (h : HasLocalFrames E d)
def baseAdjoint (p : T ⟶ Y) (a : (Scheme.Modules.pullback f).obj E ⟶ directStructure p) :
    E ⟶ directStructure (p ≫ f) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ a ≫ (Scheme.Modules.pushforwardComp p f).hom.app _

theorem baseAdjoint_injective (p : T ⟶ Y) :
    Function.Injective (baseAdjoint (E:=E) f p) := by
  intro a b z
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E (directStructure p)).injective
  exact (cancel_mono ((Scheme.Modules.pushforwardComp p f).hom.app _)).mp z

theorem baseAdjoint_on (p : T ⟶ Y) (a : (Scheme.Modules.pullback f).obj E ⟶ directStructure p)
    (U : X.Opens) (V : Y.Opens) (hv : V ≤ f ⁻¹ᵁ U) (z : Γ(E,U)) :
    T.presheaf.map (homOfLE ((Opens.map p.base).monotone hv)).op ((baseAdjoint f p a).app U z) =
      a.app V (pullSections f U V hv z) := by
  change (directStructure p).presheaf.map (homOfLE hv).op (a.app (f ⁻¹ᵁ U) (pullModuleSection f E U z)) = _
  exact (hom_on_restricted_section a hv _).symm

local notation "pulE" => VectorTotalSpace.ChangeBase.pulledModule (f:=f) (E:=E)
local notation "hF" => HasLocalFrames.pullback f h
local notation "π" => projection (pulE) d (hF)
local notation "b" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=f) h

theorem restrictForm_baseChange_generator (A : Pair f E d) (v : Γ(E,A.target.val.val)) :
    (total (pulE) d (hF)).presheaf.map (homOfLE ((Opens.map (π).base).monotone A.property)).op
      ((restrictForm h b (VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w).app A.target.val.val v) =
        generatorOn (pulE) d (hF) A.framed (pullSections f A.target.val.val A.source.val A.property v) := by
  let hu : chartDomain (pulE) d (hF) A.framed ≤ (π ≫ f) ⁻¹ᵁ A.target.val.val :=
    (Opens.map (π).base).monotone A.property
  let hv : chartDomain (pulE) d (hF) A.framed ≤ (b) ⁻¹ᵁ chartDomain E d h A.target := by
    change _ ≤ ((b) ≫ projection E d h) ⁻¹ᵁ _
    exact ((VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w).symm ▸ hu
  refine (restrictForm_on h (VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w A.target v _ hu).trans ?_
  apply (ConcreteCategory.bijective_of_isIso (chartRead (pulE) d (hF) A.framed).hom).injective
  have hc := affineChartRead_overLE b (chartIn (pulE) d (hF) A.framed) (chartIn E d h A.target)
    _ _ hv (chartRange (pulE) d (hF) A.framed) (chartRange E d h A.target) _
    (VectorTotalSpace.ChangeBase.onChart h A)
  have hz := congrArg (fun t ↦ t (generatorOn E d h A.target v)) hc
  refine hz.trans ?_
  change A.graded ((chartRead E d h A.target).hom _) = _
  rw [chartRead_generator,chartRead_generator,Pair.graded_generator]

theorem restrictForm_baseChange :
    restrictForm h b (VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w = baseAdjoint f (π) (universalForm (pulE) d (hF)) := by
  let N := directStructure (π ≫ f)
  apply Scheme.Modules.hom_ext
  intro O
  have eq : (restrictForm h b (VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w).mapPresheaf = (baseAdjoint f (π) (universalForm (pulE) d (hF))).mapPresheaf := by
    apply TopCat.Sheaf.hom_ext E.presheaf (⟨N.presheaf,N.isSheaf⟩ : TopCat.Sheaf Ab X) (isBasis_framedAffines E d h)
    intro U
    ext v
    apply TopCat.Presheaf.IsSheaf.section_ext (F := (total (pulE) d (hF)).presheaf) (total (pulE) d (hF)).sheaf.property
      (U := op ((π ≫ f) ⁻¹ᵁ U.val.val))
    intro x hx
    obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show (π) x ∈ f ⁻¹ᵁ U.val.val from hx)
    let A : Pair f E d := ⟨(⟨V,hV⟩,U),hVU⟩
    refine ⟨(π) ⁻¹ᵁ V, (Opens.map (π).base).monotone hVU,hxV,?_⟩
    have t := baseAdjoint_on f (π) (universalForm (pulE) d (hF)) U.val.val V hVU v
    rw [show (universalForm (pulE) d (hF)).app V = _ from universalForm_app (pulE) d (hF) A.framed] at t
    exact (restrictForm_baseChange_generator f h A v).trans t.symm
  exact congrArg (fun (t : E.presheaf ⟶ N.presheaf) ↦ t.app (op O)) eq
set_option maxHeartbeats 650000 in
theorem restrictForm_comp_baseChange (g : T ⟶ total (pulE) d (hF)) :
    restrictForm h (g ≫ b)
      ((Category.assoc ..).trans (congrArg (g ≫ ·) ((VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w))) =
        baseAdjoint f (g ≫ π) (restrictForm (hF) g rfl) := by
  rw [restrictForm_comp_test h b (VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w g,restrictForm_baseChange]
  apply Scheme.Modules.hom_ext
  intro W
  ext v
  rfl

theorem restrictForm_baseChange_over {p : T ⟶ Y} (g : T ⟶ total (pulE) d (hF))
    (hg : g ≫ π = p) :
    restrictForm h (g ≫ b)
      ((Category.assoc ..).trans ((congrArg (g ≫ ·) (VectorTotalSpace.ChangeBase.isPullback (f:=f) h).w).trans
         ((Category.assoc ..).symm.trans (congrArg (· ≫ f) hg)))) =
        baseAdjoint f p (restrictForm (hF) g hg) := by
  subst p
  exact restrictForm_comp_baseChange f h g

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal

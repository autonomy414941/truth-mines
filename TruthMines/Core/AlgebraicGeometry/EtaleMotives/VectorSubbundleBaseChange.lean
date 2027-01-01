/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSubbundleUniversal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBaseChangeUniversal

/-! # The geometric subbundle embedding commutes with arbitrary base change
The linear square of the genuine total-space maps follows from the universal
property, not a coordinate choice or a flatness assumption. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y T : Scheme.{u}} (a : Y ⟶ X) {E F : X.Modules} {e f : ℕ}

theorem baseAdjoint_natural (p : T ⟶ Y) (q : E ⟶ F)
    (v : (Scheme.Modules.pullback a).obj F ⟶ directStructure p) :
    baseAdjoint a p ((Scheme.Modules.pullback a).map q ≫ v) = q ≫ baseAdjoint a p v := by
  apply Scheme.Modules.hom_ext
  intro W
  ext z
  change v.app _ (((Scheme.Modules.pullback a).map q).app _ (pullModuleSection a E W z)) =
    v.app _ (pullModuleSection a F W (q.app W z))
  rw [←pullModuleSection_natural]

variable (hE : HasLocalFrames E e) (hF : HasLocalFrames F f) (q : E ⟶ F) [Epi q]
local notation "hE'" => HasLocalFrames.pullback a hE
local notation "hF'" => HasLocalFrames.pullback a hF
local notation "pF'" => projection _ f (hF')
local notation "i" => affineQuotient hE hF q
local notation "i'" => affineQuotient (hE') (hF') (CategoryTheory.Functor.map (Scheme.Modules.pullback a) q)
local notation "bE" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=a) hE
local notation "bF" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=a) hF

theorem affineQuotient_baseChange :
    i' ≫ bE = bF ≫ i := by
  have hs := affineQuotient_over (hE') (hF') ((Scheme.Modules.pullback a).map q)
  have ht := (VectorTotalSpace.ChangeBase.isPullback (f:=a) hF).w
  have h₁ := restrictForm_baseChange_over a hE (i') hs
  have h₂ := restrictForm_quotient_over hE hF q bF ht
  have h₃ := restrictForm_affineQuotient (hE') (hF') ((Scheme.Modules.pullback a).map q)
  have h₄ := restrictForm_baseChange a hF
  have w₁ : ((i') ≫ bE) ≫ projection E e hE = pF' ≫ a := by
    simp only [Category.assoc,(VectorTotalSpace.ChangeBase.isPullback (f:=a) hE).w]
    exact (Category.assoc ..).symm.trans (congrArg (· ≫ a) hs)
  have w₂ : (bF ≫ i) ≫ projection E e hE = pF' ≫ a :=
    (Category.assoc ..).trans ((congrArg (bF ≫ ·) (affineQuotient_over hE hF q)).trans ht)
  apply eq_of_restrictForm_eq hE w₁ w₂
  exact h₁.trans ((congrArg (baseAdjoint a (pF')) h₃).trans
    ((baseAdjoint_natural a (pF') q _).trans ((congrArg (q ≫ ·) h₄.symm).trans h₂.symm)))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal

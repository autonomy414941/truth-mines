/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SeparatedChowCap

/-! # Commuting first Chern operations, integrally

Stacks Project, Lemmas 42.28.1 and 42.28.3, for separated finite-type
schemes over a field. The comparison is first made on a common-affine
birational modification by moving just one Cartier representative, then
transported with generic degree one. It is an equality in the integral
Chow group, not a numerical equality. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
set_option backward.isDefEq.respectTransparency false

private theorem cast_cartier_class [IsIntegral X] (δ : CycleDimensionFunction X) (k : ℤ)
    (h : δ.dim (genericPoint X)-1 = k) (D : cartierDivisors X) :
    (h ▸ cartierChow X δ (.ofMul D)) = QuotientAddGroup.mk' _
      (⟨cartierWeilCycle X D,h ▸ cartierWeilCycle_mem X δ D⟩ : degreeCycles δ k) := by
  subst k; rfl

private theorem affine_first_classes_commute [IsIntegral X] (hX : HasFiniteAffineNeighborhoods X)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s] (k : ℤ)
    (h : (CycleDimensionFunction.ofField s).dim (genericPoint X)-1 = k+1)
    {M N : X.Modules} (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    separatedChowCap s k hN (h ▸ lineBundleChowClass (.ofField s) hM) =
      separatedChowCap s k hM (h ▸ lineBundleChowClass (.ofField s) hN) := by
  let δ := CycleDimensionFunction.ofField s
  have hh : δ.dim (genericPoint X)-2 = k := by change δ.dim _ - 1 = k+1 at h; omega
  subst k
  let a := pointFrame hM (genericPoint X)
  let b := pointFrame hN (genericPoint X)
  let E := frameSectionCartier hN b
  obtain ⟨r,hr⟩ := cartier_moveApart_of_affineNeighborhoods hX (frameSectionCartier hM a) E
  let D := frameSectionCartier hM a / principalCartier X r
  have hD : D = frameSectionCartier hM a * principalCartier X r⁻¹ := by rw [map_inv]; rfl
  have hE : E = frameSectionCartier hN b * principalCartier X 1 := by simp [E]
  have mD : lineBundleChowClass δ hM = cartierChow X δ (.ofMul D) := by
    rw [hD,cartierChow_mul_principal,lineBundleChowClass_eq_frame δ hM a]
  have mE := lineBundleChowClass_eq_frame δ hN b
  have hcD := properCartierIntersection_class δ _ (firstWeilCycle δ D) E
    (weilMeetsProperly δ D E hr) hN b 1 hE
  have hcE := properCartierIntersection_class δ _ (firstWeilCycle δ E) D
    (weilMeetsProperly δ E D fun x hx ↦ (hr x hx).symm) hM a r⁻¹ hD
  change separatedChowCap s _ hN (h ▸ lineBundleChowClass δ hM) = separatedChowCap s _ hM (h ▸ lineBundleChowClass δ hN)
  rw [mD,mE,cast_cartier_class,cast_cartier_class,separatedChowCap_mk,separatedChowCap_mk]
  exact hcD.symm.trans ((congrArg (QuotientAddGroup.mk' _) (properWeilProduct_comm s D E hr)).trans hcE)

/-- The integral Cartier commutation identity on the genuine divisor
classes of two invertible sheaves on an arbitrary integral separated
variety, including when no common affine chart exists downstairs. -/
theorem separated_first_classes_commute [IsIntegral X] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [IsSeparated s] (k : ℤ)
    (h : (CycleDimensionFunction.ofField s).dim (genericPoint X)-1 = k+1)
    {M N : X.Modules} (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    separatedChowCap s k hN (h ▸ lineBundleChowClass (.ofField s) hM) =
      separatedChowCap s k hM (h ▸ lineBundleChowClass (.ofField s) hN) := by
  obtain ⟨G,hG,hGN,p,hp,hdom,hb,hAF⟩ := exists_proper_birational_AF_model s
  let η := map_generic_of_dominant p
  let := (functionFieldMapOfGeneric p η).hom.toAlgebra
  have ed : p.residueDegree (genericPoint G) = 1 :=
    (residueDegree_generic_eq_functionField p).symm.trans (Module.finrank_of_bijective_algebraMap hb)
  have hd : (CycleDimensionFunction.ofField (p ≫ s)).dim (genericPoint G)-1 = k+1 := by
    rw [fieldDimension_birational p s η hb]; exact h
  have push {L : X.Modules} (hL : IsRankOneSchemeModule L) :
      properChowPush p s (k+1) (hd ▸ lineBundleChowClass (.ofField (p ≫ s)) (isRankOneSchemeModule_pullback p hL)) =
        (h ▸ lineBundleChowClass (.ofField s) hL) := by
    rw [proper_lineBundleChowClass p s (k+1) hd hL,dite_eq_left h,ed,one_smul]
  have transport {L F : X.Modules} (hL : IsRankOneSchemeModule L) (hF : IsRankOneSchemeModule F) :
      properChowPush p s k (separatedChowCap (p ≫ s) k (isRankOneSchemeModule_pullback p hF)
        (hd ▸ lineBundleChowClass _ (isRankOneSchemeModule_pullback p hL))) =
        separatedChowCap s k hF (h ▸ lineBundleChowClass _ hL) := by
    rw [← push hL]
    exact DFunLike.congr_fun (proper_separatedChowCap p s k hF) _
  exact (transport hM hN).symm.trans ((congrArg (properChowPush p s k)
    (affine_first_classes_commute hAF (p ≫ s) k hd (isRankOneSchemeModule_pullback p hM)
      (isRankOneSchemeModule_pullback p hN))).trans (transport hN hM))

/-- First Chern operators commute on *all* integral Chow classes in all
degrees. There is no smoothness, projectivity, or general-position assumption
on the input, and the operators are for actual invertible scheme modules. -/
theorem separatedChowCap_comm (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
    (k : ℤ) {M N : X.Modules} (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    (separatedChowCap s k hN).comp (separatedChowCap s (k+1) hM) =
      (separatedChowCap s k hM).comp (separatedChowCap s (k+1) hN) := by
  let δ := CycleDimensionFunction.ofField s
  let q := QuotientAddGroup.mk' (rationalEquivalences δ ((k+1)+1))
  let A := (separatedChowCap s k hN).comp (separatedChowCap s (k+1) hM)
  let B := (separatedChowCap s k hM).comp (separatedChowCap s (k+1) hN)
  suffices h : A.comp q = B.comp q from ChowGroup.hom_ext (fun z ↦ DFunLike.congr_fun h z)
  apply degreeHom_ext_on_points
  intro x hx
  let W := pointClosure X x
  let i := W.inclusion
  let t := i ≫ s
  have hw : (CycleDimensionFunction.ofField t).dim (genericPoint W.carrier)-1 = k+1 := by
    rw [← ofField_onClosed i s]
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = _
    rw [pointClosure_generic]; omega
  have proj {L : X.Modules} (hL : IsRankOneSchemeModule L) (z : ChowGroup (.ofField t) (k+1)) :
      separatedChowCap s k hL (properChowPush i s (k+1) z) =
        properChowPush i s k (separatedChowCap t k (isRankOneSchemeModule_pullback i hL) z) :=
    (DFunLike.congr_fun (proper_separatedChowCap i s k hL) z).symm
  change separatedChowCap s k hN (lineBundleCapCycles _ (k+1) hM _) =
    separatedChowCap s k hM (lineBundleCapCycles _ (k+1) hN _)
  rw [field_cap_point s (k+1) hM x hx,field_cap_point s (k+1) hN x hx]
  exact (proj hN _).trans ((congrArg (properChowPush i s k)
    (separated_first_classes_commute t k hw (isRankOneSchemeModule_pullback i hM)
      (isRankOneSchemeModule_pullback i hN))).trans (proj hM _).symm)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

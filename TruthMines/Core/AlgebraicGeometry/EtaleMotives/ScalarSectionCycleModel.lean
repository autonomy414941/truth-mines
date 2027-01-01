/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportBalance
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSectionSupport

/-! # The genuine zero-scheme coefficients of a scalar section -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
attribute [local instance] topOpenNonempty

theorem scalarZero_range (t : Γ(X,⊤)) :
    Set.range (sectionZeroImmersion scalarLineRankOne (scalarLineSection t)) = (X.basicOpen t : Set X)ᶜ := by
  rw [sectionZeroImmersion,Scheme.IdealSheafData.range_subschemeι,principalSectionZeroIdeal]
  change X.zeroLocus (U := ⊤) (Ideal.span {t} : Ideal Γ(X,⊤)) = _
  rw [X.zeroLocus_span,X.zeroLocus_singleton]

theorem scalarPullSection_zero_iff (j : Y ⟶ X) [QuasiCompact j] (t : Γ(X,⊤)) :
    pullModuleSection j _ ⊤ (scalarLineSection t) = 0 ↔ j.appTop t = 0 := by
  rw [← sectionZeroIdeal_le_ker j scalarLineRankOne,principalSectionZeroIdeal,globalIdeal_le_ker,
    Ideal.span_singleton_le_iff_mem]
  rfl

theorem pulled_scalar_ideal (j : Y ⟶ X) [QuasiCompact j] (t : Γ(X,⊤)) :
    sectionZeroIdeal (isRankOneSchemeModule_pullback j scalarLineRankOne) (pullModuleSection j _ ⊤ (scalarLineSection t)) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {j.appTop t}) := by
  rw [← sectionZeroIdeal_comap j scalarLineRankOne (scalarLineSection t),principalSectionZeroIdeal,globalIdeal_comap,Ideal.map_span,Set.image_singleton]

/-- For a regular scalar equation on an integral scheme, the fundamental cycle of
its whole scheme-theoretic zero divisor is the principal Weil cycle, including
at singular, nonreduced, or nontransverse intersection components. -/
theorem scalar_closedFundamental [IsIntegral X] (t : Γ(X,⊤)) (ht : t ≠ 0) :
    closedSubschemeCycle (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})) =
      principalCycle (X.germToFunctionField ⊤ t) := by
  let f := regularFunctionUnit t ht
  change _ = cartierWeilCycle X (principalCartier X f)
  symm
  apply effectiveCartier_fundamentalCycle
  intro x
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let a := X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t
  refine ⟨⟨U,hU⟩,hx,a,f,?_,?_,rfl⟩
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_span,Set.image_singleton]
  · change algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx (X.presheaf.map _ t)) = _
    rw [X.presheaf.germ_res_apply]
    exact X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial t

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

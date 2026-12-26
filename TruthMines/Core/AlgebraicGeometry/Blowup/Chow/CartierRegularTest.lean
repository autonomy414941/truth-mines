/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalTwistDescent
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RegularTestCone
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedGysin
/-! # Regularity and the zero-codimension test of a Cartier divisor

The intrinsic effective-Cartier and regular-immersion definitions both use
genuine affine equations, and are compared without reducedness. Pulling the
ideal of a closed immersion back to itself is exactly the zero ideal (not
only a closed set with full support). This is the excess-one test. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingTheory.Sequence
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem locallyRegularSequence_one_of_effective {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : IsEffectiveCartierIdeal J) : LocallyRegularSequence J 1 := by
  obtain ⟨V,hV⟩ := h
  intro z
  let i := V.idx (J.subschemeι z)
  obtain ⟨y,hy⟩ := V.covers (J.subschemeι z)
  obtain ⟨t,ht,e⟩ := hV i
  refine ⟨V.X i,V.f i,inferInstance,[t],⟨y,hy⟩,rfl,?_,?_⟩
  · exact (isWeaklyRegular_cons_iff _ _ []).mpr
      ⟨(isRegular_iff_mem_nonZeroDivisors.mpr ht).left,IsWeaklyRegular.nil _ _⟩
  · rw [Ideal.ofList_singleton]
    exact (Ideal.comap_symm (Scheme.ΓSpecIso (V.X i)).commRingCatIsoToRingEquiv).trans e

theorem exceptional_regular {X : Scheme.{u}} (I : X.IdealSheafData) :
    LocallyRegularSequence (divisorInBlowup I).ker 1 := by
  apply locallyRegularSequence_one_of_effective
  rw [divisorInBlowup_ker]
  exact exceptional_ideal_effective I

/-- Over the centre itself the scheme-theoretic inverse image has zero
ideal. This elementary fact does not need regularity. -/
theorem comap_kernel_self {X Y : Scheme.{u}} (f : Y ⟶ X) : f.ker.comap f = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← Scheme.IdealSheafData.map_bot f]
  exact Scheme.IdealSheafData.comap_map_le _ _

theorem locallyRegularSequence_bottom (X : Scheme.{u}) :
    LocallyRegularSequence (⊥ : X.IdealSheafData) 0 := by
  intro z
  let x := (⊥ : X.IdealSheafData).subschemeι z
  let i := X.affineOpenCover.idx x
  obtain ⟨y,hy⟩ := X.affineOpenCover.covers x
  refine ⟨X.affineOpenCover.X i,X.affineOpenCover.f i,inferInstance,[],⟨y,hy⟩,rfl,
    IsWeaklyRegular.nil _ _,?_⟩
  rw [Scheme.IdealSheafData.comap_bot,Ideal.ofList_nil]
  exact Ideal.comap_bot_of_injective _ (Scheme.ΓSpecIso (X.affineOpenCover.X i)).symm.commRingCatIsoToRingEquiv.injective

/-- For an arbitrary test of the identity embedding, the comparison from the
normal cone to the pulled normal bundle is an isomorphism, not a
transversality assumption. Both geometric ranks are zero. -/
theorem bottom_test_cone_iso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    IsIso (refinedConeEmbedding f ⊥ 0 (locallyRegularSequence_bottom X)) := by
  let J := (⊥ : X.IdealSheafData).comap f
  have hj : LocallyRegularSequence J 0 := by
    rw [show J = ⊥ from Scheme.IdealSheafData.comap_bot f]
    exact locallyRegularSequence_bottom Y
  let e := regularConeIso J 0 hj
  let b := refinedConeEmbedding f ⊥ 0 (locallyRegularSequence_bottom X)
  let p := pulledNormalProjection f ⊥ 0 (locallyRegularSequence_bottom X)
  have eq : b ≫ p = e.hom ≫ bundleProjection J 0 hj :=
    (refinedConeEmbedding_over f ⊥ 0 (locallyRegularSequence_bottom X)).trans (regularConeIso_over J 0 hj).symm
  have : IsIso p := VectorTotalSpace.zero_rank_isIso _ _
  have : IsIso (bundleProjection J 0 hj) := VectorTotalSpace.zero_rank_isIso _ _
  have : IsIso (b ≫ p) := by rw [eq]; infer_instance
  exact IsIso.of_isIso_comp_right b p

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

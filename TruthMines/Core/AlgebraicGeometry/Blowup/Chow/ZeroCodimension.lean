/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.CartierRegularTest
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GradedRefinedGysin
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ZeroSectionBaseGysin
/-! # Normalization for a regular immersion of codimension zero

For the zero ideal, the tested center projects isomorphically to the
test scheme, and the genuine specialization-and-normal-bundle Gysin
becomes the identity. The test may be nonreduced and nonflat. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : Y ⟶ X)
variable [_root_.AlgebraicGeometry.IsNoetherian Y] (s : Y ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "J" => ((⊥ : X.IdealSheafData).comap f)

private theorem bottom_on_fundamental [IsIntegral Y] (p : ℤ)
    (hy : fundamentalCycle Y ∈ degreeCycles (.ofField s) p) :
    properChowPush (J).subschemeι s p
      (gysinOnAt f ⊥ (J) rfl 0 (locallyRegularSequence_bottom X) s p p (by simp)
        (QuotientAddGroup.mk (⟨fundamentalCycle Y,hy⟩ : degreeCycles (.ofField s) p))) =
    QuotientAddGroup.mk (⟨fundamentalCycle Y,hy⟩ : degreeCycles (.ofField s) p) := by
  let : IsIso (refinedConeEmbedding f ⊥ 0 (locallyRegularSequence_bottom X)) :=
    bottom_test_cone_iso f
  let : IsIso (J).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr (Scheme.IdealSheafData.comap_bot f)
  have norm (t : ℤ) (et : t=p+((0:ℕ):ℤ))
      (ht : fundamentalCycle Y ∈ degreeCycles (.ofField s) t) :
      ∃ hw : fundamentalCycle (J).subscheme ∈ degreeCycles (.ofField ((J).subschemeι ≫ s)) p,
        gysinOnAt f ⊥ (J) rfl 0 (locallyRegularSequence_bottom X) s p t et
          (QuotientAddGroup.mk (⟨fundamentalCycle Y,ht⟩ : degreeCycles (.ofField s) t)) =
            QuotientAddGroup.mk (⟨fundamentalCycle (J).subscheme,hw⟩ : degreeCycles _ p) := by
    subst t
    exact refinedGysin_fundamental_of_integral f ⊥ 0 (locallyRegularSequence_bottom X) s p ht
  obtain ⟨hw,hg⟩ := norm p (by simp) hy
  rw [hg]
  exact ZeroSection.iso_push_fundamental (J).subschemeι s _ rfl p hy hw

private theorem bottom_on_closed (W : IntegralSubscheme Y) (p : ℤ)
    (hw : fundamentalCycle W.carrier ∈ degreeCycles (.ofField (W.inclusion ≫ s)) p) :
    let a : ChowGroup (.ofField (W.inclusion ≫ s)) p :=
      QuotientAddGroup.mk (⟨fundamentalCycle W.carrier,hw⟩ : degreeCycles _ p)
    properChowPush (J).subschemeι s p (gysinOnAt f ⊥ (J) rfl 0
      (locallyRegularSequence_bottom X) s p p (by simp) (properChowPush W.inclusion s p a)) =
        properChowPush W.inclusion s p a := by
  let i := W.inclusion
  let K := (⊥ : X.IdealSheafData).comap (i ≫ f)
  let w := testCenterMap i f (⊥ : X.IdealSheafData)
  let a : ChowGroup (.ofField (i ≫ s)) p := QuotientAddGroup.mk (⟨_,hw⟩ : degreeCycles _ p)
  let : IsProper w := testCenter_proper i f ⊥
  have G (t : ℤ) (et : t=p+((0:ℕ):ℤ)) (a' : ChowGroup (.ofField (i ≫ s)) t) :
      properChowPushOver w ((J).subschemeι ≫ s) (K.subschemeι ≫ i ≫ s)
        (testCenter_field i f ⊥ s) p
          (gysinOnAt (i ≫ f) ⊥ K rfl 0 (locallyRegularSequence_bottom X) (i ≫ s) p t et a') =
      gysinOnAt f ⊥ (J) rfl 0 (locallyRegularSequence_bottom X) s p t et (properChowPush i s t a') := by
    subst t
    exact refinedGysin_proper i f ⊥ 0 (locallyRegularSequence_bottom X) s p a'
  change properChowPush (J).subschemeι s p (gysinOnAt f ⊥ (J) rfl 0
    (locallyRegularSequence_bottom X) s p p (by simp) (properChowPush i s p a)) = properChowPush i s p a
  rw [←G p (by simp) a]
  have H := properSquare w (J).subschemeι K.subschemeι i (testCenter_ambient i f ⊥)
    (K.subschemeι ≫ i ≫ s) ((J).subschemeι ≫ s) (i ≫ s) s (testCenter_field i f ⊥ s)
    rfl rfl rfl p
  exact (DFunLike.congr_fun H _).trans (congrArg (properChowPush i s p)
    (bottom_on_fundamental (i ≫ f) (i ≫ s) p hw))

/-- Under the isomorphism from the actual center of the zero test,
the codimension-zero refined Gysin is the identity in every degree. -/
theorem bottom_refinedGysin_identity (p : ℤ) :
    (properChowPush (J).subschemeι s p).comp
      (gysinOnAt f ⊥ (J) rfl 0 (locallyRegularSequence_bottom X) s p p (by simp)) =
        AddMonoidHom.id _ := by
  apply ChowGroup.hom_ext
  let Φ := (properChowPush (J).subschemeι s p).comp
    (gysinOnAt f ⊥ (J) rfl 0 (locallyRegularSequence_bottom X) s p p (by simp))
  let H := QuotientAddGroup.mk' (rationalEquivalences (.ofField s) p)
  have eq : Φ.comp H = H := by
    apply degreeHom_ext_on_points
    intro x hx
    let W := pointClosure Y x
    have hd : (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim (genericPoint W.carrier) = p := by
      rw [←ofField_onClosed W.inclusion s]
      change (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier)) = p
      simpa only [W,pointClosure_generic] using hx
    have hw : fundamentalCycle W.carrier ∈ degreeCycles (.ofField (W.inclusion ≫ s)) p := by
      rw [fundamentalCycle_eq_pointBasisOne]
      exact pointBasisOne_mem_degree _ _ _ hd
    let a : ChowGroup (.ofField (W.inclusion ≫ s)) p :=
      QuotientAddGroup.mk (⟨fundamentalCycle W.carrier,hw⟩ : degreeCycles _ p)
    have hi : properChowPush W.inclusion s p a =
        H ⟨pointBasisOne Y x,pointBasisOne_mem_degree _ _ _ hx⟩ := by
      apply congrArg (QuotientAddGroup.mk' _)
      apply Subtype.ext
      change nativePushHom W.inclusion _ _ (fundamentalCycle W.carrier) = pointBasisOne Y x
      rw [fundamentalCycle_eq_pointBasisOne,push_pointBasisOne W.inclusion
        (.ofField (W.inclusion ≫ s)) (.ofField s),field_mapCoeff_eq_residueDegree,
        residueDegree_of_surjective_stalk,one_nsmul,pointClosure_generic]
    change Φ (H _) = H _
    rw [←hi]
    exact bottom_on_closed f s W p hw
  intro a
  exact DFunLike.congr_fun eq a

end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

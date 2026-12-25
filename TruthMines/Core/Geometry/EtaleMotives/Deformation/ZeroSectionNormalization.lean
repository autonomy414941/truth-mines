/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ZeroSectionBaseGysin
public import TruthMines.Core.Geometry.EtaleMotives.ProperFlatChowSquare

/-! # Fulton's normalization for the zero section of a vector bundle
On the Chow group of the entire vector bundle, the genuine codimension-r
refined Gysin of its zero section is inverse to geometric flat pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ZeroSection
open Projectivization VectorTotalSpace ChowPush ChangeAmbient
@[expose] public noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable {k : Type u} [Field k] {B : Scheme.{u}} [AlgebraicGeometry.IsNoetherian B]
variable (E : B.Modules) (r : ℕ) (h : HasLocalFrames E r)
variable (s : B ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "V₀" => total E r h
local notation "p₀" => VectorTotalSpace.projection E r h
local notation "I₀" => Scheme.Hom.ker (affineZero E r h)
local notation "J₀" => Scheme.IdealSheafData.comap (I₀) (𝟙 (V₀))

/-- The zero-section Gysin map with its inverse-image centre identified with
the original base via the bundle projection. -/
def gysin (p : ℤ) : ChowGroup (.ofField ((p₀) ≫ s)) (p+r) →+ ChowGroup (.ofField s) p :=
  toBaseGysin E r h E h (𝟙 _) (Scheme.IdealSheafData.comap_id _) s p

private theorem normalization_on_subscheme (W : IntegralSubscheme B) (p : ℤ)
    (hw : fundamentalCycle W.carrier ∈ degreeCycles (.ofField (W.inclusion ≫ s)) p) :
    let a : ChowGroup (.ofField (W.inclusion ≫ s)) p := QuotientAddGroup.mk (⟨_,hw⟩ : degreeCycles _ p)
    gysin E r h s p (chowFlatPull (p₀) s (pureFibers E r h) p (properChowPush W.inclusion s p a)) =
      properChowPush W.inclusion s p a := by
  dsimp only
  let i := W.inclusion
  let F := VectorTotalSpace.ChangeBase.pulledModule (f:=i) (E:=E)
  let hF : HasLocalFrames F r := HasLocalFrames.pullback i h
  let P := VectorTotalSpace.projection F r hF
  let g := VectorTotalSpace.ChangeBase.baseChangeMap (f:=i) h
  let sq : IsPullback g P (p₀) i := VectorTotalSpace.ChangeBase.isPullback (f:=i) h
  have : IsProper g := MorphismProperty.of_isPullback sq.flip (inferInstance : IsProper i)
  let K := (I₀).comap (g ≫ 𝟙 (V₀))
  let b := (J₀).subschemeι ≫ (p₀)
  let b' := K.subschemeι ≫ P
  let w := testCenterMap g (𝟙 (V₀)) (I₀)
  have eqK : K = (affineZero F r hF).ker := by
    dsimp only [K]; rw [Category.comp_id]; exact zeroIdeal_baseChange i E r h
  have ib : IsIso b := centerProjection_isIso E r h E h (𝟙 _) (Scheme.IdealSheafData.comap_id _)
  have ib' : IsIso b' := centerProjection_isIso E r h F hF (g ≫ 𝟙 _) eqK
  have : IsProper w := testCenter_proper g (𝟙 _) (I₀)
  let a : ChowGroup (.ofField (i ≫ s)) p := QuotientAddGroup.mk (⟨_,hw⟩ : degreeCycles _ p)
  have over : P ≫ i ≫ s = g ≫ (p₀) ≫ s := (sq.w_assoc s).symm
  let v := g ≫ (p₀) ≫ s
  have hx := DFunLike.congr_fun (properFlat_chow_square sq s (pureFibers E r h) p) a
  let x := fiberPullGradedCompatible P (i ≫ s) v over (pureFibers F r hF) p (p+r) rfl
    (⟨_,hw⟩ : degreeCycles (.ofField (i ≫ s)) p)
  have hv : fundamentalCycle (total F r hF) ∈ degreeCycles (.ofField v) (p+r) := by
    rw [←fiberPullCycle_fundamental P]
    exact x.property
  let ax : ChowGroup (.ofField v) (p+r) := QuotientAddGroup.mk (⟨_,hv⟩ : degreeCycles _ (p+r))
  have ha : fieldFlatChowPull P (i ≫ s) v over (pureFibers F r hF) p (p+r) rfl a = ax := by
    apply congrArg (QuotientAddGroup.mk' _); apply Subtype.ext
    exact fiberPullCycle_fundamental P
  change (properChowPush g ((p₀) ≫ s) (p+r))
    (fieldFlatChowPull P (i ≫ s) v over (pureFibers F r hF) p (p+r) rfl a) =
    chowFlatPull (p₀) s (pureFibers E r h) p (properChowPush i s p a) at hx
  rw [ha] at hx
  obtain ⟨hc,hg⟩ := gysin_total_fundamental E r h F hF (g ≫ 𝟙 _) eqK v p hv
  have H := refinedGysin_proper g (𝟙 _) (I₀) r (affineZero_regularSequence E r h) ((p₀) ≫ s) p ax
  have D : w ≫ b = b' ≫ i := by
    dsimp only [w,b,b']
    rw [testCenter_ambient_assoc,Category.assoc,sq.w]
  have D' : b' ≫ i ≫ s = K.subschemeι ≫ v := by
    dsimp only [b',v]; rw [Category.assoc,over]
  have Q := DFunLike.congr_fun (properSquare w b b' i D
    (K.subschemeι ≫ v) ((J₀).subschemeι ≫ (p₀) ≫ s) (i ≫ s) s
    (testCenter_field g (𝟙 _) (I₀) ((p₀) ≫ s)) (Category.assoc ..) D' rfl p)
    (QuotientAddGroup.mk (⟨fundamentalCycle K.subscheme,hc⟩ : degreeCycles _ p))
  have S := iso_push_fundamental b' (i ≫ s) _ D' p hw hc
  change gysin E r h s p (chowFlatPull (p₀) s (pureFibers E r h) p (properChowPush i s p a)) = _
  rw [←hx]
  simp only [gysin,toBaseGysin,AddMonoidHom.comp_apply,←H] 
  rw [hg]
  exact Q.trans (congrArg (properChowPush i s p) S)

/-- On every Chow class of any separated scheme of finite type over a field,
actual zero-section Gysin is a left inverse to geometric flat pullback. -/
theorem gysin_flatPull (p : ℤ) :
    (gysin E r h s p).comp (chowFlatPull (p₀) s (pureFibers E r h) p) = AddMonoidHom.id _ := by
  apply ChowGroup.hom_ext
  let G := (gysin E r h s p).comp (chowFlatPull (p₀) s (pureFibers E r h) p)
  let H := QuotientAddGroup.mk' (rationalEquivalences (.ofField s) p)
  have eq : G.comp H = H := by
    apply degreeHom_ext_on_points
    intro x hx
    let W := pointClosure B x
    have d : (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim (genericPoint W.carrier) = p := by
      rw [←ofField_onClosed W.inclusion s]
      change (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier)) = p
      simpa only [W,pointClosure_generic] using hx
    have hf : fundamentalCycle W.carrier ∈ degreeCycles (.ofField (W.inclusion ≫ s)) p := by
      rw [fundamentalCycle_eq_pointBasisOne]
      exact pointBasisOne_mem_degree _ _ _ d
    let a : ChowGroup (.ofField (W.inclusion ≫ s)) p := (QuotientAddGroup.mk (⟨fundamentalCycle W.carrier,hf⟩ : degreeCycles (.ofField (W.inclusion ≫ s)) p))
    have push : properChowPush W.inclusion s p a =
        H ⟨pointBasisOne B x,pointBasisOne_mem_degree _ _ _ hx⟩ := by
      apply congrArg (QuotientAddGroup.mk' _)
      apply Subtype.ext
      change nativePushHom W.inclusion _ _ (fundamentalCycle W.carrier) = pointBasisOne B x
      rw [fundamentalCycle_eq_pointBasisOne,push_pointBasisOne W.inclusion
        (.ofField (W.inclusion ≫ s)) (.ofField s),field_mapCoeff_eq_residueDegree,
        residueDegree_of_surjective_stalk,one_nsmul,pointClosure_generic]
    change G (H _) = H _
    rw [←push]
    exact normalization_on_subscheme E r h s W p hf
  intro c
  exact DFunLike.congr_fun eq c

/-- Fulton, §6.2: refined Gysin of the geometric zero section is the inverse of
vector-bundle homotopy, not merely on the image of the zero section's push. -/
theorem gysin_eq_inverse_homotopy (p : ℤ) :
    gysin E r h s p = (chowHomotopy E s r h p).symm.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := (chowHomotopy E s r h p).surjective a
  exact (DFunLike.congr_fun (gysin_flatPull E r h s p) b).trans
    ((chowHomotopy E s r h p).symm_apply_apply b).symm

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ZeroSection

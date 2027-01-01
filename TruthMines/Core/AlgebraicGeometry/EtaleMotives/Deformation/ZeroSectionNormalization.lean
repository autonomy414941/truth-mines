/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ZeroSectionBaseGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFlatChowSquare
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorZeroSelfIntersection

/-! # Fulton's normalization for the zero section of a vector bundle
On the Chow group of the entire vector bundle, the genuine codimension-r
refined Gysin of its zero section is inverse to geometric flat pullback. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ZeroSection
open Projectivization Projectivization.Relative ProjectiveSpace VectorTotalSpace ChowPush ChangeAmbient
@[expose] public noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable {k : Type u} [Field k] {B : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian B]
variable (E : B.Modules) (r : ℕ) (h : HasLocalFrames E r)
variable (s : B ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "V₀" => total E r h
local notation "p₀" => VectorTotalSpace.projection E r h

/-- The zero-section Gysin map with its inverse-image centre identified with
the original base via the bundle projection. -/
def gysin (p : ℤ) : ChowGroup (.ofField ((p₀) ≫ s)) (p+r) →+ ChowGroup (.ofField s) p :=
  toBaseGysin E r h E h (𝟙 _) (Scheme.IdealSheafData.comap_id _) s p

variable {A : Scheme.{u}} (G : A.Modules) (hG : HasLocalFrames G r)
variable (t₀ : total E r h ⟶ total G r hG)
local notation "I₀" => Scheme.Hom.ker (affineZero G r hG)
local notation "J₀" => Scheme.IdealSheafData.comap (I₀) t₀
variable (hw₀ : (affineZero G r hG).ker.comap t₀ = (affineZero E r h).ker)

private theorem normalization_on_subscheme (W : IntegralSubscheme B) (p : ℤ)
    (hw : fundamentalCycle W.carrier ∈ degreeCycles (.ofField (W.inclusion ≫ s)) p) :
    let a : ChowGroup (.ofField (W.inclusion ≫ s)) p := QuotientAddGroup.mk (⟨_,hw⟩ : degreeCycles _ p)
    toBaseGysin (B:=A) (W:=B) G r hG E h t₀ hw₀ s p (chowFlatPull (p₀) s (pureFibers E r h) p (properChowPush W.inclusion s p a)) =
      properChowPush W.inclusion s p a := by
  dsimp only
  let i := W.inclusion
  let F := VectorTotalSpace.ChangeBase.pulledModule (f:=i) (E:=E)
  let hF : HasLocalFrames F r := HasLocalFrames.pullback i h
  let P := VectorTotalSpace.projection F r hF
  let g := VectorTotalSpace.ChangeBase.baseChangeMap (f:=i) h
  let sq : IsPullback g P (p₀) i := VectorTotalSpace.ChangeBase.isPullback (f:=i) h
  have : IsProper g := MorphismProperty.of_isPullback sq.flip (inferInstance : IsProper i)
  let K := (I₀).comap (g ≫ t₀)
  let b := (J₀).subschemeι ≫ (p₀)
  let b' := K.subschemeι ≫ P
  let w := testCenterMap g t₀ (I₀)
  have eqK : K = (affineZero F r hF).ker := by
    dsimp only [K]; rw [Scheme.IdealSheafData.comap_comp,hw₀]; exact zeroIdeal_baseChange i E r h
  have ib : IsIso b := centerProjection_isIso G r hG E h t₀ hw₀
  have ib' : IsIso b' := centerProjection_isIso G r hG F hF (g ≫ t₀) eqK
  have : IsProper w := testCenter_proper g t₀ (I₀)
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
  obtain ⟨hc,hg⟩ := gysin_total_fundamental G r hG F hF (g ≫ t₀) eqK v p hv
  have H := refinedGysin_proper g t₀ (I₀) r (affineZero_regularSequence G r hG) ((p₀) ≫ s) p ax
  have D : w ≫ b = b' ≫ i := by
    dsimp only [w,b,b']
    rw [testCenter_ambient_assoc,Category.assoc,sq.w]
  have D' : b' ≫ i ≫ s = K.subschemeι ≫ v := by
    dsimp only [b',v]; rw [Category.assoc,over]
  have Q := DFunLike.congr_fun (properSquare w b b' i D
    (K.subschemeι ≫ v) ((J₀).subschemeι ≫ (p₀) ≫ s) (i ≫ s) s
    (testCenter_field g t₀ (I₀) ((p₀) ≫ s)) (Category.assoc ..) D' rfl p)
    (QuotientAddGroup.mk (⟨fundamentalCycle K.subscheme,hc⟩ : degreeCycles _ p))
  have S := iso_push_fundamental b' (i ≫ s) _ D' p hw hc
  change toBaseGysin (B:=A) (W:=B) G r hG E h t₀ hw₀ s p (chowFlatPull (p₀) s (pureFibers E r h) p (properChowPush i s p a)) = _
  rw [←hx]
  simp only [toBaseGysin,AddMonoidHom.comp_apply,←H]
  rw [hg]
  exact Q.trans (congrArg (properChowPush i s p) S)

/-- On every Chow class of any separated scheme of finite type over a field,
actual zero-section Gysin is a left inverse to geometric flat pullback. -/
theorem toBaseGysin_flatPull (p : ℤ) :
    (toBaseGysin (B:=A) (W:=B) G r hG E h t₀ hw₀ s p).comp (chowFlatPull (p₀) s (pureFibers E r h) p) = AddMonoidHom.id _ := by
  apply ChowGroup.hom_ext
  let Φ := (toBaseGysin (B:=A) (W:=B) G r hG E h t₀ hw₀ s p).comp (chowFlatPull (p₀) s (pureFibers E r h) p)
  let H := QuotientAddGroup.mk' (rationalEquivalences (.ofField s) p)
  have eq : Φ.comp H = H := by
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
    change Φ (H _) = H _
    rw [←push]
    exact normalization_on_subscheme E r h s G hG t₀ hw₀ W p hf
  intro c
  exact DFunLike.congr_fun eq c

/-- For an arbitrary map of bundle total spaces whose scheme-theoretic zero locus
is the source zero section, the refined zero-section map in every Chow degree equals
the inverse of bundle homotopy. No field structure is needed on the original base. -/
theorem toBaseGysin_eq_inverse_homotopy (p : ℤ) :
    toBaseGysin (B:=A) (W:=B) G r hG E h t₀ hw₀ s p = (chowHomotopy E s r h p).symm.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := (chowHomotopy E s r h p).surjective a
  exact (DFunLike.congr_fun (toBaseGysin_flatPull E r h s G hG t₀ hw₀ p) b).trans
    ((chowHomotopy E s r h p).symm_apply_apply b).symm

/-- Identity test: this is the ordinary zero-section formula, without
an auxiliary test square or any hypothesis on the normal cone. -/
theorem gysin_eq_inverse_homotopy (p : ℤ) :
    gysin E r h s p = (chowHomotopy E s r h p).symm.toAddMonoidHom :=
  toBaseGysin_eq_inverse_homotopy E r h s E h (𝟙 _) (Scheme.IdealSheafData.comap_id _) p

/-- Example 3.3.2 in the total-space convention Spec Sym E: applying the
actual refined Gysin after proper push by zero is the signed top Chern action. -/
theorem gysin_zero_push (p : ℤ) (a : fieldChow s (p+r)) :
    gysin E r h s p (properChowPushOver (affineZero E r h) ((p₀) ≫ s) s
      ((affineZero_over_assoc E r h s).trans (Category.id_comp s)) (p+r) a) =
      ((-1:ℤ)^r) • cast (congrArg (fieldChow s) (show (p+(r:ℤ))-r = p by omega))
        (Projectivization.Relative.chowChern E s r h r (p+r) a) := by
  rw [gysin_eq_inverse_homotopy]
  exact zeroSection_selfIntersection E s r h p a

section BaseChange
variable {A' B' : Scheme.{u}} (f : B' ⟶ A') (G' : A'.Modules)
  (d : ℕ) (eG : HasLocalFrames G' d)
variable (s' : B' ⟶ Spec (.of k)) [LocallyOfFiniteType s'] [QuasiCompact s'] [IsSeparated s']

/-- Under every base change of vector bundles, refined Gysin for the original
zero section is inverse to flat pullback along the new bundle projection.
The base change need not be flat; the centre hypothesis is proved, not assumed. -/
theorem baseChange_gysin_eq_inverse (p : ℤ) :
    letI := noetherianOverField s'
    let F := VectorTotalSpace.ChangeBase.pulledModule (f:=f) (E:=G')
    let hF := HasLocalFrames.pullback f eG
    toBaseGysin (B:=A') (W:=B') G' d eG F hF
      (VectorTotalSpace.ChangeBase.baseChangeMap (f:=f) eG) (zeroIdeal_baseChange f G' d eG) s' p =
        (chowHomotopy F s' d hF p).symm.toAddMonoidHom := by
  have := noetherianOverField s'
  exact toBaseGysin_eq_inverse_homotopy _ d _ s' G' eG _ (zeroIdeal_baseChange f G' d eG) p
end BaseChange

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ZeroSection

/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliInterchange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperRefinedGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.OrderedConeGeometry

/-! # Intrinsic field-graded proper pushforward in the Vistoli equivalence -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k]
theorem closedCompatible_eq_properOver {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : i ≫ s=t) (p : ℤ)
    (hd : ∀ x, (CycleDimensionFunction.ofField s).dim (i x) = (CycleDimensionFunction.ofField t).dim x) :
    closedChowPushCompatible i (.ofField t) (.ofField s) p hd = properChowPushOver i s t e p := by
  subst t
  apply ChowGroup.hom_ext
  intro z
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ z.val =
    AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim (CycleDimensionFunction.ofField s).dim z.val
  exact (closedCyclePush_eq_extend i (CycleDimensionFunction.ofField s).dim z.val).symm.trans
    (congrArg (fun D : X → ℤ ↦ AlgebraicCycle.map i D (CycleDimensionFunction.ofField s).dim z.val) (funext hd))

theorem field_closed_regraded {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : i ≫ s=t) (p : ℤ)
    (δ : CycleDimensionFunction Y) (hY : δ = .ofField s) (hX : δ.onClosed i = .ofField t) :
    (specializationChowRegrade hY p).comp
        ((closedChowPush i δ p).comp (specializationChowRegrade hX.symm p)) =
      properChowPushOver i s t e p := by
  subst δ
  have hd : ∀ x, (CycleDimensionFunction.ofField s).dim (i x) = (CycleDimensionFunction.ofField t).dim x :=
    fun x ↦ congrArg (fun D : CycleDimensionFunction X ↦ D.dim x) hX
  rw [←closedCompatible_eq_properOver i s t e p hd]
  have compat (D : CycleDimensionFunction X) (he : (CycleDimensionFunction.ofField s).onClosed i = D) :
      (closedChowPush i (.ofField s) p).comp (specializationChowRegrade he.symm p) =
      closedChowPushCompatible i D (.ofField s) p
        (fun x ↦ congrArg (fun G : CycleDimensionFunction X ↦ G.dim x) he) := by
    subst D
    rfl
  exact compat _ hX
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## The two-cone identity expressed in ordinary, field-graded proper pushforwards -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChowPush ChangeAmbient Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "iA" => globalConeInclusion A
local notation "iB" => globalConeInclusion B
local notation "qB" => (iB) ≫ (pB)
local notation "qA" => (iA) ≫ (pA)
local notation "K" => A.comap (qB)
local notation "v" => vistoliIteratedConeInclusion A B
local notation "c" => vistoliCornerInclusion A B
local notation "w" => pullback.fst (pA) (pB) ≫ (pA) ≫ s
local notation "sT" => globalConeInclusion (K) ≫ globalToOriginal (K) ≫ (qB) ≫ s
local notation "sP" => (c) ≫ (w)
theorem vistoliIteration_over :
    (v) ≫ (sP) = (sT) := by
  rw [←Category.assoc,vistoliIteratedConeInclusion_over,Category.assoc,Category.assoc,
    vistoliFace_base,vistoliFaceComparison_snd_assoc]
theorem vistoliNormalize_push_eq_proper (n : ℤ) :
    (vistoliNormalizeCorner s A B n).comp (vistoliPushIteratedCone s A B n) =
      properChowPushOver (v) (sP) (sT) (vistoliIteration_over s A B) n :=
  field_closed_regraded (v) (sP) (sT) (vistoliIteration_over s A B) n _
    (vistoliFaceTowerDim s A B) (vistoliIteratedCornerDim s A B)
theorem vistoliCornerSwap_over :
   (pullbackSymmetry (qA) (qB)).hom ≫ vistoliCornerInclusion B A ≫
     pullback.fst (pB) (pA) ≫ (pB) ≫ s = (sP) := by
  rw [←vistoliSwap_corner_over_assoc,vistoliSwap_base]
theorem vistoliSwap_eq_proper (n : ℤ) :
    vistoliSwapCornerChow s A B n =
      properChowPushOver (pullbackSymmetry (qA) (qB)).hom
        (vistoliCornerInclusion B A ≫ pullback.fst (pB) (pA) ≫ (pB) ≫ s) (sP)
        (vistoliCornerSwap_over s A B) n :=
  closedCompatible_eq_properOver _ _ _ _ _ (vistoliSwap_corner_dim s A B)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## The unchanged specialization under reassociation of the scheme-theoretic test -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian S]
  (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
theorem specialization_compatible_push {V : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian V]
    (v : V ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    {D F : S.IdealSheafData} (w : D=F)
    (i : globalNormalCone D ⟶ V) (j : globalNormalCone F ⟶ V) [IsProper i] [IsProper j]
    (hi : i ≫ v = globalConeInclusion D ≫ globalToOriginal D ≫ s)
    (hj : j ≫ v = globalConeInclusion F ≫ globalToOriginal F ≫ s)
    (he : i = eqToHom (congrArg globalNormalCone w) ≫ j)
    (p : ℤ) (x : ChowGroup (.ofField s) p) :
    properChowPushOver i v _ hi p (specializationToNormalCone s D p x) =
      properChowPushOver j v _ hj p (specializationToNormalCone s F p x) := by
  subst F
  simpa only [eqToHom_refl,Category.id_comp] using congrArg
    (fun q => q (specializationToNormalCone s D p x))
    (properPushOver_congr (by simpa using he) v _ hi hj p)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Interchange in the Chow group of the pair of pulled original normal bundles -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y S : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian S]
  (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "nA" => refinedNormalOver f I r hr
local notation "nB" => refinedNormalOver g J d hd
local notation "qA" => globalConeInclusion (a) ≫ globalToOriginal (a)
local notation "qB" => globalConeInclusion (b) ≫ globalToOriginal (b)
local notation "z" => refinedCornerEmbedding f I r hr g J d hd
local notation "cAB" => vistoliCornerInclusion a b
local notation "cBA" => vistoliCornerInclusion b a
local notation "sA" => pullback.fst (globalToOriginal a) (globalToOriginal b) ≫ globalToOriginal a ≫ s
local notation "sB" => pullback.fst (globalToOriginal b) (globalToOriginal a) ≫ globalToOriginal b ≫ s
local notation "iA" => (a).subschemeι
local notation "iB" => (b).subschemeι
local notation "tA" => refinedPairProjection f I r hr g J d hd ≫ pullback.fst iA iB ≫ iA ≫ s
local notation "tB" => refinedPairProjection g J d hd f I r hr ≫ pullback.fst iB iA ≫ iB ≫ s
local notation "σ" => (pullbackSymmetry nA nB).hom
local notation "τ" => (pullbackSymmetry qA qB).hom
theorem refinedCorner_field : z ≫ tA = cAB ≫ sA := by
  simp only [refinedPairProjection_fst_assoc,refinedCornerEmbedding_fst_assoc,vistoliCornerInclusion_fst_assoc]
  apply congrArg (pullback.fst qA qB ≫ ·)
  simpa only [Category.assoc,refinedNormalOver] using refinedConeEmbedding_ambient_assoc f I r hr s
theorem refinedBundleSwap_field : σ ≫ tB = tA := by
  exact pairSwap_field s f I r hr g J d hd
/-- View the actual iterated specialization on the common product of conormal-dual
vector bundles, without asserting that either test cone is that vector bundle. -/
def jointBundleSpecialization (n : ℤ) : ChowGroup (.ofField s) n →+ ChowGroup (.ofField tA) n :=
  (properChowPushOver z tA (cAB ≫ sA) (refinedCorner_field s f I r hr g J d hd) n).comp
    (vistoliCommonSpecialization s a b n)
theorem jointBundleSpecialization_swap (n : ℤ) (x : ChowGroup (.ofField s) n) :
    properChowPushOver σ tB tA (refinedBundleSwap_field s f I r hr g J d hd) n
      (jointBundleSpecialization s f I r hr g J d hd n x) =
    jointBundleSpecialization s g J d hd f I r hr n x := by
  have H := DFunLike.congr_fun
    (properSquare z σ τ (refinedCornerEmbedding g J d hd f I r hr)
      (refinedCornerEmbedding_swap f I r hr g J d hd) (cAB ≫ sA) tA (cBA ≫ sB) tB
      (refinedCorner_field s f I r hr g J d hd) (refinedBundleSwap_field s f I r hr g J d hd)
      (vistoliCornerSwap_over s a b) (refinedCorner_field s g J d hd f I r hr) n)
    (vistoliCommonSpecialization s a b n x)
  simp only [AddMonoidHom.comp_apply,←vistoliSwap_eq_proper,vistoliCommonSpecialization_swap] at H
  exact H
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

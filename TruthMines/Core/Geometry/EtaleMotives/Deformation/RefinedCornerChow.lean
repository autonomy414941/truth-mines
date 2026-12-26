/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedPairSwap
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VistoliIntrinsicPush
/-! # Interchange in the Chow group of the pair of pulled original normal bundles -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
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
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

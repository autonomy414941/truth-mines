/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedSpecializationTransport
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedFlatComparison
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedDoubleBundleValue
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedCornerChow
/-! # Both normal-bundle pulls of the ordered refined intersection give the intrinsic Vistoli class -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChowPush ChangeAmbient Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
  (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
  testCenter_flat testCenter_lft testCenter_qc
local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "iA" => (a).subschemeι
local notation "iB" => (b).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "eB" => refinedConeEmbedding g J d hd
local notation "qB" => globalConeInclusion (b) ≫ globalToOriginal (b)
local notation "fB" => iB ≫ f
local notation "fN" => pB ≫ fB
local notation "fC" => eB ≫ fN
local notation "KL" => I.comap fC
local notation "KR" => (a).comap qB
local notation "D" => eqToHom (congrArg globalNormalCone (orderedCone_inputIdeal f I g J d hd))
local notation "ie" => refinedConeEmbedding fC I r hr
local notation "uMap" => testBundleMap eB fN I r hr
local notation "e" => orderedBundleModel f I r hr g J d hd
local notation "v" => vistoliIteratedConeInclusion (a) (b)
local notation "z" => refinedCornerEmbedding f I r hr g J d hd
local notation "o" => orderedCenterToCommon f I g J
local notation "P" => refinedPairProjection f I r hr g J d hd
local notation "π" => pulledNormalProjection fN I r hr
local notation "π'" => pulledNormalProjection fC I r hr
local notation "sB" => iB ≫ s
local notation "sN" => pB ≫ sB
local notation "sC" => globalConeInclusion (b) ≫ globalToOriginal (b) ≫ s
local notation "sR" => pullback.fst iA iB ≫ iA ≫ s
local notation "tR" => P ≫ sR
local notation "sW'" => (I.comap fN).subschemeι ≫ sN
local notation "sO" => (I.comap fC).subschemeι ≫ sC
local notation "sI" => globalConeInclusion KL ≫ globalToOriginal KL ≫ sC
local notation "sJ" => globalConeInclusion KR ≫ globalToOriginal KR ≫ sC
local notation "sM" => vistoliCornerInclusion (a) (b) ≫ pullback.fst (globalToOriginal (a)) (globalToOriginal (b)) ≫ globalToOriginal (a) ≫ s
local notation "he" => orderedBundle_field s f I r hr g J d hd
local notation "hu" => testBundle_fieldCompatible eB fN I r hr sN sC (refinedConeEmbedding_over_field g J d hd s)
local notation "hi" => refinedConeEmbedding_over_field fC I r hr sC
local notation "hv" => vistoliIteration_over s (a) (b)
local notation "hz" => refinedCorner_field s f I r hr g J d hd
local instance : AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)

set_option maxHeartbeats 700000 in
theorem orderedCone_push_value (n : ℤ) (x : ChowGroup (.ofField s) n) :
    properChowPushOver (e).hom tR (π ≫ sW') he n
      (properChowPushOver uMap (π ≫ sW') (π' ≫ sO) hu n
        (coneClassInNormalBundle fC I r hr sC n (specializationToNormalCone s (b) n x))) =
      jointBundleSpecialization s f I r hr g J d hd n x := by
  let y := specializationToNormalCone s (b) n x
  have h₁ : (uMap ≫ (e).hom) ≫ tR = π' ≫ sO := (Category.assoc ..).trans
    ((congrArg (uMap ≫ ·) he).trans hu)
  have h₂ : (ie ≫ uMap ≫ (e).hom) ≫ tR = sI := (Category.assoc ..).trans
    ((congrArg (ie ≫ ·) h₁).trans hi)
  have h₃ : (v ≫ z) ≫ tR = sJ := (Category.assoc ..).trans ((congrArg (v ≫ ·) hz).trans hv)
  have l₁ := properComp uMap (e).hom (π' ≫ sO) (π ≫ sW') tR hu he h₁ n
  have l₂ := properComp ie (uMap ≫ (e).hom) sI (π' ≫ sO) tR hi h₁ h₂ n
  have l₃ := properComp v z sJ sM tR hv hz h₃ n
  have heq := specialization_compatible_push sC tR (orderedCone_inputIdeal f I g J d hd)
    (ie ≫ uMap ≫ (e).hom) (v ≫ z) h₂ h₃ (orderedCone_geometry f I r hr g J d hd) n y
  rw [jointBundleSpecialization,AddMonoidHom.comp_apply,vistoliCommonSpecialization_iterated]
  change _ = properChowPushOver z tR sM hz n
    (((vistoliNormalizeCorner s (a) (b) n).comp (vistoliPushIteratedCone s (a) (b) n)) _)
  rw [vistoliNormalize_push_eq_proper]
  exact (DFunLike.congr_fun l₁ _).trans ((DFunLike.congr_fun l₂ _).trans (heq.trans (DFunLike.congr_fun l₃ _).symm))

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

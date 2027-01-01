/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedCornerChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.OrderedDoubleBundleValue

/-! # Both normal-bundle pulls of the ordered refined intersection give the intrinsic Vistoli class -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChowPush ChangeAmbient Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
  (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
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
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)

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
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! ## Fulton, Intersection Theory, Theorem 6.4: commutation of refined Gysin morphisms
The two centres need be regular only in their respective original ambient schemes.
Equality is in integral Chow of the scheme-theoretic common support on the test scheme. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open ChowPush ChangeAmbient Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
  (s : S ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
  testCenter_flat testCenter_lft testCenter_qc
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "e" => orderedBundleModel f I r hr g J d hd
local notation "π" => pulledNormalProjection (pB ≫ iB ≫ f) I r hr
local notation "a" => refinedNormalOver f I r hr
local notation "b" => refinedNormalOver g J d hd
local notation "PA" => refinedPairProjection f I r hr g J d hd
local notation "PB" => refinedPairProjection g J d hd f I r hr
local notation "hA" => refinedPair_pure f I r hr g J d hd s
local notation "hB" => refinedPair_pure g J d hd f I r hr s
local notation "σ" => (pullbackSymmetry a b).hom
local notation "τ" => (pullbackSymmetry iA iB).hom
local notation "sA" => pullback.fst iA iB ≫ iA ≫ s
local notation "sB" => pullback.fst iB iA ≫ iB ≫ s
local notation "sW'" => (I.comap (pB ≫ iB ≫ f)).subschemeι ≫ pB ≫ iB ≫ s
local notation "G" => orderedRefinedIntersection f I g J s r hr d hd
local notation "G'" => orderedRefinedIntersection g J f I s d hd r hr
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)
local instance : _root_.AlgebraicGeometry.IsNoetherian (pullback iB iA) := noetherian_of_immersion (pullback.fst iB iA)

theorem orderedIntersection_detect (p n : ℤ) (h : n=p+r+d) (x : ChowGroup (.ofField s) n) :
    fieldFlatChowPull PA sA _ rfl hA p n (by push_cast; omega) (G p n h x) =
    jointBundleSpecialization s f I r hr g J d hd n x := by
  have hn : n=(p+d)+r := by omega
  cases hn
  let y := refinedGysin (iB ≫ f) I r hr (iB ≫ s) p
    (gysinOnAt g J _ rfl d hd s (p+r) ((p+d)+r) (by omega) x)
  have B := orderedBundle_flatComparison s f I r hr g J d hd p ((p+d)+r) rfl y
  exact B.trans ((congrArg (properChowPushOver (e).hom (PA ≫ sA) (π ≫ sW')
    (orderedBundle_field s f I r hr g J d hd) ((p+d)+r))
    (orderedDoubleBundle_value f I r hr s g J d hd p x)).trans
    (orderedCone_push_value s f I r hr g J d hd _ x))

private theorem detect_on_first_structure (p n : ℤ) (h : n=p+(d+r:ℕ)) :
    Function.Injective (fieldFlatChowPull PA sA _ rfl hA p n h) := by
  have aux (v : pullback iA iB ⟶ Spec (.of k)) [LocallyOfFiniteType v]
      (w : v=pullback.snd iA iB ≫ iB ≫ s) :
      Function.Injective (fieldFlatChowPull PA v _ rfl hA p n h) := by
    subst v
    exact refinedPair_flat_injective f I r hr g J d hd s p n h
  exact aux sA (pullback.condition_assoc s)

/-- Commutation of independent regular embeddings on any test Chow class, as
equality on the common fibre of the two centres rather than after forgetting support. -/
theorem refinedGysin_commute (p n : ℤ) (h : n=p+r+d) (x : ChowGroup (.ofField s) n) :
    properChowPushOver τ sB sA (supportSwap_field s f I g J) p (G p n h x) =
      G' p n (by omega) x := by
  have ht : n=p+(r+d:ℕ) := by push_cast; omega
  cases ht
  apply detect_on_first_structure s g J d hd f I r hr p _ rfl
  rw [←pairFlat_push_swap s f I r hr g J d hd p,orderedIntersection_detect,
    orderedIntersection_detect]
  exact jointBundleSpecialization_swap s f I r hr g J d hd _ x

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

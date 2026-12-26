/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedCornerEvaluation
/-! # Fulton, Intersection Theory, Theorem 6.4: commutation of refined Gysin morphisms
The two centres need be regular only in their respective original ambient schemes.
Equality is in integral Chow of the scheme-theoretic common support on the test scheme. -/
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
local instance : AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)
local instance : AlgebraicGeometry.IsNoetherian (pullback iB iA) := noetherian_of_immersion (pullback.fst iB iA)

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
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

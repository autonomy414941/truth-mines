/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedPairInjective
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedGysin
/-! # Exchanging factors in the injective detection square -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
  (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (f : S ⟶ X) (I : X.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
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
local instance : AlgebraicGeometry.IsNoetherian (pullback iA iB) := noetherian_of_immersion (pullback.fst iA iB)
local instance : AlgebraicGeometry.IsNoetherian (pullback iB iA) := noetherian_of_immersion (pullback.fst iB iA)
theorem supportSwap_field : τ ≫ sB = sA := by
  rw [pullbackSymmetry_hom_comp_fst_assoc,←pullback.condition_assoc]
theorem pairSwap_field : σ ≫ PB ≫ sB = PA ≫ sA := by
  rw [←Category.assoc,←refinedPairProjection_swap,Category.assoc,supportSwap_field]
theorem pairSwap_cartesian : IsPullback σ PA PB τ :=
  IsPullback.of_horiz_isIso ⟨(refinedPairProjection_swap f I r hr g J d hd).symm⟩
theorem pairFlat_push_swap (p : ℤ) (x : ChowGroup (.ofField sA) p) :
    properChowPushOver σ (PB ≫ sB) (PA ≫ sA) (pairSwap_field s f I r hr g J d hd)
      (p+(r+d:ℕ)) (fieldFlatChowPull PA sA _ rfl hA p (p+(r+d:ℕ)) (by omega) x) =
    fieldFlatChowPull PB sB _ rfl hB p (p+(r+d:ℕ)) rfl
      (properChowPushOver τ sB sA (supportSwap_field s f I g J) p x) := by
  have hA' : FibersOfPureDimension PA (r+d) := by simpa only [Nat.add_comm] using hA
  exact DFunLike.congr_fun (properFlatOver σ PA PB τ (pairSwap_cartesian f I r hr g J d hd)
    sB sA (supportSwap_field s f I g J) (pairSwap_field s f I r hr g J d hd) hA' hB p) x
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

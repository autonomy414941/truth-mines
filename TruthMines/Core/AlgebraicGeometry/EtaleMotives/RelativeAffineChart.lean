/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffinePolynomialCoordinate
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveLine
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineLineChowPullback

/-! The complementary open immersion is the native relative affine line, including the structural map used by Chow pullback. -/
open _root_.AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K] (n : Type u) [Unique n]

abbrev nativeChart (b : Bool) : 𝔸(n; Spec (.of K)) ⟶ lineScheme K :=
  (nativeAffineIso K n).hom ≫ chartMap K b

@[reassoc (attr := simp)] theorem nativeChart_toBase (b : Bool) :
    nativeChart K n b ≫ toBase K = 𝔸(n; Spec (.of K)) ↘ Spec (.of K) := by
  rw [nativeChart,Category.assoc,chartMap_toBase,← nativeAffineIso_inv_over K n,Iso.hom_inv_id_assoc]

variable {X : Scheme.{u}} (s : X ⟶ Spec (.of K))

def affineChartOver (b : Bool) : 𝔸(n; X) ⟶ overScheme K s :=
  pullback.lift (AffineSpace.map n s ≫ nativeChart K n b) (𝔸(n; X) ↘ X) (by rw [Category.assoc,nativeChart_toBase,AffineSpace.map_over])

@[reassoc (attr := simp)] theorem affineChartOver_first (b : Bool) :
    affineChartOver K n s b ≫ first K s = AffineSpace.map n s ≫ nativeChart K n b := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem affineChartOver_projection (b : Bool) :
    affineChartOver K n s b ≫ projection K s = 𝔸(n; X) ↘ X := pullback.lift_snd ..

theorem affineChartOver_cartesian (b : Bool) :
    IsPullback (affineChartOver K n s b) (AffineSpace.map n s) (first K s) (nativeChart K n b) := by
  apply IsPullback.of_right _ (affineChartOver_first K n s b) (IsPullback.of_hasPullback (toBase K) s).flip
  rw [affineChartOver_projection,nativeChart_toBase]
  exact (AffineSpace.isPullback_map (n := n) s).flip

instance (b : Bool) : IsOpenImmersion (affineChartOver K n s b) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (affineChartOver_cartesian K n s b).flip (inferInstanceAs (IsOpenImmersion (nativeChart K n b)))

theorem marked_affineChartOver_complement (b : Bool) :
    Set.range (marked K s b) = (Set.range (affineChartOver K n s (!b)))ᶜ := by
  rw [range_of_pullback_square (marked_cartesian K s b),range_of_pullback_square (affineChartOver_cartesian K n s (!b)),
    markSection_range]
  have e : Set.range (nativeChart K n (!b)) = (openOfChart K (!b) : Set (lineScheme K)) := by
    change (↑( ( (nativeAffineIso K n).hom ≫ chartMap K (!b)).opensRange ) : Set (lineScheme K)) = _
    rw [Scheme.Hom.opensRange_comp_of_isIso,chartMap_range]
  rw [e]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine

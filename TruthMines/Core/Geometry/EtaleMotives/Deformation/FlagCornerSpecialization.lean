/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlagDoubleSpecialization

/-! # Specialization from the twice-punctured flag deformation
The common fibre retains its scheme structure. We do not identify it with
the result of a nonflat change of ambient scheme. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open SingularTame ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) (I : Z.IdealSheafData) (i : X ⟶ I.subscheme) [IsClosedImmersion i]
local notation "K" => flagSecondIdeal s I i
local notation "q" => globalToOriginal I ≫ s
local notation "j" => productInclusion I s
local notation "h" => productInclusion (K) (q)
local notation "g" => globalToOriginal (K)
local notation "l" => productMap (j) (q) (K)
local notation "W" => flagDoubleFamily s I i
local notation "a" => (g).appTop (timeSection I)
local notation "b" => timeSection (K)


variable [LocallyOfFiniteType s]
local instance : AlgebraicGeometry.IsNoetherian (jointZeroIdeal (a) (b)).subscheme := noetherian_of_immersion (jointZeroIdeal (a) (b)).subschemeι

local notation "vW" => (g) ≫ (q)
local notation "Δ" => CycleDimensionFunction.ofField (vW)
local notation "openMap" => flagBiPuncture s I i
local notation "π₁" => pullback.fst s (torusBase k)
local notation "π₂" => pullback.fst ((j) ≫ (q)) (torusBase k)
local notation "z₀" => (jointZeroIdeal (a) (b)).subschemeι

theorem flagBiPuncture_over : (openMap) ≫ (vW) = (π₂) ≫ (j) ≫ (q) := by
  calc
    _ = (l) ≫ ((h) ≫ (g)) ≫ (q) := by simp [flagBiPuncture,Category.assoc]
    _ = ((l) ≫ pullback.fst (q) (torusBase k)) ≫ (q) := by
      rw [productInclusion_toOriginal]; exact (Category.assoc ..).symm
    _ = ((π₂) ≫ (j)) ≫ (q) :=
      congrArg (fun m ↦ m ≫ (q)) (productMap_fst (j) (q) (K))
    _ = _ := Category.assoc ..

/-- Pull the input class from Z to the genuine product by both parameter tori. -/
def flagPullToTwoTori (n : ℤ) :
    ChowGroup (.ofField s) n →+ ChowGroup ((Δ).onOpen (openMap)) (n+1+1) :=
  (specializationChowRegrade (ofField_onOpen (openMap) (vW)).symm _).comp
    ((fieldFlatChowPull (π₂) ((j) ≫ (q)) ((openMap) ≫ (vW)) (flagBiPuncture_over s I i).symm
      (productProjection_pureOne k _) (n+1) (n+1+1) rfl).comp
      (fieldFlatChowPull (π₁) s ((j) ≫ (q)) (by rw [←Category.assoc,productInclusion_toOriginal])
        (productProjection_pureOne k _) n (n+1) rfl))

/-- The unshifted two-time specialization from ordinary Chow of Z into the
Chow group of the genuine double-deformation corner. -/
def flagCornerSpecialization (n : ℤ) :
    ChowGroup (.ofField s) n →+ ChowGroup (.ofField ((z₀) ≫ (vW))) n :=
  (specializationChowRegrade (ofField_onClosed (z₀) (vW)) n).comp
    ((flagDoubleSpecialization s I i (Δ) n).comp (flagPullToTwoTori s I i n))

/-- Any whole-family lift of the double torus pullback computes this map.
In particular, the answer is independent of such a lift. -/
theorem flagCornerSpecialization_onLift (n : ℤ) (z : ChowGroup (.ofField s) n)
    (c : ChowGroup (Δ) (n+1+1))
    (hc : openChowRestrict (openMap) (Δ) (n+1+1) c = flagPullToTwoTori s I i n z) :
    flagCornerSpecialization s I i n z =
      specializationChowRegrade (ofField_onClosed (z₀) (vW)) n
        (orderedPrincipalChowCap (vW) (a) (b) (z₀) (orderedScalarZeroIso (a) (b))
          (orderedScalarZeroIso_over (a) (b)) (Δ) n c) := by
  unfold flagCornerSpecialization
  simp only [AddMonoidHom.comp_apply]
  rw [←hc,flagDoubleSpecialization,doubleChowSpecialization_restrict]

theorem flagCornerSpecialization_existsLift (n : ℤ) (z : ChowGroup (.ofField s) n) :
    ∃ c : ChowGroup (Δ) (n+1+1), openChowRestrict (openMap) (Δ) (n+1+1) c = flagPullToTwoTori s I i n z := by
  apply openChowRestrict_surjective

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

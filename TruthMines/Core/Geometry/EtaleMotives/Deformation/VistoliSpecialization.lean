/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VistoliFaces
public import TruthMines.Core.Geometry.EtaleMotives.NormalizedDoubleCut

/-! # The common specialization on the fibre product of both normal cones
For two possibly non-transverse closed centres no smoothness or Tor-independence
is required. The construction uses the twice-punctured product over the actual
ambient scheme and the full scheme structure at the corner. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "jA" => productInclusion A s
local notation "jB" => productInclusion B s
local notation "fA" => pullback.fst (pA) (pB)
local notation "fB" => pullback.snd (pA) (pB)
local notation "W" => vistoliFamily A B
local notation "tA" => (fA).appTop (timeSection A)
local notation "tB" => (fB).appTop (timeSection B)
local notation "J" => (jointZeroIdeal (tA) (tB)).subschemeι
local notation "c" => vistoliCornerInclusion A B
local notation "vW" => (fA) ≫ (pA) ≫ s
local notation "jU" => fromBoth (pA) (pB) (jA) (jB)
local notation "U" => pullback ((jA) ≫ (pA)) ((jB) ≫ (pB))
local notation "pU" => pullback.fst ((jA) ≫ (pA)) ((jB) ≫ (pB))
local notation "Δ" => CycleDimensionFunction.ofField (vW)
local instance : AlgebraicGeometry.IsNoetherian (U) := noetherian_of_immersion (jU)
local instance : AlgebraicGeometry.IsNoetherian (jointZeroIdeal (tA) (tB)).subscheme := noetherian_of_immersion (J)

theorem vistoliBiPuncture_range :
    Set.range (jU) = ((W).basicOpen (tA) : Set W) ∩ ((W).basicOpen (tB) : Set W) := by
  have er (I : Z.IdealSheafData) :
      Set.range (productInclusion I s) = ((globalDeformation I).basicOpen (timeSection I) : Set (globalDeformation I)) := by
    have hh := zero_range_product s I
    rw [scalarZero_range] at hh
    exact compl_injective hh.symm
  rw [fromBoth_range,er,er,←Scheme.preimage_basicOpen_top,←Scheme.preimage_basicOpen_top]
  rfl

/-- Projection of the true double torus to either torus factor is flat of pure
dimension one; here used on the first factor. -/
theorem vistoliPuncture_pure : FibersOfPureDimension (pU) 1 := by
  apply ChowPush.pureDimension_of_cartesian (IsPullback.of_hasPullback ((jA) ≫ (pA)) ((jB) ≫ (pB))).flip
  change FibersOfPureDimension ((jB) ≫ (pB)) 1
  have tr {f g : pullback s (torusBase k) ⟶ Z} [LocallyOfFiniteType f] [LocallyOfFiniteType g]
      (hg : f = g) (hf : FibersOfPureDimension f 1) : FibersOfPureDimension g 1 := by subst g; exact hf
  exact tr (productInclusion_toOriginal s B).symm (productProjection_pureOne k s)

local instance : Flat (pU) := by
  have : Flat ((jB) ≫ (pB)) := by rw [productInclusion_toOriginal]; infer_instance
  infer_instance

theorem vistoliBiPuncture_over : (jU) ≫ (vW) = (pU) ≫ (jA) ≫ (pA) ≫ s := by
  simp [fromBoth,Category.assoc]

/-- Two honest torus flat pullbacks from the original scheme. -/
def vistoliPullToTwoTori (n : ℤ) :
    ChowGroup (.ofField s) n →+ ChowGroup ((Δ).onOpen (jU)) (n+1+1) :=
  (specializationChowRegrade (ofField_onOpen (jU) (vW)).symm _).comp
    ((fieldFlatChowPull (pU) ((jA) ≫ (pA) ≫ s) ((jU) ≫ (vW)) (vistoliBiPuncture_over s A B).symm
      (vistoliPuncture_pure s A B) (n+1) (n+1+1) rfl).comp
      (fieldFlatChowPull (pullback.fst s (torusBase k)) s ((jA) ≫ (pA) ≫ s)
        (by rw [←Category.assoc,productInclusion_toOriginal]) (productProjection_pureOne k s) n (n+1) rfl))

/-- Identification of two closed presentations over the same scheme is
grading-compatible for every dimension function, before any field grading. -/
def transportClosedPresentation {Y T S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian S]
    (i : Y ⟶ S) [IsClosedImmersion i] (j : T ⟶ S) [IsClosedImmersion j]
    (e : Y ≅ T) (he : e.hom ≫ j = i) (δ : CycleDimensionFunction S) (n : ℤ) :
    ChowGroup (δ.onClosed i) n →+ ChowGroup (δ.onClosed j) n :=
  closedChowPushCompatible e.hom (δ.onClosed i) (δ.onClosed j) n
    (fun z ↦ congrArg (fun m : Y ⟶ S ↦ δ.dim (m z)) he)

theorem vistoliCornerDimension (z : vistoliCorner A B) :
    (Δ).dim ((c) z) = (CycleDimensionFunction.ofField ((c) ≫ (vW))).dim z :=
  congrArg (fun η : CycleDimensionFunction (vistoliCorner A B) ↦ η.dim z) (ofField_onClosed (c) (vW))

/-- Transport from the simultaneous-zero presentation onto the actual product
of normal cones. -/
def vistoliCornerTransport (n : ℤ) :
    ChowGroup ((Δ).onClosed (J)) n →+ ChowGroup (.ofField ((c) ≫ (vW))) n :=
  normalizedClosedTransport (c) (Δ) _ (vistoliCornerDimension s A B) (J) (vistoliCornerIso A B).symm
    (by rw [←vistoliCornerIso_over A B]; exact Iso.inv_hom_id_assoc ..) n

/-- Chow specialization on the product of the actual normal cones over Z. -/
def vistoliCommonSpecialization (n : ℤ) :
    ChowGroup (.ofField s) n →+ ChowGroup (.ofField ((c) ≫ (vW))) n :=
  (vistoliCornerTransport s A B n).comp ((doubleChowSpecialization (vW) (jU) (tA) (tB) (Δ) n
    (vistoliBiPuncture_range s A B)).comp (vistoliPullToTwoTori s A B n))

theorem vistoliCommonSpecialization_onLift (n : ℤ) (x : ChowGroup (.ofField s) n) (z : ChowGroup (Δ) (n+1+1))
    (hz : openChowRestrict (jU) (Δ) _ z = vistoliPullToTwoTori s A B n x) :
    vistoliCommonSpecialization s A B n x = vistoliCornerTransport s A B n
      (orderedPrincipalChowCap (vW) (tA) (tB) (J) (orderedScalarZeroIso (tA) (tB))
        (orderedScalarZeroIso_over (tA) (tB)) (Δ) n z) := by
  unfold vistoliCommonSpecialization
  simp only [AddMonoidHom.comp_apply]
  rw [←hz,doubleChowSpecialization_restrict]

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
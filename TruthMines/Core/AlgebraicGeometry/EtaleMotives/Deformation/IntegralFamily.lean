/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TorusChowDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.Finiteness

/-! # Integrality of the actual deformation of an integral ambient scheme -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {F : Type u} [Field F] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of F))
local notation "G" => pullback s (torusBase F)
local notation "π" => pullback.fst s (torusBase F)
local notation "v" => pullback.snd s (torusBase F)
local notation "e" => torusInclusion F ≫ Iso.inv (ChowPush.ProjectiveLine.nativeAffineIso F PUnit)
local notation "B" => Spec (CommRingCat.of F)
local notation "A" => 𝔸(PUnit; X)
local notation "AF" => 𝔸(PUnit; B)

def torusProductIntoLine : G ⟶ A :=
  (AffineSpace.isPullback_map (n := PUnit) s).lift (v ≫ e) π (by
    rw [Category.assoc,Category.assoc,ChowPush.ProjectiveLine.nativeAffineIso_inv_over,torusInclusion_over,pullback.condition])

theorem torusProductIntoLine_cartesian : IsPullback v (torusProductIntoLine s) (e) (AffineSpace.map PUnit s) := by
  apply IsPullback.of_bot (t := AffineSpace.isPullback_map (n := PUnit) s)
  · rw [show torusProductIntoLine s ≫ A ↘ X = π from (AffineSpace.isPullback_map (n := PUnit) s).lift_snd ..,
      Category.assoc,ChowPush.ProjectiveLine.nativeAffineIso_inv_over,torusInclusion_over]
    exact (IsPullback.of_hasPullback s (torusBase F)).flip
  · exact ((AffineSpace.isPullback_map (n := PUnit) s).lift_fst ..).symm

instance torusProductIntoLine_open : IsOpenImmersion (torusProductIntoLine s) :=
  MorphismProperty.of_isPullback (torusProductIntoLine_cartesian s) (inferInstance : IsOpenImmersion (e))

instance integralTorusProduct [IsIntegral X] : IsIntegral G := by
  haveI : Surjective (torusBase F) := ⟨fun y ↦ ⟨Classical.choice inferInstance,Subsingleton.elim _ _⟩⟩
  obtain ⟨x,-⟩ := (π).surjective (genericPoint X)
  haveI : Nonempty (↑(G : Scheme.{u})) := ⟨x⟩
  exact isIntegral_of_isOpenImmersion (torusProductIntoLine s)

variable (I : X.IdealSheafData)

/-- The punctured deformation is dense: on every affine chart the map in the other
direction is the actual inclusion of the extended Rees algebra into Laurent polynomials. -/
instance productInclusion_dominant : IsDominant (productInclusion I s) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsDominant) (gluing I).cover).mpr
  intro U
  let c := (gluing I).cover.f U
  let g := torusToChart (I.ideal U)
  let a := torusChartLift s I U ≫ (puncturedProductIso s I).hom
  have eq : a ≫ productInclusion I s = g ≫ c := by simp [a,productInclusion,g,c]
  let l := pullback.lift a g eq
  have hg : IsDominant g := by
    apply (isDominant_iff _).mpr
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (Subtype.val_injective : Function.Injective (extendedRees (I.ideal U)).val.toRingHom)]
    exact bot_le
  have hc : IsDominant (l ≫ pullback.snd (productInclusion I s) c) := by
    rw [show l ≫ pullback.snd _ _ = g from pullback.lift_snd ..]
    exact hg
  exact IsDominant.of_comp l (pullback.snd _ _)

theorem reducedDeformation [IsIntegral X] : IsReduced (globalDeformation I) := by
  apply (IsReduced.iff_of_openCover _ (gluing I).cover).mpr
  intro U
  let R := Γ(X,U.1)
  have red : _root_.IsReduced (LaurentPolynomial R) := by
    rcases subsingleton_or_nontrivial R with h|h
    · infer_instance
    · haveI : Nonempty U.1 := ⟨U.2.isoSpec.inv (Classical.choice (inferInstance : Nonempty (PrimeSpectrum R)))⟩
      haveI : IsDomain R := inferInstanceAs (IsDomain Γ(X,U.1))
      infer_instance
  haveI : _root_.IsReduced (extendedRees (I.ideal U)) :=
    isReduced_of_injective (extendedRees (I.ideal U)).val.toRingHom Subtype.val_injective
  exact inferInstanceAs (IsReduced (Spec (.of (extendedRees (I.ideal U)))))

include s in
/-- The scheme obtained by gluing extended Rees charts of an integral scheme is integral;
no condition on the closed center is imposed. -/
theorem integralDeformation [IsIntegral X] : IsIntegral (globalDeformation I) := by
  have h := (IrreducibleSpace.isIrreducible_univ (↑(G : Scheme.{u}))).image (productInclusion I s) (productInclusion I s).continuous.continuousOn
  rw [Set.image_univ] at h
  have h' := h.closure
  rw [(productInclusion I s).denseRange.closure_range] at h'
  have : IrreducibleSpace (globalDeformation I) := (irreducibleSpace_def _).mpr h'
  have := reducedDeformation I
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

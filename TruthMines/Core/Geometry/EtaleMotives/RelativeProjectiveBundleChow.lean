/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.RelativeTwistingSheaf
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveBundleChowFormula

/-! # Integral projective bundle formula for an actual locally free sheaf

The relative scheme, the positive twisting sheaf and its local Cartesian frames
are all constructed from the input vector bundle. Stacks Project, Lemmas
42.36.1–2: the columns are powers of the first Chern class of O(1) applied to
the flat pullback of integral cycles. The base can be singular or nonreduced. -/

@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (E : X.Modules) (n : ℕ)
  (he : HasLocalFrames E (n+1)) (s : X ⟶ Spec (.of k)) [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transport a genuine polarized symmetric-algebra chart to the standard projective-space chart. The target need not already be presented by relative projectivization. -/
theorem finiteChartOfSymmetric (U : FramedAffine E (n+1)) {T : Scheme.{u}}
    (π : T ⟶ X) (N : T.Modules)
    (l : affineProjectivization (sectionRing E (n+1) U) (sectionModule E (n+1) U) ⟶ T)
    (square : IsPullback l (localProjection E (n+1) U) π U.val.val.ι)
    (eN : (Scheme.Modules.pullback l).obj N ≅
      affineTwist (R := sectionRing E (n+1) U) (M := sectionModule E (n+1) U)) :
    ProjectiveSpace.HasPolarizedChart n k π s N U.val.val.ι := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
  let R := sectionRing E (n+1) U
  let V := sectionModule E (n+1) U
  let I := ProjectiveSpace.StandardFlag.Index.{u} n
  let c : ULift.{u} (Fin (n+1)) ≃ I := Fintype.equivOfCardEq (by simp [I,ProjectiveSpace.StandardFlag.card_index])
  let b := (localBasis E (n+1) (le_refl U)).reindex c
  let a := frameIso b
  let g := U.val.property.isoSpec.inv ≫ U.val.val.ι ≫ s
  let φ := (Spec.preimage g).hom
  let v := a.hom ≫ ProjectiveSpace.coefficientsMap I φ
  have HG : Spec.map (CommRingCat.ofHom φ) = g := Spec.map_preimage _
  refine ⟨_,l,localProjection E (n+1) U,v,square,?_,⟨?_⟩⟩
  · apply (ProjectiveSpace.coefficientsCartesian (ι := I) φ).of_iso' a (.refl _) U.val.property.isoSpec (.refl _)
    · simp [v]
    · simpa [a,localProjection] using frameIso_projection b
    · simp [I]
    · rw [HG]
      simp only [g,Iso.refl_hom,Iso.hom_inv_id_assoc,Category.comp_id]
  · exact eN ≪≫ (frameTwistIso b).symm ≪≫
      (Scheme.Modules.pullback a.hom).mapIso (ProjectiveSpace.coefficientsTwistIso I φ).symm ≪≫
      (Scheme.Modules.pullbackComp a.hom (ProjectiveSpace.coefficientsMap I φ)).app _

/-- Polarization is local on the base: a line restricting to the true
positive twist on each affine frame chart gives the projective bundle formula. -/
theorem isPolarizedBundle_of_chartTwist (N : (projectivization E (n+1) he).Modules)
    (eN : ∀ U : FramedAffine E (n+1), (Scheme.Modules.pullback (chartIn E (n+1) he U)).obj N ≅
      affineTwist (R := sectionRing E (n+1) U) (M := sectionModule E (n+1) U)) :
    ProjectiveSpace.IsPolarizedBundle n k (projection E (n+1) he) s N := by
  intro x
  obtain ⟨U,⟨V,rfl⟩,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (isBasis_framedAffines E (n+1) he) (TopologicalSpace.Opens.mem_top x)
  exact ⟨V.val.val,hx,finiteChartOfSymmetric E n s V _ N (chartIn E (n+1) he V)
    (affineChart_isPullback E (n+1) he V).flip (eN V)⟩

/-- The genuine positive twist meets the local hypotheses with no fiber
or Chow assumptions. -/
theorem isPolarizedBundle :
    ProjectiveSpace.IsPolarizedBundle n k (projection E (n+1) he) s (twist E (n+1) he 1) := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
  exact isPolarizedBundle_of_chartTwist E n he s _ (twistOnChart E (n+1) he 1)

/-- Integral Chow groups of P(E) in every degree over a separated finite-type
base over any field. The only bundle input is a sheaf locally free of rank n+1. -/
abbrev projectiveBundleFormula [LocallyOfFiniteType s] [QuasiCompact s] (p : ℤ) :=
  let _ : AlgebraicGeometry.IsNoetherian X := noetherianOverField s
  ProjectiveSpace.projectiveBundleChowEquiv n k (projection E (n+1) he) s (twist E (n+1) he 1)
    (isPolarizedBundle E n he s) p

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative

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

private theorem finiteChart (U : FramedAffine E (n+1)) :
    ProjectiveSpace.HasPolarizedChart n k (projection E (n+1) he) s (twist E (n+1) he 1) U.val.val.ι := by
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
  refine ⟨_,chartIn E (n+1) he U,localProjection E (n+1) U,v,
    (affineChart_isPullback E (n+1) he U).flip,?_,⟨?_⟩⟩
  · apply (ProjectiveSpace.coefficientsCartesian (ι := I) φ).of_iso' a (.refl _) U.val.property.isoSpec (.refl _)
    · simp [v]
    · simpa [a,localProjection] using frameIso_projection b
    · simp [I]
    · rw [HG]
      simp only [g,Iso.refl_hom,Iso.hom_inv_id_assoc,Category.comp_id]
  · exact twistOnChart E (n+1) he 1 U ≪≫ (frameTwistIso b).symm ≪≫
      (Scheme.Modules.pullback a.hom).mapIso (ProjectiveSpace.coefficientsTwistIso I φ).symm ≪≫
      (Scheme.Modules.pullbackComp a.hom (ProjectiveSpace.coefficientsMap I φ)).app _

/-- The true relative Proj and O(1) of the input sheaf meet the hypotheses of
the polarized projective bundle theorem, with no fiber or Chow assumptions. -/
theorem isPolarizedBundle :
    ProjectiveSpace.IsPolarizedBundle n k (projection E (n+1) he) s (twist E (n+1) he 1) := by
  intro x
  obtain ⟨U,⟨V,rfl⟩,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (isBasis_framedAffines E (n+1) he) (TopologicalSpace.Opens.mem_top x)
  exact ⟨V.val.val,hx,finiteChart E n he s V⟩

/-- Integral Chow groups of P(E) in every degree over a separated finite-type
base over any field. The only bundle input is a sheaf locally free of rank n+1. -/
abbrev projectiveBundleFormula [LocallyOfFiniteType s] [QuasiCompact s] (p : ℤ) :=
  let _ : AlgebraicGeometry.IsNoetherian X := noetherianOverField s
  ProjectiveSpace.projectiveBundleChowEquiv n k (projection E (n+1) he) s (twist E (n+1) he 1)
    (isPolarizedBundle E n he s) p

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative

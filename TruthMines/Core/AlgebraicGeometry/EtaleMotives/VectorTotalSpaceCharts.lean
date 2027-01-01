/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineBundleChowSurjectivity
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Affine-space charts on the actual vector-bundle total space

Symmetric spectra give affine, flat, finite-type projections. The dimension
shift in flat pullback is the rank of the input sheaf, not a separate premise. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (localBasis)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



def chartSpaceIso (U : FramedAffine E d) : (gluing E d he).cover.X U ≅ 𝔸((ULift.{u} (Fin d)); U.val.val.toScheme) :=
  modelFrame (localBasis E d (le_refl U)) ≪≫
    (AffineSpace.functor.obj (op (ULift.{u} (Fin d)))).mapIso U.val.property.isoSpec.symm

theorem chartSpaceIso_over (U : FramedAffine E d) :
    (chartSpaceIso E d he U).hom ≫ (𝔸((ULift.{u} (Fin d)); U.val.val.toScheme) ↘ U.val.val.toScheme) = chartProjection E d U := by
  rw [chartSpaceIso,Iso.trans_hom,Category.assoc]
  change (modelFrame _).hom ≫ AffineSpace.map (ULift.{u} (Fin d)) U.val.property.isoSpec.inv ≫ _ = _
  rw [AffineSpace.map_over,← Category.assoc,modelFrame_over]

theorem hasAffineChart (U : FramedAffine E d) :
    HasAffineSpaceChart (ULift.{u} (Fin d)) (projection E d he) U.val.val := by
  let e := chartSpaceIso E d he U
  let l := (gluing E d he).cover.f U
  refine ⟨e.inv ≫ l,(affineChart_isPullback E d he U).flip.of_iso' e.symm (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_⟩
  · simp [e,l]
  · simp only [Iso.symm_hom,Iso.refl_hom,Category.comp_id]
    rw [← chartSpaceIso_over E d he U,Iso.inv_hom_id_assoc]
  · simp
  · simp

theorem charts : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasAffineSpaceChart (ULift.{u} (Fin d)) (projection E d he) U := by
  intro x
  obtain ⟨O,⟨U,rfl⟩,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (isBasis_framedAffines E d he) (TopologicalSpace.Opens.mem_top x)
  exact ⟨U.val.val,hx,hasAffineChart E d he U⟩

/-- A genuine chart identifies the restricted total-space projection with
the ordinary affine-space projection on the open subscheme. -/
def restrictionSpaceIso (U : X.Opens) (h : HasAffineSpaceChart (ULift.{u} (Fin d)) (projection E d he) U) :
    ((projection E d he) ⁻¹ᵁ U).toScheme ≅ 𝔸((ULift.{u} (Fin d)); U.toScheme) :=
  (pullbackRestrictIsoRestrict (projection E d he) U).symm ≪≫ h.choose_spec.isoPullback.symm

theorem restrictionSpaceIso_over (U : X.Opens) (h : HasAffineSpaceChart (ULift.{u} (Fin d)) (projection E d he) U) :
    (restrictionSpaceIso E d he U h).hom ≫ (𝔸((ULift.{u} (Fin d)); U.toScheme) ↘ U.toScheme) = projection E d he ∣_ U := by
  change (pullbackRestrictIsoRestrict (projection E d he) U).inv ≫ h.choose_spec.isoPullback.inv ≫ _ = _
  exact congrArg (fun f ↦ (pullbackRestrictIsoRestrict (projection E d he) U).inv ≫ f) h.choose_spec.isoPullback_inv_snd

private theorem restrict_properties (U : X.Opens) (hU : HasAffineSpaceChart (ULift.{u} (Fin d)) (projection E d he) U) :
    IsAffineHom (projection E d he ∣_ U) ∧ Flat (projection E d he ∣_ U) ∧
      LocallyOfFiniteType (projection E d he ∣_ U) := by
  rw [← restrictionSpaceIso_over E d he U hU]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

instance : IsAffineHom (projection E d he) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsAffineHom)
  intro x
  obtain ⟨U,hx,h⟩ := charts E d he x
  exact ⟨U,hx,(restrict_properties E d he U h).1⟩

instance : Flat (projection E d he) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := (@_root_.AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}))
  intro x
  obtain ⟨U,hx,h⟩ := charts E d he x
  exact ⟨U,hx,(restrict_properties E d he U h).2.1⟩

instance : LocallyOfFiniteType (projection E d he) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @LocallyOfFiniteType)
  intro x
  obtain ⟨U,hx,h⟩ := charts E d he x
  exact ⟨U,hx,(restrict_properties E d he U h).2.2⟩

theorem pureFibers : FibersOfPureDimension (projection E d he) d := by
  simpa using pureDimension_affineBundle (ULift.{u} (Fin d)) (projection E d he) (charts E d he)

/-- Even on a nonaffine and nonreduced base, a rank-zero bundle has
the identity geometry, as verified Zariski-locally on its actual projection. -/
instance zero_rank_isIso (h : HasLocalFrames E 0) : IsIso (projection E 0 h) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨U,hx,hU⟩ := charts E 0 h x
  refine ⟨U,hx,?_⟩
  change IsIso (projection E 0 h ∣_ U)
  rw [← restrictionSpaceIso_over E 0 h U hU]
  infer_instance

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]

/-- All Chow classes of the honest total space descend from the base, for
an arbitrary constant-rank locally free sheaf, including rank zero. -/
theorem flatPull_surjective (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (projection E d he ≫ s)
    Function.Surjective (chowFlatPull (projection E d he) s (pureFibers E d he) p) := by
  let := noetherianOverField s
  let := noetherianOverField (projection E d he ≫ s)
  have aux (m : ℕ) (hm : m = Nat.card (ULift.{u} (Fin d))) (v : FibersOfPureDimension (projection E d he) m) :
      Function.Surjective (chowFlatPull (projection E d he) s v p) := by
    subst m
    exact chowAffineBundlePull_surjective (ULift.{u} (Fin d)) (projection E d he) s (charts E d he) p
  exact aux d (by simp) (pureFibers E d he)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace

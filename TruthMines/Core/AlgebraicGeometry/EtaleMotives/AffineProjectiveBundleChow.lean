/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivizationBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PolynomialProjectiveBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleChowFormula
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Actual projectivizations of finite projective modules

Frames are obtained on principal opens from the prime-local rank of the input module.
They identify the intrinsic Proj of its symmetric algebra and its positive twisting
line with the polarized projective bundle used in the integral Chow formula. -/

@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveSpectrum SymmetricAlgebra
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {k R M : Type u} [Field k] [CommRing R] [AddCommGroup M] [Module R M]
  (n : ℕ) (φ : k →+* R)
local notation "π" => affineProjection (R := R) (M := M)
local notation "L" => affineTwist (R := R) (M := M)
local notation "s" => Spec.map (CommRingCat.ofHom φ)

private theorem local_basis [Module.Finite R M] [Module.Projective R M]
    (x : PrimeSpectrum R) (h : Module.rankAtStalk M x = n+1) :
    ∃ r ∉ x.asIdeal, Nonempty (Module.Basis (ProjectiveSpace.StandardFlag.Index.{u} n) (Localization.Away r) (Localization.Away r ⊗[R] M)) := by
  have := Module.finitePresentation_of_projective R M
  let K := Localization.AtPrime x.asIdeal
  let V := LocalizedModule x.asIdeal.primeCompl M
  have : Module.Free K V := Module.free_of_flat_of_isLocalRing
  have e : Fintype.card (ProjectiveSpace.StandardFlag.Index.{u} n) = Module.finrank K V := (ProjectiveSpace.StandardFlag.card_index n).trans h.symm
  let b := (Module.finBasis K V).reindex (Fintype.equivFinOfCardEq e).symm
  obtain ⟨r,hr,b',_⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    x.asIdeal.primeCompl (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M) K b
  exact ⟨r,hr,⟨b'.map (LocalizedModule.equivTensorProduct (Submonoid.powers r) M)⟩⟩

private theorem hasChart_on_localization (r : R)
    (b : Module.Basis (ProjectiveSpace.StandardFlag.Index.{u} n) (Localization.Away r) (Localization.Away r ⊗[R] M)) :
    ProjectiveSpace.HasPolarizedChart n k π s L
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) := by
  let T := Localization.Away r
  let V := T ⊗[R] M
  let j := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let θ := (algebraMap R T).comp φ
  let a := frameIso b
  let q := affineProjection (R := T) (M := V)
  let v := a.hom ≫ ProjectiveSpace.coefficientsMap (ProjectiveSpace.StandardFlag.Index.{u} n) θ
  have hθ : Spec.map (CommRingCat.ofHom θ) = j ≫ s := by
    rw [← Spec.map_comp]; rfl
  refine ⟨_,extendMap R T M,q,v,(isPullback_localization R T M r).flip,?_,⟨?_⟩⟩
  · have H := ProjectiveSpace.coefficientsCartesian (ι := ProjectiveSpace.StandardFlag.Index.{u} n) θ
    apply H.of_iso' a (.refl _) (.refl _) (.refl _)
    · simp [v]
    · simpa [a,q] using frameIso_projection b
    · simp
    · simpa using hθ
  · exact extendTwistIso R T M ≪≫ (frameTwistIso b).symm ≪≫
      (Scheme.Modules.pullback a.hom).mapIso (ProjectiveSpace.coefficientsTwistIso (ProjectiveSpace.StandardFlag.Index.{u} n) θ).symm ≪≫
      (Scheme.Modules.pullbackComp a.hom (ProjectiveSpace.coefficientsMap (ProjectiveSpace.StandardFlag.Index.{u} n) θ)).app _

/-- Every finite projective module of constant rank n+1 gives a genuine
polarized projective bundle through Proj Sym, without a choice of global basis. -/
theorem affine_isPolarizedBundle [Module.Finite R M] [Module.Projective R M]
    (h : ∀ x : PrimeSpectrum R, Module.rankAtStalk M x = n+1) :
    ProjectiveSpace.IsPolarizedBundle n k π s L := by
  intro x
  obtain ⟨r,hr,⟨b⟩⟩ := local_basis (M := M) n x (h x)
  let j := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  let e := j.isoOpensRange
  have hx : x ∈ j.opensRange := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    exact hr
  obtain ⟨W,l,q,v,H,S,E⟩ := hasChart_on_localization n φ r b
  refine ⟨j.opensRange,hx,W,l,q ≫ e.hom,v,?_,?_,E⟩
  · apply H.of_iso (.refl _) (.refl _) e (.refl _) <;> simp [e]; rfl
  · apply S.of_iso (.refl _) (.refl _) e (.refl _) <;> simp [e]; rfl

/-- The integral projective bundle formula for the projectivization of an actual
finite projective module. All frames and scheme-theoretic properties come from
the input module, including when it has no global basis. -/
abbrev affineProjectiveBundleChowEquiv [Module.Finite R M] [Module.Projective R M]
    [LocallyOfFiniteType s] (h : ∀ x : PrimeSpectrum R, Module.rankAtStalk M x = n+1)
    (p : ℤ) :=
  let _ : _root_.AlgebraicGeometry.IsNoetherian (Spec (.of R)) := noetherianOverField s
  ProjectiveSpace.projectiveBundleChowEquiv n k π s L (affine_isPolarizedBundle n φ h) p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization

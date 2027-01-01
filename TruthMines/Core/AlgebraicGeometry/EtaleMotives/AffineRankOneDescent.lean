module
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Flat.LocallyFree
public import TruthMines.Core.AlgebraicGeometry.AffineQuasicoherentDescent
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.RelativeHochschild

/-! # Zariski-local rank one from a faithfully flat affine trivialization
The actual quasi-coherent section comparison identifies the pullback with scalar
extension. Finite generation and flatness descend, and Mathlib's rank-at-stalk
base-change and constant-rank local-freeness results recover a genuine rank-one
trivialization on a basic open. No finite-presentation hypothesis is needed. -/
@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry Opposite Limits
open scoped TensorProduct
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]

theorem localRankOne (e : S ⊗[R] M ≃ₗ[S] S) (p : PrimeSpectrum R) :
    ∃ a ∉ p.asIdeal, Nonempty (Localization.Away a ≃ₗ[Localization.Away a] LocalizedModule.Away a M) := by
  letI : Module.Finite S (S ⊗[R] M) := Module.Finite.equiv e.symm
  letI : Module.Flat S (S ⊗[R] M) := Module.Flat.of_linearEquiv e
  letI : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
  letI : Module.Finite R M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  have hr (q : PrimeSpectrum R) : Module.rankAtStalk M q = 1 := by
    obtain ⟨q',hq'⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := S) q
    letI : Nontrivial S := q'.nontrivial
    have h := congrFun (Module.rankAtStalk_eq_of_equiv e) q'
    rw [Module.rankAtStalk_baseChange, hq', Module.rankAtStalk_self] at h
    exact h
  obtain ⟨a,ha,hfree⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p.asIdeal
    (fun m _ => (hr ⟨m,inferInstance⟩).trans (hr p).symm)
  refine ⟨a,ha,?_⟩
  letI : Module.Free (Localization.Away a) (LocalizedModule.Away a M) := hfree
  obtain ⟨q,hq⟩ : ∃ q : PrimeSpectrum (Localization.Away a),
      q.comap (algebraMap R (Localization.Away a)) = p := by
    rw [← Set.mem_range, PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
    exact ha
  letI : Nontrivial (Localization.Away a) := q.nontrivial
  have h := Module.rankAtStalk_isBaseChange
    (LocalizedModule.isBaseChange (Submonoid.powers a) M) q
  rw [hq, hr p, Module.rankAtStalk_eq_finrank_of_free] at h
  exact Module.nonempty_linearEquiv_of_finrank_eq_one h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open ModuleCat
open scoped ChangeOfRings

variable {R B : CommRingCat.{u}} (φ : R ⟶ B) (M : affineQC R)
variable (hφ : φ.hom.FaithfullyFlat)
variable (e : ((Scheme.Modules.pullback (Spec.map φ)).obj M.obj) ≅ SheafOfModules.unit (Spec B).ringCatSheaf)

def affineRegularGamma (R : CommRingCat.{u}) :
    (_root_.AlgebraicGeometry.moduleSpecΓFunctor (R := R)).obj (SheafOfModules.unit (Spec R).ringCatSheaf) ≅
      ModuleCat.of R R :=
  (_root_.AlgebraicGeometry.moduleSpecΓFunctor (R := R)).mapIso (tildeSelf (R := R)).symm ≪≫
    (tilde.toTildeΓNatIso (R := R)).symm.app _

include hφ e in
theorem affineLocalRankOne (p : PrimeSpectrum R) :
    ∃ a ∉ p.asIdeal, Nonempty
      (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))).obj M.obj) ≅
        SheafOfModules.unit (Spec (CommRingCat.of (Localization.Away a))).ringCatSheaf) := by
  letI : Algebra R B := φ.hom.toAlgebra
  letI : Module.FaithfullyFlat R B := hφ
  let E : B ⊗[R] ((qcΓ R).obj M) ≃ₗ[B] B :=
    ((extendScalarsTensorIso (B := B) ((qcΓ R).obj M)).symm ≪≫
      (qcPullbackGammaIso φ).symm.app M ≪≫
      (_root_.AlgebraicGeometry.moduleSpecΓFunctor (R := B)).mapIso e ≪≫
      affineRegularGamma B).toLinearEquiv
  obtain ⟨a,ha,⟨j⟩⟩ := localRankOne E p
  refine ⟨a,ha,⟨?_⟩⟩
  let A := CommRingCat.of (Localization.Away a)
  let ψ : R ⟶ A := CommRingCat.ofHom (algebraMap R A)
  let N := (qcΓ R).obj M
  let k : A ⊗[R] N ≃ₗ[A] A := (LocalizedModule.equivTensorProduct (Submonoid.powers a) N).symm ≪≫ₗ j.symm
  letI : M.obj.IsQuasicoherent := M.property
  letI : IsIso (Scheme.Modules.fromTildeΓ (M.obj : (Spec R).Modules)) := (isQuasicoherent_iff_isIso_fromTildeΓ _).1 M.property
  exact (Scheme.Modules.pullback (Spec.map ψ)).mapIso (asIso (Scheme.Modules.fromTildeΓ (M.obj : (Spec R).Modules))).symm ≪≫
    (tildePullbackIso ψ).app N ≪≫
    (tilde.functor A).mapIso (extendScalarsTensorIso (B := A) N ≪≫ k.toModuleIso) ≪≫ tildeSelf

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

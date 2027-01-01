/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalizedSurfaceBranches
public import Mathlib.RingTheory.Norm.Basic
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorRestrictionModels

/-! # Localization of the signed normalized first boundary as a residue-field element -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {A B S T : Type u} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra A B] [Algebra A S] [Algebra B T]
variable (M : Submonoid A)
variable [Algebra S T] [IsLocalization M S] [IsLocalization (Algebra.algebraMapSubmonoid B M) T]
variable (fac : ∀ a : A, algebraMap B T (algebraMap A B a) =
    algebraMap S T (algebraMap A S a))
variable (p : PrimeSpectrum S) (q : p.asIdeal.primesOver T)

theorem localized_branchNorm (z : ((⟨q.1,q.property.1⟩ : PrimeSpectrum T).comap (algebraMap B T)).asIdeal.ResidueFieldˣ) :
    Units.map (DivisorTame.modelResidueEquiv M p).toMonoidHom
      (branchNorm (p.comap (algebraMap A S)) (localizationBranchEquiv (B := B) (T := T) M fac p q) z) =
    branchNorm p q (Units.map (DivisorTame.modelResidueEquiv (Algebra.algebraMapSubmonoid B M) (⟨q.1,q.property.1⟩ : PrimeSpectrum T)).toMonoidHom z) := by
  let r : PrimeSpectrum T := ⟨q.1,q.property.1⟩
  let r₀ := r.comap (algebraMap B T)
  let p₀ := p.comap (algebraMap A S)
  let e := DivisorTame.modelResidueEquiv M p
  let h := DivisorTame.modelResidueEquiv (Algebra.algebraMapSubmonoid B M) r
  letI := Ideal.primesOver.isPrime p.asIdeal q
  letI := Ideal.primesOver.liesOver p.asIdeal q
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.1
  letI : r₀.asIdeal.LiesOver p₀.asIdeal := Ideal.primesOver.liesOver p₀.asIdeal (localizationBranchEquiv (B := B) (T := T) M fac p q)
  letI := Localization.AtPrime.algebraOfLiesOver p₀.asIdeal r₀.asIdeal
  have square : (algebraMap p.asIdeal.ResidueField r.asIdeal.ResidueField).comp e.toRingHom =
      h.toRingHom.comp (algebraMap p₀.asIdeal.ResidueField r₀.asIdeal.ResidueField) := by
    apply Ideal.ResidueField.ringHom_ext
    ext a
    change algebraMap p.asIdeal.ResidueField r.asIdeal.ResidueField
      (e (algebraMap A p₀.asIdeal.ResidueField a)) =
      h (algebraMap p₀.asIdeal.ResidueField r₀.asIdeal.ResidueField (algebraMap A p₀.asIdeal.ResidueField a))
    rw [show e (algebraMap A p₀.asIdeal.ResidueField a) = _ from DivisorTame.modelResidueEquiv_map M p a,
      ← IsScalarTower.algebraMap_apply A p₀.asIdeal.ResidueField r₀.asIdeal.ResidueField,
      IsScalarTower.algebraMap_apply A B r₀.asIdeal.ResidueField,
      show h (algebraMap B r₀.asIdeal.ResidueField (algebraMap A B a)) = _ from
        DivisorTame.modelResidueEquiv_map (Algebra.algebraMapSubmonoid B M) r (algebraMap A B a),
      ← IsScalarTower.algebraMap_apply S p.asIdeal.ResidueField r.asIdeal.ResidueField,
      IsScalarTower.algebraMap_apply S T r.asIdeal.ResidueField,
      fac a]
  apply Units.ext
  change e (Algebra.norm p₀.asIdeal.ResidueField (z : r₀.asIdeal.ResidueField)) =
    Algebra.norm p.asIdeal.ResidueField (h (z : r₀.asIdeal.ResidueField))
  exact e.eq_symm_apply.mp (Algebra.norm_eq_of_equiv_equiv e h square (z : r₀.asIdeal.ResidueField))


variable [IsDomain A] [IsDomain B] [FaithfulSMul A B] [Module.Finite A B]
  [IsNoetherianRing B] [IsIntegrallyClosed B]
  [IsDomain S] [IsDomain T] [FaithfulSMul S T] [Module.Finite S T]
  [IsNoetherianRing T] [IsIntegrallyClosed T]
variable {K : Type u} [Field K] [Algebra B K] [IsFractionRing B K] [Algebra T K]
  [IsScalarTower B T K] [IsFractionRing T K]

include fac in
/-- The residue through a finite normalization commutes with restriction to any
localization, including at a codimension-two point. The equality lives in the
residue field itself, before passing to an order or a divisor. -/
theorem localization_symbol (hp : p.asIdeal.height = 1) (x y : Kˣ) :
    let p₀ := p.comap (algebraMap A S)
    let hp₀ : p₀.asIdeal.height = 1 := (IsLocalization.height_under M p.asIdeal).trans hp
    Units.map (DivisorTame.modelResidueEquiv M p).toMonoidHom
      (symbol (B := B) p₀ hp₀ x y) = symbol (B := T) p hp x y := by
  classical
  let p₀ := p.comap (algebraMap A S)
  have hp₀ : p₀.asIdeal.height = 1 := (IsLocalization.height_under M p.asIdeal).trans hp
  let e := localizationBranchEquiv (B := B) (T := T) M fac p
  letI : Finite (p₀.asIdeal.primesOver B) :=
    (Algebra.QuasiFinite.finite_primesOver (R := A) (S := B) p₀.asIdeal).to_subtype
  letI := Fintype.ofFinite (p₀.asIdeal.primesOver B)
  letI : Finite (p.asIdeal.primesOver T) :=
    (Algebra.QuasiFinite.finite_primesOver (R := S) (S := T) p.asIdeal).to_subtype
  letI := Fintype.ofFinite (p.asIdeal.primesOver T)
  let f (q₀ : p₀.asIdeal.primesOver B) :=
    Units.map (DivisorTame.modelResidueEquiv M p).toMonoidHom
      (branchNorm p₀ q₀ (DivisorTame.symbol ⟨q₀.val,q₀.property.1⟩ (branchHeight p₀ hp₀ q₀) x y))
  dsimp only
  simp only [symbol, map_prod]
  change ∏ q₀, f q₀ = _
  rw [← Equiv.prod_comp e f]
  apply Finset.prod_congr rfl
  intro q _
  unfold f
  rw [localized_branchNorm M fac p q]
  congr 1
  exact DivisorTame.model_localization_symbol (Algebra.algebraMapSubmonoid B M) ⟨q.val,q.property.1⟩ (branchHeight p hp q) x y

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

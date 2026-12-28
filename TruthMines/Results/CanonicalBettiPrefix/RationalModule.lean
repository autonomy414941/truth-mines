module

public import TruthMines.Results.CanonicalBettiPrefix.Algebras
public import TruthMines.Results.LocalBettiGrowth.MinimalResolution
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory ModuleCat Module IsLocalRing LocalBettiGrowth
open scoped TensorProduct

abbrev rationalRestriction (R : Type) [CommRing R] [Algebra ℚ R] : ModuleCat R ⥤ ModuleCat ℚ :=
  ModuleCat.restrictScalars (algebraMap ℚ R)

variable (R : Type) [CommRing R] [Algebra ℚ R]

instance restrictionTower (M : ModuleCat R) : IsScalarTower ℚ R ((rationalRestriction R).obj M) where
  smul_assoc q r m := by
    rw [Algebra.smul_def, ModuleCat.restrictScalars.smul_def]
    exact mul_smul _ _ _

/-- Restriction agrees with a previously given compatible rational
module structure. -/
def restrictionLinearEquiv (M : Type) [AddCommGroup M] [Module R M] [Module ℚ M]
    [IsScalarTower ℚ R M] : (rationalRestriction R).obj (ModuleCat.of R M) ≃ₗ[ℚ] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q x := by
    exact (ModuleCat.restrictScalars.smul_def' (algebraMap ℚ R) (M := ModuleCat.of R M) q x).trans
      (IsScalarTower.algebraMap_smul R (M:=M) q (show M from x))

/-- Identify the canonical module, after rational restriction, with the
usual linear dual of the algebra. The R-action remains native coextension. -/
def canonicalQEquiv : (rationalRestriction R).obj (canonicalModule R) ≃ₗ[ℚ] Module.Dual ℚ R where
  toFun f := (CoextendScalars.equiv (algebraMap ℚ R) (ModuleCat.of ℚ ℚ) f).comp
    (restrictionLinearEquiv R R).symm.toLinearMap
  invFun f := (CoextendScalars.equiv (algebraMap ℚ R) (ModuleCat.of ℚ ℚ)).symm
    (f.comp (restrictionLinearEquiv R R).toLinearMap)
  left_inv f := by
    apply (CoextendScalars.equiv (algebraMap ℚ R) (ModuleCat.of ℚ ℚ)).injective
    ext x
    simp [restrictionLinearEquiv]
  right_inv f := by
    ext x
    simp [restrictionLinearEquiv]
  map_add' f g := by ext x; rfl
  map_smul' q f := by
    ext x
    change (CoextendScalars.equiv (algebraMap ℚ R) (ModuleCat.of ℚ ℚ) f) (x * algebraMap ℚ R q) =
      q * (CoextendScalars.equiv (algebraMap ℚ R) (ModuleCat.of ℚ ℚ) f) x
    rw [mul_comm]
    exact (CoextendScalars.equiv (algebraMap ℚ R) (ModuleCat.of ℚ ℚ) f).map_smul q x

abbrev qdim (M : ModuleCat R) : ℕ := Module.finrank ℚ ((rationalRestriction R).obj M)

theorem canonical_qdim [FiniteDimensional ℚ R] :
    qdim R (canonicalModule R) = Module.finrank ℚ R :=
  (canonicalQEquiv R).finrank_eq.trans (Subspace.dual_finrank_eq)

instance canonicalFinite [FiniteDimensional ℚ R] : Module.Finite R (canonicalModule R) := by
  letI : Module.Finite ℚ ((rationalRestriction R).obj (canonicalModule R)) :=
    (Module.Finite.equiv_iff (canonicalQEquiv R)).mpr inferInstance
  exact Module.Finite.of_restrictScalars_finite ℚ R ((rationalRestriction R).obj (canonicalModule R))

variable (A : AugAlg)

instance finite_restriction (M : ModuleCat A) [Module.Finite A M] :
    Module.Finite ℚ ((rationalRestriction A).obj M) := by
  haveI : Module.Finite A ((rationalRestriction A).obj M) := ‹Module.Finite A M›
  exact Module.Finite.trans A ((rationalRestriction A).obj M)

/-- The residue field is genuinely identified with ℚ. -/
def residueQEquiv : ResidueField A ≃ₐ[ℚ] ℚ :=
  (Ideal.quotientEquivAlgOfEq ℚ A.ker_eq.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective A.ε_surjective)

@[simp] theorem residueQEquiv_residue (x : A) :
    residueQEquiv A (residue A x) = A.ε x := by rfl

/-- Free rank computes actual residue-head dimension by the existing
minimal-resolution and length comparison. -/
def canonicalFiniteMod : FiniteMod A := ⟨canonicalModule A,inferInstance⟩

theorem canonicalBetti_rank (n : ℕ) :
    canonicalBetti A n = (canonicalFiniteMod A).rank n := by
  change (Module.length A (((Tor (ModuleCat A) n).obj (ModuleCat.of A (ResidueField A))).obj
    (canonicalFiniteMod A).obj)).toNat = _
  rw [(canonicalFiniteMod A).tor_length]
  rfl

theorem canonical_bettiLength_finite (n : ℕ) :
    bettiLength A (canonicalModule A) n ≠ ⊤ := by
  change Module.length A (((Tor (ModuleCat A) n).obj (ModuleCat.of A (ResidueField A))).obj
    (canonicalFiniteMod A).obj) ≠ ⊤
  rw [(canonicalFiniteMod A).tor_length]
  simp

/-- Rational dimension of the native finite free term. -/
theorem qdim_free (X : FiniteMod A) :
    qdim A X.free = X.rank 0 * Module.finrank ℚ A := by
  change Module.finrank ℚ ((rationalRestriction A).obj (ModuleCat.of A
    (Fin (X.rank 0) →₀ A))) = _
  rw [(restrictionLinearEquiv A (Fin (X.rank 0) →₀ A)).finrank_eq,
    Module.finrank_finsupp,Fintype.card_fin]

/-- Over a field, restriction of a short exact minimal cover gives the
ordinary dimension equality. -/
theorem qdim_cover (X : FiniteMod A) :
    qdim A X.next.obj + qdim A X.obj = qdim A X.free := by
  let f := ((rationalRestriction A).map X.cover).hom
  have hf : Function.Surjective f := X.cover_surjective
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,add_comm] at h
  exact h

/-- The native residue tensor kernel is exactly mM; its rational
codimension is the usual minimal generator number. -/
theorem coverRank_plus_radical (M : ModuleCat A) [Module.Finite A M] :
    coverRank A M + qdim A (ModuleCat.of A (↥(maximalIdeal A • (⊤ : Submodule A M)))) = qdim A M := by
  let k := ResidueField A
  let f : M →ₗ[A] k ⊗[A] M := TensorProduct.mk A k M 1
  let fQ := ((rationalRestriction A).map (ModuleCat.ofHom f)).hom
  have hf : Function.Surjective fQ := TensorProduct.mk_surjective A M k residue_surjective
  have h := LinearMap.finrank_range_add_finrank_ker fQ
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at h
  have hk : Module.finrank ℚ k = 1 := (residueQEquiv A).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  letI : Module ℚ M := (rationalRestriction A).obj M |>.isModule
  have hdim := Module.finrank_mul_finrank ℚ k (k ⊗[A] M)
  rw [hk,one_mul] at hdim
  have hcodim : qdim A (ModuleCat.of A (k ⊗[A] M)) = coverRank A M :=
    ((restrictionLinearEquiv A (k ⊗[A] M)).finrank_eq).trans hdim.symm
  have hfker : LinearMap.ker f = maximalIdeal A • ⊤ := LinearMap.ker_tensorProductMk M
  have hker : Module.finrank ℚ (LinearMap.ker fQ) =
      qdim A (ModuleCat.of A (LinearMap.ker f)) := rfl
  rw [hker,hfker] at h
  exact hcodim ▸ h

end TruthMines.Results.CanonicalBettiPrefix

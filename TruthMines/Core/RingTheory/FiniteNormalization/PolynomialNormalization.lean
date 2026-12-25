/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.RingTheory.FiniteNormalization.Compositum
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
/-! # Finiteness of normalization of polynomial rings over arbitrary fields
A finite power-coordinate cover, with a finite extension of the constants, makes
an arbitrary finite extension separable inside its compositum. -/
@[expose] public noncomputable section
open Algebra Function Polynomial Module
namespace TruthMines.Core.RingTheory.FiniteNormalization

private theorem finite_using_compositum {R S K K' L Ω ι : Type*}
    [CommRing R] [IsNoetherianRing R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Field K] [Field K'] [Field L] [Field Ω] [Finite ι]
    [Algebra R S] [Module.Finite R S] [Algebra R K] [Algebra R K'] [Algebra S K']
    [IsScalarTower R S K'] [IsFractionRing S K'] [Algebra K K'] [IsScalarTower R K K']
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Algebra K' Ω] [Algebra K Ω]
    [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω]
    (b : Basis ι K L) (f : L →ₐ[K] Ω) (hb : ∀ i, IsSeparable K' (f (b i))) :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨E, hE, hs, hmem⟩ := exists_finite_separable_compositum b f hb
  let : Algebra S E := ((algebraMap K' E).comp (algebraMap S K')).toAlgebra
  let : Algebra R E := ((algebraMap K' E).comp (algebraMap R K')).toAlgebra
  let : IsScalarTower S K' E := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    change algebraMap K' E (algebraMap R K' r) = algebraMap K' E (algebraMap S K' (algebraMap R S r))
    rw [IsScalarTower.algebraMap_apply R S K'])
  let emb : L →ₐ[R] E := {
    toFun := fun z ↦ ⟨f z, hmem z⟩
    map_zero' := Subtype.ext (map_zero f)
    map_one' := Subtype.ext (map_one f)
    map_add' := fun x y ↦ Subtype.ext (map_add f x y)
    map_mul' := fun x y ↦ Subtype.ext (map_mul f x y)
    commutes' := fun r ↦ Subtype.ext (by
      change f (algebraMap R L r) = algebraMap K' Ω (algebraMap R K' r)
      rw [IsScalarTower.algebraMap_apply R K L, f.commutes, IsScalarTower.algebraMap_apply K K' Ω,
        ← IsScalarTower.algebraMap_apply R K K']) }
  exact finite_of_separating_overring (S := S) (K := K') emb

/-- A polynomial ring in finitely many variables over an arbitrary field is
Japanese: its integral closure in **every** finite field extension of its
fraction field is a finite module. No perfectness or separability hypothesis. -/
theorem finite_normalization_polynomial (k σ L : Type*) [Field k] [Finite σ] [Field L]
    [Algebra (FractionRing (MvPolynomial σ k)) L] [Algebra (MvPolynomial σ k) L]
    [IsScalarTower (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) L]
    [FiniteDimensional (FractionRing (MvPolynomial σ k)) L] :
    Module.Finite (MvPolynomial σ k) (integralClosure (MvPolynomial σ k) L) := by
  classical
  let R := MvPolynomial σ k
  let K := FractionRing R
  let p := ringExpChar k
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  let b := Module.finBasis K L
  obtain ⟨e, he⟩ := exists_separable_power_finset (K := K) p (Finset.univ.image (fun i ↦ b i))
  have hsep (i) : IsSeparable K ((b i)^(p^e)) := he _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let g := fun i ↦ minpoly K ((b i)^(p^e))
  let C := Finset.univ.biUnion fun i ↦ (g i).support.image (g i).coeff
  let Ω₀ := AlgebraicClosure k
  have : ExpChar Ω₀ p := expChar_of_injective_algebraMap (algebraMap k Ω₀).injective p
  obtain ⟨T, hT, ht⟩ := finite_fraction_root_cover Ω₀ p e C
  let S := MvPolynomial σ T
  have : IsIntegrallyClosed S := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let K' := FractionRing S
  have hq := pow_pos (expChar_pos k p) e
  let ψ := polynomialRootCover (σ := σ) (k := k) (k' := T) (p^e)
  let φ := fractionRootCover (σ := σ) (k := k) (k' := T) hq
  let : Algebra R S := ψ.toAlgebra
  have : Module.Finite R S := polynomialRootCover_finite hq
  let : Algebra K K' := φ.toAlgebra
  let : IsScalarTower R K K' := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := K') (fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S K']; exact (fractionRootCover_map hq r).symm)
  let Ω := AlgebraicClosure K'
  have : ExpChar K' p := expChar_of_injective_algebraMap (algebraMap K K').injective p
  have : ExpChar Ω p := expChar_of_injective_algebraMap (algebraMap K' Ω).injective p
  let f : L →ₐ[K] Ω := IsAlgClosed.lift
  apply finite_using_compositum (S := S) (K' := K') b f
  intro i
  apply isSeparable_image_of_roots p e f (b i) (hsep i)
  intro j
  by_cases hj : j ∈ (g i).support
  · exact ht _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hj⟩)
  · refine ⟨0, ?_⟩
    change (0 : K')^(p^e) = φ ((g i).coeff j)
    rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_pow hq.ne']

end TruthMines.Core.RingTheory.FiniteNormalization

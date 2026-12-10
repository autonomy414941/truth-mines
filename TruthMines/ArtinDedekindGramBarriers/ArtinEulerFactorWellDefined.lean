import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Unconditional Existence, Uniqueness, and Additivity of Local Artin Euler Factors

This module analyzes the exact Lean definitions of `ArtinHolomorphy.lean` from Levent Alpöge's
41-statement archive (7 December 2026) and proves unconditionally:

1. **Existence at every prime (including ramified primes)** (`exists_isEulerFactor`): for every
   Galois extension `L/K` of number fields, every complex representation
   `ρ : Representation ℂ (L ≃ₐ[K] L) V`, and every height-one prime `v` of `𝓞 K`, there exists a
   local polynomial `P : ℂ → ℂ` satisfying `IsEulerFactor ρ v P`. This discharges the first
   conjunct of Alpöge's `ArtinConjecture` unconditionally for all representations.
2. **Unconditional uniqueness / well-definedness** (`isEulerFactor_unique`): if `P₁` and `P₂` both
   satisfy `IsEulerFactor ρ v P`, then `P₁ = P₂`, independent of the choice of prime `Q` above `v`
   and independent of the choice of Frobenius lift `σ` modulo the inertia subgroup `Q.inertia`.
3. **Equivalence with canonical Euler-product holomorphy**
   (`artinConjecture_iff_canonicalHolomorphy`): Alpöge's universally quantified `ArtinConjecture`
   is unconditionally equivalent to entire continuation of the single canonical Euler product built
   from `canonicalEulerFactor ρ v`.
4. **Trivial and direct-sum formalism** (`isEulerFactor_trivial_one`, `isEulerFactor_prod`): at
   every prime `v` (ramified or unramified), the 1-dimensional trivial representation has local
   Euler factor `1 - z`, and the direct sum `ρ₁.prod ρ₂` on `V₁ × V₂` has local Euler factor
   `P₁ z * P₂ z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinDedekindGramBarriers

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

section Definitions

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Subspace of inertia invariants `V^{I_Q}` at a prime ideal `Q` of `𝓞 L`, matching
`ArtinHolomorphy.ArtinLSeries.inertiaInvariants` verbatim. -/
def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

/-- Arithmetic Frobenius condition `σ • x ≡ x ^ #(𝓞 K ⧸ v) (mod Q)` for all `x : 𝓞 L`, matching
`ArtinHolomorphy.ArtinLSeries.IsFrobeniusAt` verbatim. -/
def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

/-- Local Artin Euler factor predicate `det(1 - z • (ρ(σ)|_{V^{I_Q}}))`, matching
`ArtinHolomorphy.ArtinLSeries.IsEulerFactor` verbatim. -/
def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

/-- Alpöge's exact `ArtinHolomorphy.ArtinLSeries.ArtinConjecture` proposition. -/
def ArtinConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

end Definitions

section LocalWellDefinedness

lemma ringOfIntegers_coe_smul {K L : Type} [Field K] [Field L] [Algebra K L]
    (g : L ≃ₐ[K] L) (b : 𝓞 L) : ((g • b : 𝓞 L) : L) = g (b : L) := rfl

instance ringOfIntegers_smulCommClass {K L : Type} [Field K] [Field L] [Algebra K L] :
    SMulCommClass (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) where
  smul_comm g a b := by
    apply RingOfIntegers.ext
    have hmul : (a • b : 𝓞 L) = algebraMap (𝓞 K) (𝓞 L) a * b := Algebra.smul_def a b
    have hmul2 : (a • (g • b) : 𝓞 L) = algebraMap (𝓞 K) (𝓞 L) a * (g • b) :=
      Algebra.smul_def a (g • b)
    rw [hmul, hmul2, ringOfIntegers_coe_smul]
    change g (((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) * (b : L)) =
      ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) * ((g • b : 𝓞 L) : L)
    rw [map_mul, ringOfIntegers_coe_smul]
    have hfix : g ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) =
        ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) := by
      change g (algebraMap (𝓞 K) L a) = algebraMap (𝓞 K) L a
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K L, AlgEquiv.commutes]
    rw [hfix]

/-- The Galois action of `L ≃ₐ[K] L` on `𝓞 L` has fixed subring `𝓞 K` whenever `L/K` is Galois. -/
instance ringOfIntegers_isInvariant {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) := by
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  refine ⟨fun b hb => ?_⟩
  have hfix : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    rintro ⟨g, -⟩
    change g (b : L) = (b : L)
    rw [← ringOfIntegers_coe_smul, hb g]
  have htop : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ :=
    ((IsGalois.tfae (F := K) (E := L)).out 1 2).mp ‹IsGalois K L›
  rw [htop, IntermediateField.mem_bot] at hfix
  rcases hfix with ⟨k, hk⟩
  have hintL : IsIntegral (𝓞 K) (algebraMap (𝓞 L) L b) :=
    isIntegral_algebraMap_iff.mpr (Algebra.IsIntegral.isIntegral b)
  change IsIntegral (𝓞 K) (b : L) at hintL
  rw [← hk] at hintL
  have hintK : IsIntegral (𝓞 K) k := isIntegral_algebraMap_iff.mp hintL
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hintK
  refine ⟨a, RingOfIntegers.ext ?_⟩
  simpa only [← IsScalarTower.algebraMap_apply] using hk

lemma mem_inertiaInvariants_iff {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) (x : V) :
    x ∈ inertiaInvariants ρ Q ↔ ∀ τ ∈ Q.inertia (L ≃ₐ[K] L), ρ τ x = x :=
  ⟨fun hx τ hτ => hx ⟨τ, hτ⟩, fun hx ⟨τ, hτ⟩ => hx τ hτ⟩

/-- Applying `ρ τ` maps `V^{I_Q}` isomorphically onto `V^{I_{τ • Q}}`. -/
def inertiaInvariantsConjEquiv {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) (τ : L ≃ₐ[K] L) :
    inertiaInvariants ρ Q ≃ₗ[ℂ] inertiaInvariants ρ (τ • Q) := by
  have hfwd : ∀ x ∈ inertiaInvariants ρ Q, ρ τ x ∈ inertiaInvariants ρ (τ • Q) := by
    intro x hx
    rw [mem_inertiaInvariants_iff] at hx ⊢
    intro γ hγ
    rw [Ideal.inertia_smul] at hγ
    rcases Subgroup.mem_map.mp hγ with ⟨η, hη, rfl⟩
    change ρ (τ * η * τ⁻¹) (ρ τ x) = ρ τ x
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have hinv : ρ τ⁻¹ (ρ τ x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hinv, hx η hη]
  have hbwd : ∀ y ∈ inertiaInvariants ρ (τ • Q), ρ τ⁻¹ y ∈ inertiaInvariants ρ Q := by
    intro y hy
    rw [mem_inertiaInvariants_iff] at hy ⊢
    intro η hη
    have hγ : τ * η * τ⁻¹ ∈ (τ • Q).inertia (L ≃ₐ[K] L) := by
      rw [Ideal.inertia_smul]
      exact Subgroup.mem_map.mpr ⟨η, hη, rfl⟩
    have := congrArg (ρ τ⁻¹) (hy (τ * η * τ⁻¹) hγ)
    change ρ τ⁻¹ (ρ (τ * η * τ⁻¹) y) = ρ τ⁻¹ y at this
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      ← Module.End.mul_apply (ρ τ⁻¹) (ρ τ), ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at this
    exact this
  refine LinearEquiv.ofLinearMap
    ((ρ τ).restrict (p := inertiaInvariants ρ Q) (q := inertiaInvariants ρ (τ • Q)) hfwd)
    ((ρ τ⁻¹).restrict (p := inertiaInvariants ρ (τ • Q)) (q := inertiaInvariants ρ Q) hbwd) ?_ ?_
  · ext ⟨y, hy⟩
    change ρ τ (ρ τ⁻¹ y) = y
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  · ext ⟨x, hx⟩
    change ρ τ⁻¹ (ρ τ x) = x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma isFrobeniusAt_iff_isArithFrobAt {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L} {Q : Ideal (𝓞 L)}
    (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    IsFrobeniusAt v σ Q ↔ IsArithFrobAt (𝓞 K) σ Q := by
  have hunder : Q.under (𝓞 K) = v.asIdeal := hQ
  unfold IsFrobeniusAt IsArithFrobAt AlgHom.IsArithFrobAt
  rw [hunder]
  rfl

/-- Any arithmetic Frobenius `σ` at a prime `Q` stabilizes `Q`, hence normalizes `Q.inertia` and
preserves `inertiaInvariants ρ Q`. -/
lemma frobenius_maps_inertiaInvariants {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L}
    {Q : Ideal (𝓞 L)} [Q.IsPrime]
    (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) (hσ : IsFrobeniusAt v σ Q) :
    ∀ x ∈ inertiaInvariants ρ Q, ρ σ x ∈ inertiaInvariants ρ Q := by
  have harith : IsArithFrobAt (𝓞 K) σ Q := (isFrobeniusAt_iff_isArithFrobAt hQ).mp hσ
  have hstab : σ • Q = Q := harith.mem_stabilizer
  intro x hx
  have himg : ρ σ x ∈ inertiaInvariants ρ (σ • Q) :=
    ((inertiaInvariantsConjEquiv ρ Q σ) ⟨x, hx⟩).2
  rwa [hstab] at himg

/-- For every prime ideal `v` of `HeightOneSpectrum (𝓞 K)` in an extension `L/K` of number fields,
there exists a prime ideal `Q` of `𝓞 L` lying over `v.asIdeal` with finite residue field. -/
lemma exists_prime_over_heightOne {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
      Q ≠ ⊥ ∧ Finite (𝓞 L ⧸ Q) := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
    intro a b hab
    apply RingOfIntegers.ext
    have hL : algebraMap K L (algebraMap (𝓞 K) K a) = algebraMap K L (algebraMap (𝓞 K) K b) := by
      simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap (𝓞 L) L) hab
    exact (algebraMap K L).injective hL
  have hvp : v.asIdeal.IsPrime := v.isPrime
  have hker : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, hQprime, hQcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain v.asIdeal (S := 𝓞 L) hker
  have hQne : Q ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    rw [← hQcomap, Ideal.under, hbot]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun hx => hinj (hx.trans (map_zero _).symm), fun hx => by subst hx; exact map_zero _⟩
  have hfin : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQne
  exact ⟨Q, hQprime, hQcomap, hQne, hfin⟩

/-- **Unconditional existence of local Artin Euler factors at all primes (ramified included)**:
discharges the first conjunct of Alpöge's `ArtinConjecture` unconditionally for every representation
`ρ` of `Gal(L/K)`. -/
theorem exists_isEulerFactor {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ P : ℂ → ℂ, IsEulerFactor ρ v P := by
  obtain ⟨Q, hQprime, hQcomap, _, hQfin⟩ := exists_prime_over_heightOne (K := K) (L := L) v
  have : Q.IsPrime := hQprime
  have : Finite (𝓞 L ⧸ Q) := hQfin
  obtain ⟨σ, hσ_arith⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  have hσ : IsFrobeniusAt v σ Q := (isFrobeniusAt_iff_isArithFrobAt hQcomap).mpr hσ_arith
  let A : Module.End ℂ (inertiaInvariants ρ Q) :=
    (ρ σ).restrict (frobenius_maps_inertiaInvariants ρ hQcomap hσ)
  refine ⟨fun z => LinearMap.det (1 - z • A), Q, hQprime, hQcomap, σ, hσ, A, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl

/-- **Unconditional uniqueness of local Artin Euler factors at all primes (ramified included)**:
any two choices `(Q₁, σ₁, A₁)` and `(Q₂, σ₂, A₂)` over the same prime `v` produce identical local
Euler polynomials `P₁ = P₂`. -/
theorem isEulerFactor_unique {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    {P₁ P₂ : ℂ → ℂ} (h₁ : IsEulerFactor ρ v P₁) (h₂ : IsEulerFactor ρ v P₂) :
    P₁ = P₂ := by
  rcases h₁ with ⟨Q₁, hQ₁p, hQ₁c, σ₁, hσ₁, A₁, hA₁, hP₁⟩
  rcases h₂ with ⟨Q₂, hQ₂p, hQ₂c, σ₂, hσ₂, A₂, hA₂, hP₂⟩
  have : Q₁.IsPrime := hQ₁p
  have : Q₂.IsPrime := hQ₂p
  have hunder : Q₁.under (𝓞 K) = Q₂.under (𝓞 K) := hQ₁c.trans hQ₂c.symm
  obtain ⟨τ, hτ⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) Q₁ Q₂ hunder
  subst hτ
  have harith₁ : IsArithFrobAt (𝓞 K) σ₁ Q₁ := (isFrobeniusAt_iff_isArithFrobAt hQ₁c).mp hσ₁
  have harith₂ : IsArithFrobAt (𝓞 K) σ₂ (τ • Q₁) := (isFrobeniusAt_iff_isArithFrobAt hQ₂c).mp hσ₂
  have harith_conj : IsArithFrobAt (𝓞 K) (τ * σ₁ * τ⁻¹) (τ • Q₁) := harith₁.conj τ
  have hdiff_inertia : (τ * σ₁ * τ⁻¹) * σ₂⁻¹ ∈ (τ • Q₁).inertia (L ≃ₐ[K] L) :=
    harith_conj.mul_inv_mem_inertia harith₂
  let e : inertiaInvariants ρ Q₁ ≃ₗ[ℂ] inertiaInvariants ρ (τ • Q₁) :=
    inertiaInvariantsConjEquiv ρ Q₁ τ
  have hconj_A : A₂ = (e : inertiaInvariants ρ Q₁ →ₗ[ℂ] inertiaInvariants ρ (τ • Q₁)) ∘ₗ
      A₁ ∘ₗ (e.symm : inertiaInvariants ρ (τ • Q₁) →ₗ[ℂ] inertiaInvariants ρ Q₁) := by
    ext x
    have he_symm : (e.symm x : V) = ρ τ⁻¹ (x : V) := rfl
    have he_app : ∀ w : inertiaInvariants ρ Q₁, (e w : V) = ρ τ (w : V) := fun _ => rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      he_app, hA₁, he_symm, hA₂]
    have hσ₂x : ρ σ₂ (x : V) ∈ inertiaInvariants ρ (τ • Q₁) :=
      frobenius_maps_inertiaInvariants ρ hQ₂c hσ₂ (x : V) x.2
    have hfix : ρ ((τ * σ₁ * τ⁻¹) * σ₂⁻¹) (ρ σ₂ (x : V)) = ρ σ₂ (x : V) :=
      (mem_inertiaInvariants_iff ρ (τ • Q₁) (ρ σ₂ (x : V))).mp hσ₂x _ hdiff_inertia
    rw [map_mul, Module.End.mul_apply, ← Module.End.mul_apply (ρ σ₂⁻¹) (ρ σ₂), ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply] at hfix
    rw [← hfix, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  funext z
  rw [hP₁ z, hP₂ z, hconj_A]
  have hlin : (1 : Module.End ℂ (inertiaInvariants ρ (τ • Q₁))) -
      z • ((e : inertiaInvariants ρ Q₁ →ₗ[ℂ] inertiaInvariants ρ (τ • Q₁)) ∘ₗ A₁ ∘ₗ
        (e.symm : inertiaInvariants ρ (τ • Q₁) →ₗ[ℂ] inertiaInvariants ρ Q₁)) =
      (e : inertiaInvariants ρ Q₁ →ₗ[ℂ] inertiaInvariants ρ (τ • Q₁)) ∘ₗ (1 - z • A₁) ∘ₗ
        (e.symm : inertiaInvariants ρ (τ • Q₁) →ₗ[ℂ] inertiaInvariants ρ Q₁) := by
    ext x
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, map_smul, LinearEquiv.apply_symm_apply]
  rw [hlin, LinearMap.det_conj]

/-- The unique canonical local Artin Euler factor polynomial `P_{ρ, v}(z)` at any prime `v` of `𝓞 K`
(including ramified primes). -/
def canonicalEulerFactor {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) : ℂ → ℂ :=
  (exists_isEulerFactor ρ v).choose

lemma canonicalEulerFactor_spec {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) :
    IsEulerFactor ρ v (canonicalEulerFactor ρ v) :=
  (exists_isEulerFactor ρ v).choose_spec

lemma isEulerFactor_iff_eq_canonical {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ) :
    IsEulerFactor ρ v P ↔ P = canonicalEulerFactor ρ v :=
  ⟨fun h => isEulerFactor_unique ρ v h (canonicalEulerFactor_spec ρ v),
   fun h => h ▸ canonicalEulerFactor_spec ρ v⟩

/-- **Non-weakening equivalence reduction of Alpöge's `ArtinConjecture`**: because local Euler
factors unconditionally exist and are unique at every prime (ramified or unramified), `ArtinConjecture`
is equivalent to entire continuation of the single canonical Euler product. -/
theorem artinConjecture_iff_canonicalHolomorphy :
    ArtinConjecture ↔
      ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
        [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
        (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
        (∃ g, ρ g ≠ 1) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
          HasProd
            (fun v : HeightOneSpectrum (𝓞 K) =>
              (canonicalEulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (f s) := by
  constructor
  · intro h K L _ _ _ _ _ _ V _ _ _ ρ hnt hirr hne
    exact (h K L V ρ hnt hirr hne).2 (canonicalEulerFactor ρ) (canonicalEulerFactor_spec ρ)
  · intro h K L _ _ _ _ _ _ V _ _ _ ρ hnt hirr hne
    refine ⟨fun v => exists_isEulerFactor ρ v, fun P hP => ?_⟩
    have hPeq : P = canonicalEulerFactor ρ := funext fun v =>
      (isEulerFactor_iff_eq_canonical ρ v (P v)).mp (hP v)
    rw [hPeq]
    exact h K L V ρ hnt hirr hne

/-- At every prime `v` (ramified or unramified), the 1-dimensional trivial representation on `ℂ`
has local Artin Euler factor `P(z) = 1 - z`. -/
theorem isEulerFactor_trivial_one {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsEulerFactor (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) v (fun z => 1 - z) := by
  obtain ⟨Q, hQprime, hQcomap, _, hQfin⟩ := exists_prime_over_heightOne (K := K) (L := L) v
  have : Q.IsPrime := hQprime
  have : Finite (𝓞 L ⧸ Q) := hQfin
  obtain ⟨σ, hσ_arith⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  have hσ : IsFrobeniusAt v σ Q := (isFrobeniusAt_iff_isArithFrobAt hQcomap).mpr hσ_arith
  refine ⟨Q, hQprime, hQcomap, σ, hσ, 1, (fun _ => rfl), fun z => ?_⟩
  have htop : inertiaInvariants (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) Q = ⊤ := by
    ext x; simp [inertiaInvariants]
  let e : inertiaInvariants (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) Q ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofTop _ htop
  have hlin : (1 : Module.End ℂ (inertiaInvariants (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) Q)) -
      z • (1 : Module.End ℂ _) = (1 - z) • (1 : Module.End ℂ _) := by
    ext x; simp [sub_smul]
  rw [hlin, LinearMap.det_smul, Module.End.one_eq_id, LinearMap.det_id, mul_one]
  have hrank : Module.finrank ℂ (inertiaInvariants (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) Q) = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  rw [hrank, pow_one]

/-- Direct-sum multiplicativity of local Artin Euler factors at all primes (including ramified
primes): if `P₁` and `P₂` are the local Euler factors of `ρ₁` and `ρ₂` at `v`, then
`fun z => P₁ z * P₂ z` is the local Euler factor of `ρ₁.prod ρ₂` on `V₁ × V₂` at `v`. -/
theorem isEulerFactor_prod {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ (L ≃ₐ[K] L) V₁) (ρ₂ : Representation ℂ (L ≃ₐ[K] L) V₂)
    (v : HeightOneSpectrum (𝓞 K)) {P₁ P₂ : ℂ → ℂ}
    (h₁ : IsEulerFactor ρ₁ v P₁) (h₂ : IsEulerFactor ρ₂ v P₂) :
    IsEulerFactor (ρ₁.prod ρ₂) v (fun z => P₁ z * P₂ z) := by
  obtain ⟨Q, hQprime, hQcomap, _, hQfin⟩ := exists_prime_over_heightOne (K := K) (L := L) v
  have : Q.IsPrime := hQprime
  have : Finite (𝓞 L ⧸ Q) := hQfin
  obtain ⟨σ, hσ_arith⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  have hσ : IsFrobeniusAt v σ Q := (isFrobeniusAt_iff_isArithFrobAt hQcomap).mpr hσ_arith
  let A₁ : Module.End ℂ (inertiaInvariants ρ₁ Q) :=
    (ρ₁ σ).restrict (frobenius_maps_inertiaInvariants ρ₁ hQcomap hσ)
  let A₂ : Module.End ℂ (inertiaInvariants ρ₂ Q) :=
    (ρ₂ σ).restrict (frobenius_maps_inertiaInvariants ρ₂ hQcomap hσ)
  let A : Module.End ℂ (inertiaInvariants (ρ₁.prod ρ₂) Q) :=
    ((ρ₁.prod ρ₂) σ).restrict (frobenius_maps_inertiaInvariants (ρ₁.prod ρ₂) hQcomap hσ)
  have hP₁_eq : P₁ = fun z => LinearMap.det (1 - z • A₁) :=
    isEulerFactor_unique ρ₁ v h₁ ⟨Q, hQprime, hQcomap, σ, hσ, A₁, (fun _ => rfl), (fun _ => rfl)⟩
  have hP₂_eq : P₂ = fun z => LinearMap.det (1 - z • A₂) :=
    isEulerFactor_unique ρ₂ v h₂ ⟨Q, hQprime, hQcomap, σ, hσ, A₂, (fun _ => rfl), (fun _ => rfl)⟩
  let e : inertiaInvariants (ρ₁.prod ρ₂) Q ≃ₗ[ℂ]
      (inertiaInvariants ρ₁ Q × inertiaInvariants ρ₂ Q) :=
    { toFun := fun x =>
        (⟨x.1.1, (mem_inertiaInvariants_iff ρ₁ Q x.1.1).mpr fun τ hτ =>
            congrArg Prod.fst ((mem_inertiaInvariants_iff (ρ₁.prod ρ₂) Q x.1).mp x.2 τ hτ)⟩,
         ⟨x.1.2, (mem_inertiaInvariants_iff ρ₂ Q x.1.2).mpr fun τ hτ =>
            congrArg Prod.snd ((mem_inertiaInvariants_iff (ρ₁.prod ρ₂) Q x.1).mp x.2 τ hτ)⟩)
      invFun := fun y =>
        ⟨(y.1.1, y.2.1), (mem_inertiaInvariants_iff (ρ₁.prod ρ₂) Q (y.1.1, y.2.1)).mpr fun τ hτ =>
          Prod.ext ((mem_inertiaInvariants_iff ρ₁ Q y.1.1).mp y.1.2 τ hτ)
            ((mem_inertiaInvariants_iff ρ₂ Q y.2.1).mp y.2.2 τ hτ)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  refine ⟨Q, hQprime, hQcomap, σ, hσ, A, (fun _ => rfl), fun z => ?_⟩
  rw [hP₁_eq, hP₂_eq]
  have hconj :
      (e : inertiaInvariants (ρ₁.prod ρ₂) Q →ₗ[ℂ]
          (inertiaInvariants ρ₁ Q × inertiaInvariants ρ₂ Q)) ∘ₗ
        (1 - z • A) ∘ₗ
        (e.symm : (inertiaInvariants ρ₁ Q × inertiaInvariants ρ₂ Q) →ₗ[ℂ]
          inertiaInvariants (ρ₁.prod ρ₂) Q) =
      (1 - z • A₁).prodMap (1 - z • A₂) := by
    ext ⟨u, w⟩ <;> rfl
  rw [← LinearMap.det_conj (1 - z • A) e, hconj, LinearMap.det_prodMap]

end LocalWellDefinedness

end

end TruthMines.ArtinDedekindGramBarriers

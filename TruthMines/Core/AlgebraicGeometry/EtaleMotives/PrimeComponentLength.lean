/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Length

/-! # Measuring a module at its actual minimal components

Localize the module at each minimal prime of its base. Its length there is
finite; a prime cyclic factor contributes exactly at the matching component.
This records nilpotent multiplicities, rather than counting components.
-/

@[expose] public noncomputable section
open Function LinearMap Module
open scoped TensorProduct Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v w t
variable {R : Type u} [CommRing R]

/-- Use a ring's minimal ideal prime as a point of its actual spectrum. -/
abbrev componentPrime (p : minimalPrimes R) : PrimeSpectrum R := ⟨p.1,p.2.isPrime⟩

/-- Length over the actual local ring at a prime, not over its residue field. -/
def localComponentLength (p : PrimeSpectrum R) (M : Type v) [AddCommGroup M] [Module R M] : ℕ∞ :=
  length (Localization.AtPrime p.asIdeal) ((Localization.AtPrime p.asIdeal) ⊗[R] M)

/-- The multiplicity of the component of a scheme's local affine chart at
the prime: the length of the localized ring over itself. -/
def localRingMultiplicity (p : PrimeSpectrum R) : ℕ∞ :=
  length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)

theorem localComponentLength_ring (p : PrimeSpectrum R) :
    localComponentLength p R = localRingMultiplicity p :=
  (TensorProduct.AlgebraTensorModule.rid R (Localization.AtPrime p.asIdeal) _).length_eq

private theorem minimalLocalization_artinian [IsNoetherianRing R] (p : PrimeSpectrum R)
    (hp : p.asIdeal ∈ minimalPrimes R) : IsArtinianRing (Localization.AtPrime p.asIdeal) := by
  rw [isArtinianRing_iff_krullDimLE_zero,Ring.krullDimLE_iff,
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal),Ideal.height_eq_zero_iff.mpr hp]
  simp

theorem localComponentLength_ne_top [IsNoetherianRing R] (p : PrimeSpectrum R)
    (hp : p.asIdeal ∈ minimalPrimes R) (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : localComponentLength p M ≠ ⊤ := by
  let := minimalLocalization_artinian p hp
  exact Module.length_ne_top

variable {A : Type v} {B : Type w} {C : Type t} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

theorem localComponentLength_exact (p : PrimeSpectrum R) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Injective f) (hg : Surjective g) (he : Exact f g) :
    localComponentLength p B = localComponentLength p A + localComponentLength p C := by
  let T := Localization.AtPrime p.asIdeal
  apply Module.length_eq_add_of_exact (f.baseChange T) (g.baseChange T)
  · exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  · exact g.baseChange_surjective T hg
  · exact Module.Flat.lTensor_exact T he

theorem localComponentLength_equiv (p : PrimeSpectrum R) (e : A ≃ₗ[R] B) :
    localComponentLength p A = localComponentLength p B :=
  (e.baseChange R (Localization.AtPrime p.asIdeal) A B).length_eq

/-- A prime quotient contributes its residue field at the identical prime and
zero elsewhere when the two primes cannot be strictly nested in that order. -/
theorem localComponentLength_primeQuot_of_le_eq (p q : PrimeSpectrum R)
    (hqp : q.asIdeal ≤ p.asIdeal → q = p) :
    localComponentLength p (R ⧸ q.asIdeal) = if q = p then 1 else 0 := by
  let T := Localization.AtPrime p.asIdeal
  change length T (T ⊗[R] (R ⧸ q.asIdeal)) = _
  rw [← (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T q.asIdeal).toLinearEquiv.length_eq]
  by_cases h : q = p
  · subst q
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal T]
    simp only [ite_true]
    have : IsSimpleModule T (T ⧸ IsLocalRing.maximalIdeal T) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal T))
    exact Module.length_eq_one _ _
  · have hn : ¬ q.asIdeal ≤ p.asIdeal := fun hle ↦ h (hqp hle)
    obtain ⟨s,hs,hsp⟩ := IsConcreteLE.not_le_iff_exists.mp hn
    have hunit : IsUnit (algebraMap R T s) := IsLocalization.map_units T
      (⟨s,hsp⟩ : p.asIdeal.primeCompl)
    have ht : q.asIdeal.map (algebraMap R T) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs) hunit
    rw [ht]; simp only [h,ite_false]
    exact Module.length_eq_zero

/-- For a prime quotient only the very same minimal prime can contribute, and then
the localized module is precisely the residue field, of length one. -/
theorem localComponentLength_primeQuot (p q : PrimeSpectrum R) (hp : p.asIdeal ∈ minimalPrimes R) :
    localComponentLength p (R ⧸ q.asIdeal) = if q = p then 1 else 0 :=
  localComponentLength_primeQuot_of_le_eq p q fun hle ↦
    PrimeSpectrum.ext (hle.antisymm (hp.2 ⟨q.isPrime,bot_le⟩ hle))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

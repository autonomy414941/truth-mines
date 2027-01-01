/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrimeComponentLength
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EquationIndexPrimeFactors

/-! # Associativity of length for a divisor in dimension one

At each minimal prime the coefficient is the length of the actual localization
of the module. Multiplying it by the order on the corresponding reduced
component and summing gives the Koszul Euler characteristic of the parameter.
In particular this computes a principal divisor in the presence of nilpotent
generic thickenings; no Cohen–Macaulay hypothesis is needed on a test module.
-/

@[expose] public noncomputable section
open Function LinearMap Module
open scoped Classical TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v w
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
local instance : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype


private def componentSum (a : R) (M : Type v) [AddCommGroup M] [Module R M] : ℤ :=
  ∑ p : minimalPrimes R, ((localComponentLength (componentPrime p) M).toNat : ℤ) *
    ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat : ℤ)

private theorem componentSum_equiv (a : R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) : componentSum a M = componentSum a N := by
  unfold componentSum
  exact Finset.sum_congr rfl fun p _ ↦ by rw [localComponentLength_equiv _ e]

private theorem componentSum_exact (a : R) {A B C : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Module.Finite R A] [Module.Finite R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Injective f) (hg : Surjective g) (he : Exact f g) :
    componentSum a B = componentSum a A + componentSum a C := by
  unfold componentSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [localComponentLength_exact _ f g hf hg he,
    ENat.toNat_add (localComponentLength_ne_top (componentPrime p) p.2 A)
      (localComponentLength_ne_top (componentPrime p) p.2 C),Nat.cast_add,add_mul]

private theorem componentSum_prime (a : R) (q : PrimeSpectrum R) :
    componentSum a (R ⧸ q.asIdeal) = if q.asIdeal ∈ minimalPrimes R then
      ((Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal a)).toNat : ℤ) else 0 := by
  unfold componentSum
  by_cases hq : q.asIdeal ∈ minimalPrimes R
  · let p : minimalPrimes R := ⟨q.asIdeal,hq⟩
    simp only [hq,ite_true]; rw [Finset.sum_eq_single p]
    · simp [localComponentLength_primeQuot (componentPrime p) q p.2,p,componentPrime]
    · intro b _ hbp
      have hne : q ≠ componentPrime b := fun h ↦ hbp (Subtype.ext (congrArg PrimeSpectrum.asIdeal h.symm))
      simp [localComponentLength_primeQuot (componentPrime b) q b.2,hne]
    · simp
  · simp only [hq,ite_false]
    apply Finset.sum_eq_zero
    intro p _
    have hne : q ≠ componentPrime p := fun h ↦ hq (h ▸ p.2)
    simp [localComponentLength_primeQuot (componentPrime p) q p.2,hne]

private theorem index_eq_componentSum [Ring.KrullDimLE 1 R] (a : R) (ha : ∀ p ∈ minimalPrimes R, a ∉ p)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    localEquationIndex a M = componentSum a M := by
  induction ‹Module.Finite R M› using
      IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N => simp [localEquationIndex,componentSum,localComponentLength]
  | quotient N q e =>
    rw [localParameterIndex_equiv (finiteLength_principal_of_avoids_minimal ha) e,componentSum_equiv a e,componentSum_prime]
    by_cases hq : q.asIdeal ∈ minimalPrimes R
    · have hz : Ideal.Quotient.mk q.asIdeal a ≠ 0 := by
        intro h
        exact ha q.asIdeal hq ((Ideal.Quotient.eq_zero_iff_mem).mp h)
      simp only [hq,ite_true]
      exact localEquationIndex_quotient_ord _ (mem_nonZeroDivisors_iff_ne_zero.mpr hz)
    · simpa [hq] using (localEquationIndex_prime_not_minimal (a := a) q hq)
  | exact A B C f g hf hg he hA hC =>
    rw [localParameterIndex_exact (finiteLength_principal_of_avoids_minimal ha) f g hf hg he,componentSum_exact a f g hf hg he,hA,hC]

/-- The one-dimensional associativity formula for a parameter and any finite
module. The local multiplicities are lengths at the actual minimal primes of
the ring. Zero-dimensional factors cancel on the left. -/
theorem localParameterIndex_associativity [Ring.KrullDimLE 1 R] (a : R) (ha : ∀ p ∈ minimalPrimes R, a ∉ p)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    localEquationIndex a M =
      ∑ p : minimalPrimes R, ((localComponentLength ⟨p.1,p.2.isPrime⟩ M).toNat : ℤ) *
        ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat : ℤ) :=
  index_eq_componentSum a ha M

/-- The one-dimensional associativity formula for a parameter and any finite
module. The local multiplicities are lengths at the actual minimal primes of
the ring. Zero-dimensional factors cancel on the left. -/
theorem localEquationIndex_associativity [Ring.KrullDimLE 1 R] (a : R) (ha : a ∈ nonZeroDivisors R)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    localEquationIndex a M =
      ∑ p : minimalPrimes R, ((localComponentLength ⟨p.1,p.2.isPrime⟩ M).toNat : ℤ) *
        ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat : ℤ) :=
  localParameterIndex_associativity a (fun _ hp hx ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hx hp ha) M

/-- Associativity of the ordinary equation order on an arbitrary Noetherian
ring of dimension at most one, explicitly weighted by the lengths of its
minimal local rings. In particular the reduced union of components may not
be substituted for the scheme itself. -/
theorem ord_associativity [Ring.KrullDimLE 1 R] (a : R) (ha : a ∈ nonZeroDivisors R) :
    ((Ring.ord R a).toNat : ℤ) =
      ∑ p : minimalPrimes R, ((localRingMultiplicity ⟨p.1,p.2.isPrime⟩).toNat : ℤ) *
        ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat : ℤ) := by
  have h := localEquationIndex_associativity a ha R
  have e := localEquationIndex_surjectiveAlgebra_ord (a := a) R Function.surjective_id ha
  change localEquationIndex a R = ((Ring.ord R a).toNat : ℤ) at e
  rw [← e,h]
  simp only [localComponentLength_ring]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Retained the local norm comparison, exposed its prime equivalence and
-- conclusion, and updated the subject imports and namespace.
module

public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.GrossKuzmin
public import Mathlib.Algebra.FiniteSupport.Basic
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.GrossKuzmin

/-! # Local norm logarithms in the regulator -/

noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms

open NumberField TruthMines.Core.NumberTheory.Arith

attribute [local instance 2000] Valued.completable AddCommGroup.toAddCommMonoid

/-- The finite primes of a number field over a given rational prime. -/
public abbrev PrimeAbove (F : Type) [Field F] [NumberField F] (p : ℕ) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

/-- The sum of the normalized logarithms over embeddings inducing a place above p. -/
@[expose] public noncomputable def embeddingLogSum {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PrimeAbove F p) (u : F) : ℂ_[p] := by
  classical
  exact ∑ᶠ σ : F →+* ℂ_[p],
    if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
      PadicComplex.log (σ u)
    else 0

/-- The logarithm of the local norm, recovered as a value in ℚ_[p]. -/
@[expose] public noncomputable def localNormLog {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (u : F) (v : PrimeAbove F p) : ℚ_[p] :=
  Classical.epsilon fun x => algebraMap ℚ_[p] ℂ_[p] x = embeddingLogSum v u

@[expose] public def primeAboveEquiv (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] : PPlace F p ≃ PrimeAbove F p :=
  Equiv.subtypeEquivRight fun v => (v.prime_mem_iff p (Fact.out : p.Prime)).symm

private theorem inducesPlace_iff {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PPlace F p) (σ : F →+* ℂ_[p]) :
    (∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal) ↔ PPlace.ofHom p σ = v := by
  have hs (a : 𝓞 F) : ‖σ (a : F)‖ < 1 ↔ a ∈ (PPlace.ofHom p σ).val.asIdeal := by
    rw [← PPlace.abv_ofHom p σ, FinPlace.abv_lt_one_iff]
  constructor
  · intro h
    apply Subtype.ext
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    exact (hs a).symm.trans (h a)
  · rintro rfl
    exact hs

public theorem localNormLog_eq {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (u : F) (v : PPlace F p) :
    localNormLog u (primeAboveEquiv F p v) = normLog p u v := by
  classical
  have h : algebraMap ℚ_[p] ℂ_[p] (normLog p u v) =
      embeddingLogSum (primeAboveEquiv F p v) u := by
    rw [NormLog.sum_fiber, embeddingLogSum, finsum_eq_sum_of_fintype]
    have hcondition (σ : F →+* ℂ_[p]) :
        (∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ (primeAboveEquiv F p v).val.asIdeal) ↔
          PPlace.ofHom p σ = v := inducesPlace_iff v σ
    simp_rw [hcondition]
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun σ : F →+* ℂ_[p] => PPlace.ofHom p σ = v)
        (fun σ => PadicComplex.log (σ u)))
  have he : algebraMap ℚ_[p] ℂ_[p] (localNormLog u (primeAboveEquiv F p v)) =
      embeddingLogSum (primeAboveEquiv F p v) u :=
    Classical.epsilon_spec
      (p := fun x : ℚ_[p] => algebraMap ℚ_[p] ℂ_[p] x =
        embeddingLogSum (primeAboveEquiv F p v) u)
      ⟨normLog p u v, h⟩
  exact (algebraMap ℚ_[p] ℂ_[p]).injective (he.trans h.symm)

end TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms

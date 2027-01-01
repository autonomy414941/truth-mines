-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Global index ideals and reduced monogenic ideal coefficients -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField UniqueFactorizationMonoid IsDedekindDomain
open scoped Classical
open TruthMines.Core.NumberTheory.Arith

/-- An ideal `I ◁ (𝓞 K)[X] ⧸ (P_{a,c}(X))` has `(𝓞 K)`-Jordan–Hölder index ideal `𝔪` (`𝔪 ≠ ⊥`) if
`𝔪 ≠ ⊥`, `𝔪 · R_{a,c} ⊆ I`, and at every finite place `v : FinPlace K` its `v`-primary quotient
`R_{a,c} ⧸ (I + 𝔭_v^{v(𝔪)} R_{a,c})` has cardinality `(Nm 𝔭_v)^{v(𝔪)}`. -/
def HasIndexIdeal {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) (𝔪 : Ideal (𝓞 K)) : Prop :=
  𝔪 ≠ ⊥ ∧
    Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c)) 𝔪 ≤ I ∧
    ∀ v : FinPlace K,
      Nat.card (MonogenicOrder (𝓞 K) n a c ⧸
        (I ⊔ Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c))
          (v.asIdeal ^ multiplicity v.asIdeal 𝔪))) =
        v.asIdeal.absNorm ^ multiplicity v.asIdeal 𝔪

/-- Global count `N_{n,K}(a, c; 𝔪)` of ideals `I ◁ (𝓞 K)[X] ⧸ (P_{a,c}(X))` with index ideal `𝔪`. -/
def globalIdealCount (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder (𝓞 K) n a c) // HasIndexIdeal I 𝔪}

/-- The native unique-factorization Möbius function on number-field ideals,
in the finite-place presentation used by the existing reduced coefficients. -/
theorem idealMoebius_eq_finplace {K : Type*} [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) :
    UniqueFactorizationMonoid.moebius m =
      if m = ⊥ then 0
      else if ∃ v : FinPlace K, v.asIdeal ^ 2 ∣ m then 0
      else (-1 : ℤ) ^ Nat.card {v : FinPlace K // v.asIdeal ∣ m} := by
  classical
  by_cases hm : m = ⊥
  · rw [ite_eq_left hm, hm, ← Ideal.zero_eq_bot, moebius_zero]
  rw [ite_eq_right hm]
  have hm' : m ≠ 0 := hm
  have hs : Squarefree m ↔ ¬ ∃ v : FinPlace K, v.asIdeal ^ 2 ∣ m := by
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hm']
    constructor
    · intro h ⟨v, hv⟩
      exact h v.asIdeal v.irreducible (by simpa only [pow_two] using hv)
    · intro hn p hp hpdiv
      apply hn
      refine ⟨HeightOneSpectrum.ofPrime (irreducible_iff_prime.mp hp), ?_⟩
      change p ^ 2 ∣ m
      simpa only [pow_two] using hpdiv
  by_cases hex : ∃ v : FinPlace K, v.asIdeal ^ 2 ∣ m
  · rw [ite_eq_left hex, moebius_of_not_squarefree (fun h => hs.mp h hex)]
  · have hsq := hs.mpr hex
    rw [ite_eq_right hex, hsq.moebius_eq, factors_eq_normalizedFactors]
    have hn := (squarefree_iff_nodup_normalizedFactors hm').mp hsq
    let E : {v : FinPlace K // v.asIdeal ∣ m} ≃ (normalizedFactors m).toFinset := {
      toFun := fun v => ⟨v.1.asIdeal, Multiset.mem_toFinset.mpr
        ((mem_normalizedFactors_iff hm').mpr ⟨v.1.prime, v.2⟩)⟩
      invFun := fun p =>
        let h := (mem_normalizedFactors_iff hm').mp (Multiset.mem_toFinset.mp p.2)
        ⟨HeightOneSpectrum.ofPrime h.1, by change p.1 ∣ m; exact h.2⟩
      left_inv := fun v => Subtype.ext (HeightOneSpectrum.asIdeal_injective rfl)
      right_inv := fun p => Subtype.ext rfl }
    congr 1
    rw [← Multiset.toFinset_card_of_nodup hn, Nat.card_congr E,
      Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Global reduced ideal coefficient `C_{n,K}(a, c; 𝔪) = ∑_{𝔞 · 𝔡 = 𝔪} μ(𝔞) N_{n,K}(a, c; 𝔡)`
obtained by Dedekind-zeta Möbius deconvolution. -/
def globalReducedIdealCoeff (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℤ :=
  ∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = 𝔪},
    UniqueFactorizationMonoid.moebius p.1.1 * (globalIdealCount K n a c p.1.2 : ℤ)

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

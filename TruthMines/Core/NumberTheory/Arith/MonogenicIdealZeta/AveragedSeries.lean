-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalConvergence

/-! # The all-number-field averaged reduced monogenic ideal-zeta formula

The fixed-determinant average is an exact Dedekind Euler product after residue-class averaging.
The finite-index ideal partition is indexed intrinsically by the base Dedekind ring ideals.
These are the results previously verified in HigherRankBeyondEndoscopy, with no new claim.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

/-- All-rank, all-number-field averaged reduced monogenic ideal zeta, including the
existence and uniqueness of the finite-module index ideal. -/
theorem all_rank_global_averaged_monogenic_ideal_zeta_holds :
  ∀ (K : Type) [Field K] [NumberField K] {n : ℕ}, 2 ≤ n →
    (∀ (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K)
      (I : Ideal (MonogenicOrder (𝓞 K) n a c)),
        0 < Nat.card (MonogenicOrder (𝓞 K) n a c ⧸ I) →
        ∃! 𝔪 : Ideal (𝓞 K), HasIndexIdeal I 𝔪 ∧
          Nat.card (MonogenicOrder (𝓞 K) n a c ⧸ I) = 𝔪.absNorm) ∧
    (∀ {c : 𝓞 K}, c ≠ 0 →
      ∀ (rep : ∀ 𝔪 : Ideal (𝓞 K), (𝓞 K ⧸ 𝔪) → 𝓞 K),
        (∀ (𝔪 : Ideal (𝓞 K)) (x : 𝓞 K ⧸ 𝔪), Ideal.Quotient.mk 𝔪 (rep 𝔪 x) = x) →
        ∀ z : ℂ, (1 : ℝ) / 2 < z.re →
          HasSum
            (fun 𝔪 : {𝔪 : Ideal (𝓞 K) // 𝔪 ≠ ⊥} =>
              (((𝔪.1.absNorm : ℂ) ^ (n - 1))⁻¹ *
                ∑' α : Fin (n - 1) → (𝓞 K ⧸ 𝔪.1),
                  (globalReducedIdealCoeff K n (fun i => rep 𝔪.1 (α i)) c 𝔪.1 : ℂ)) *
                (𝔪.1.absNorm : ℂ) ^ (-z))
            ((∏ j ∈ Finset.Icc 2 n,
                NumberField.dedekindZeta K ((j : ℂ) * z) /
                  NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) *
              ∏' v : FinPlace K,
                qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
                  ((v.asIdeal.absNorm : ℂ) ^ (-z)))) := by
  intro K _ _ n hn
  exact ⟨fun a c I hI => global_index_exists_unique I hI,
    fun {c} hc rep hrep z hz => globalSeries_hasSum hn (c := c) hc rep hrep hz⟩

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.Combinatorics.GaussianBinomial
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalIndexDefinitions
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# All-rank averaged reduced monogenic ideal-zeta series

The local theorem computes the residue-class average for every degree at least two
and every DVR with finite residue field. The global theorem computes its number-field
Dirichlet series on the open half-plane of absolute convergence; index-ideal existence
and uniqueness is included as a well-definedness witness, even for singular orders.

The cubic arithmetic specialization recovers Deng--Espinosa, arXiv:2608.22431v1,
Proposition 10.3 and Theorem 1.2. For higher rank, the formal object is the averaged
ideal-zeta series itself. No global orbital-integral or trace formula, equality to
the nonsplit dyadic Hilbert-symbol restricted sums, or global functoriality is claimed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open TruthMines.Core.Combinatorics.GaussianBinomial

open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local

open NumberField Polynomial
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

namespace Claim

/-- **All-rank local averaged reduced monogenic ideal-zeta series**:
Over *every* discrete valuation ring `R` with finite residue field of size `q = residueCard R`
(including arbitrarily ramified dyadic local rings), for *every* rank `n ≥ 2`, *every* nonzero
`c ∈ R` of valuation `e = multiplicity 𝔪_R (c)`, *every* family of mod-`𝔪_R^k` coset sections
`rep`, and *every* `z ∈ ℂ` with `Re(z) > 0`, the averaged reduced monogenic-zeta Dirichlet series
converges to `(∏_{j=2}^n (1 - q^{-((j-1)z+1)}) / (1 - q^{-j z})) · [e + n - 1 choose n - 1]_{q^{-z}}`. -/
def all_rank_local_averaged_monogenic_ideal_zeta : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ}, 2 ≤ n →
    ∀ {c : R}, c ≠ 0 →
      ∀ (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R),
        (∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
          Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) →
        let q := residueCard R
        let e := multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})
        ∀ z : ℂ, 0 < z.re →
          HasSum
            (fun k : ℕ =>
              (((q : ℂ) ^ ((n - 1) * k))⁻¹ *
                ∑' α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
                  (localReducedIdealCoeff R n (fun i => rep k (α i)) c k : ℂ)) *
                (q : ℂ) ^ (-(k : ℂ) * z))
            ((∏ j ∈ Finset.Icc 2 n,
                (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
                  (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
              qBinom e (n - 1) ((q : ℂ) ^ (-z)))

/-- **All-rank global averaged reduced monogenic ideal-zeta series**:
Over *every* number field `K` and *every* rank `n ≥ 2`:
(a) For every `(a, c) ∈ (𝓞 K)^{n-1} × (𝓞 K)`, every finite-index ideal `I` of
`(𝓞 K)[X] ⧸ (P_{a,c}(X))` admits a unique index ideal `𝔪 ◁ 𝓞 K` with
`Nat.card (R_{a,c} ⧸ I) = 𝔪.absNorm`. This is a well-definedness witness for index-ideal counting.
(b) For every nonzero `c ∈ 𝓞 K`, every family of mod-`𝔪` coset sections `rep`, and every `z ∈ ℂ`
with `Re(z) > 1 / 2`, the global averaged reduced ideal-zeta Dirichlet series converges unconditionally to
`(∏_{j=2}^n ζ_K(j z) / ζ_K((j - 1) z + 1)) · ∏_v [v(c) + n - 1 choose n - 1]_{(Nm 𝔭_v)^{-z}}`. -/
def all_rank_global_averaged_monogenic_ideal_zeta : Prop :=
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
                  ((v.asIdeal.absNorm : ℂ) ^ (-z))))

end Claim

end TruthMines.Results.HigherRankBeyondEndoscopy

-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement.OrbitalZeta

/-!
# All-Rank Monogenic Ideal-Zeta Averages and Beyond Endoscopy Zero-Frequency Orbital–Kloosterman Dirichlet Series over Number Fields

Formal statements for the all-rank (`n ≥ 2`) local and global
averaged reduced monogenic ideal-zeta Dirichlet series over arbitrary
discrete valuation rings and arbitrary number fields `K` (including all inert and wildly ramified
dyadic places `𝔮 ∣ 2`), together with arithmetic comparisons to the global ideal-counting zeta
series `Z_{R_{a,c}}(s) / ζ_K(s)`, Emory–Espinosa–Kundu–Wong (`arXiv:2404.10139v2`, Definitions 8.12
& 9.2 and Theorem 9.3) in rank `n = 2`, and Deng–Espinosa (`arXiv:2608.22431v1`, Theorem 1.2 &
§1.5; `arXiv:2603.21506v2`, Theorem 5) in rank `n = 3`:

1. `Claim.all_rank_local_orbital_kloosterman_series`: Exact closed-form rational evaluation of the
   local zero-frequency averaged reduced monogenic-zeta Dirichlet series over *every* discrete
   valuation ring `R` with finite residue field of size `q` across *all* ranks `n ≥ 2`, *all*
   nonzero `c ∈ R`, and *every* choice of mod-`𝔪_R^k` coset representatives.
2. `Claim.all_rank_global_orbital_dedekind_zeta_series`: Exact Dirichlet deconvolution relation
   `N_{n,K}(a, c; 𝔪) = ∑_{𝔞 · 𝔡 = 𝔪} C_{n,K}(a, c; 𝔡)` partitioning all finite-index ideals of
   `(𝓞 K)[X] ⧸ (P_{a,c}(X))`, and closed-form Dedekind-zeta evaluation
   `(∏_{j=2}^n ζ_K(j z) / ζ_K((j - 1) z + 1)) · ∏_v [v(c) + n - 1 choose n - 1]_{(Nm 𝔭_v)^{-z}}`
   over *every* number field `K` and *every* rank `n ≥ 2` on `Re(z) > 1 / 2` (without assuming
   `2` splits in `K`).
3. `Claim.low_rank_beyond_endoscopy_bridges`: Explicit formal bridges in ranks `n = 2` and `n = 3`
   proving: (a) the exact `𝔪 = 𝔞 𝔡²` quadratic congruence-root regrouping of `globalIdealCount`
   over *every* number field `K` (including ramified/inert dyadic places) together with odd-modulus
   square completion and the `4^{[K : ℚ]}` modulus-inflation factor in this arithmetic series, corresponding to `arXiv:2404.10139v2`,
   Theorem 9.3 of the cited work; and (b) exact specialization at `n = 3` to Deng–Espinosa's rational formula
   `arXiv:2608.22431v1`, Theorem 1.2, Eq. (1.2).

The arithmetic statements below do not assert that the original nonsplit dyadic Hilbert-symbol
restricted orbital sums coincide with this ideal-counting average, or that a global trace formula
or functoriality follows.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open NumberField Polynomial
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

namespace Claim

/-- **1. All-Rank Characteristic-Free Local Orbital–Kloosterman Series
(`arXiv:2608.22431v1`, §1.5; `arXiv:2404.10139v2`, §§2.4 & 2.6.4)**:
Over *every* discrete valuation ring `R` with finite residue field of size `q = residueCard R`
(including arbitrarily ramified dyadic local rings), for *every* rank `n ≥ 2`, *every* nonzero
`c ∈ R` of valuation `e = multiplicity 𝔪_R (c)`, *every* family of mod-`𝔪_R^k` coset sections
`rep`, and *every* `z ∈ ℂ` with `Re(z) > 0`, the averaged reduced monogenic-zeta Dirichlet series
converges to `(∏_{j=2}^n (1 - q^{-((j-1)z+1)}) / (1 - q^{-j z})) · [e + n - 1 choose n - 1]_{q^{-z}}`. -/
def all_rank_local_orbital_kloosterman_series : Prop :=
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
                  (localOrbitalCoeff R n (fun i => rep k (α i)) c k : ℂ)) *
                (q : ℂ) ^ (-(k : ℂ) * z))
            ((∏ j ∈ Finset.Icc 2 n,
                (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
                  (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
              qBinom e (n - 1) ((q : ℂ) ^ (-z)))

/-- **2. All-Rank Global Number-Field Dedekind-Zeta Evaluation & Ideal-Zeta Deconvolution
(`[Art18, §3]`, `[DE26b, §1.5]`, `arXiv:2404.10139v2`, Theorem 9.3, intrinsic ideal-zeta arithmetic model)**:
Over *every* number field `K` and *every* rank `n ≥ 2`:
(a) For every `(a, c) ∈ (𝓞 K)^{n-1} × (𝓞 K)`, every finite-index ideal `I` of
`(𝓞 K)[X] ⧸ (P_{a,c}(X))` admits a unique index ideal `𝔪 ◁ 𝓞 K` with
`Nat.card (R_{a,c} ⧸ I) = 𝔪.absNorm`, and `globalIdealCount` equals the Dirichlet convolution
`∑_{𝔞 · 𝔡 = 𝔪} globalOrbitalCoeff(𝔡)` against `1` (matching `Z_{R_{a,c}}(s) / ζ_K(s)`).
(b) For every nonzero `c ∈ 𝓞 K`, every family of mod-`𝔪` coset sections `rep`, and every `z ∈ ℂ`
with `Re(z) > 1 / 2`, the global zero-frequency Dirichlet series converges unconditionally to
`(∏_{j=2}^n ζ_K(j z) / ζ_K((j - 1) z + 1)) · ∏_v [v(c) + n - 1 choose n - 1]_{(Nm 𝔭_v)^{-z}}`. -/
def all_rank_global_orbital_dedekind_zeta_series : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {n : ℕ}, 2 ≤ n →
    (∀ (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K),
      (∀ I : Ideal (MonogenicOrder (𝓞 K) n a c),
        0 < Nat.card (MonogenicOrder (𝓞 K) n a c ⧸ I) →
        ∃! 𝔪 : Ideal (𝓞 K), HasIndexIdeal I 𝔪 ∧
          Nat.card (MonogenicOrder (𝓞 K) n a c ⧸ I) = 𝔪.absNorm) ∧
      (∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ →
        (globalIdealCount K n a c 𝔪 : ℤ) =
          ∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = 𝔪},
            globalOrbitalCoeff K n a c p.1.2)) ∧
    (∀ {c : 𝓞 K}, c ≠ 0 →
      ∀ (rep : ∀ 𝔪 : Ideal (𝓞 K), (𝓞 K ⧸ 𝔪) → 𝓞 K),
        (∀ (𝔪 : Ideal (𝓞 K)) (x : 𝓞 K ⧸ 𝔪), Ideal.Quotient.mk 𝔪 (rep 𝔪 x) = x) →
        ∀ z : ℂ, (1 : ℝ) / 2 < z.re →
          HasSum
            (fun 𝔪 : {𝔪 : Ideal (𝓞 K) // 𝔪 ≠ ⊥} =>
              (((𝔪.1.absNorm : ℂ) ^ (n - 1))⁻¹ *
                ∑' α : Fin (n - 1) → (𝓞 K ⧸ 𝔪.1),
                  (globalOrbitalCoeff K n (fun i => rep 𝔪.1 (α i)) c 𝔪.1 : ℂ)) *
                (𝔪.1.absNorm : ℂ) ^ (-z))
            ((∏ j ∈ Finset.Icc 2 n,
                NumberField.dedekindZeta K ((j : ℂ) * z) /
                  NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) *
              ∏' v : FinPlace K,
                qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
                  ((v.asIdeal.absNorm : ℂ) ^ (-z))))

/-- **3. Explicit Low-Rank Beyond Endoscopy Bridges (`n = 2` EEKW & `n = 3` Deng–Espinosa)**:
(a) In rank `n = 2`, over *every* number field `K` (including inert and wildly ramified dyadic
places `𝔮 ∣ 2`), `globalIdealCount K 2 (fun _ => t) c 𝔪` regroups identically as the
`𝔪 = 𝔞 𝔡²` quadratic congruence-root sum `∑_{𝔞 𝔡² = 𝔪} #{u ∈ 𝓞 K ⧸ 𝔞 : u² - t u + c = 0}`;
at every odd modulus `IsCoprime (2) 𝔪`, completing the square identifies each root count with the
discriminant square-root count `#{y ∈ 𝓞 K ⧸ 𝔞 : y² = t² - 4 c}`, and summing over the `4 𝔪`-inflated
modulus of `arXiv:2404.10139v2`, Theorem 9.3 multiplies the mod-`𝔪` sum by `4^{[K : ℚ]}`.
(b) In rank `n = 3`, over every DVR `R` with finite residue field of size `q`, the closed-form local
factor equals Deng–Espinosa's rational formula `arXiv:2608.22431v1`, Theorem 1.2, Eq. (1.2). -/
def low_rank_beyond_endoscopy_bridges : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (t c : 𝓞 K) (𝔪 : Ideal (𝓞 K)), 𝔪 ≠ ⊥ →
    globalIdealCount K 2 (fun _ => t) c 𝔪 =
      (∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 ^ 2 = 𝔪},
        Nat.card {u : 𝓞 K ⧸ p.1.1 //
          u ^ 2 - Ideal.Quotient.mk p.1.1 t * u + Ideal.Quotient.mk p.1.1 c = 0}) ∧
    (Ideal.span {(2 : 𝓞 K)} ⊔ 𝔪 = ⊤ →
      (∀ 𝔞 : Ideal (𝓞 K), 𝔪 ≤ 𝔞 →
        Nat.card {u : 𝓞 K ⧸ 𝔞 //
            u ^ 2 - Ideal.Quotient.mk 𝔞 t * u + Ideal.Quotient.mk 𝔞 c = 0} =
          Nat.card {y : 𝓞 K ⧸ 𝔞 //
            y ^ 2 = Ideal.Quotient.mk 𝔞 (t ^ 2 - 4 * c)}) ∧
      ∀ (rep : ∀ 𝔫 : Ideal (𝓞 K), (𝓞 K ⧸ 𝔫) → 𝓞 K),
        (∀ (𝔫 : Ideal (𝓞 K)) (x : 𝓞 K ⧸ 𝔫), Ideal.Quotient.mk 𝔫 (rep 𝔫 x) = x) →
        (∑' τ : 𝓞 K ⧸ (Ideal.span {(4 : 𝓞 K)} * 𝔪),
          globalOrbitalCoeff K 2 (fun _ => rep (Ideal.span {(4 : 𝓞 K)} * 𝔪) τ) c 𝔪) =
        ((4 : ℤ) ^ (Module.finrank ℚ K)) *
          (∑' τ : 𝓞 K ⧸ 𝔪,
            globalOrbitalCoeff K 2 (fun _ => rep 𝔪 τ) c 𝔪))) ∧
  (∀ (q e : ℕ), 1 < q → ∀ z : ℂ, 0 < z.re →
    let x : ℂ := (q : ℂ) ^ (-z)
    ((∏ j ∈ Finset.Icc 2 3,
        (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
          (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
      qBinom e 2 x) =
    ((1 - x ^ (e + 1)) * (1 - x ^ (e + 2)) *
      (1 - (q : ℂ) ^ (-(1 : ℤ)) * x) * (1 - (q : ℂ) ^ (-(1 : ℤ)) * x ^ 2)) /
      ((1 - x) * (1 - x ^ 2) ^ 2 * (1 - x ^ 3)))

end Claim

end TruthMines.Results.HigherRankBeyondEndoscopy

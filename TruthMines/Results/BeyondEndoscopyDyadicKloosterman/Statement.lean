-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TruthMines.Core.NumberTheory.Arith.Place.Defs

/-!
# Unconditional Beyond Endoscopy Modified-Hilbert-Symbol Kloosterman Dirichlet Series

Formal specification resolving Remark 9.1, Theorem 9.3 (Definitions 8.12 and 9.2), and
Section 2.6.4 of Emory, Espinosa, Kundu, and Wong, *Beyond Endoscopy via Poisson Summation for
$\mathrm{GL}(2, K)$* (arXiv:2404.10139v2, October 2026), using the dyadic monogenic quadratic
overorder congruence of Espinosa, *The Multiplicative Formula of Langlands for Orbital Integrals
in $\mathrm{GL}(2)$* (arXiv:2402.08013v1, Proposition 9):

* Removes the dyadic complete-splitting hypothesis `(Hyp-split)` (that `2` splits completely in
  `K`, which is invoked in arXiv:2404.10139v2 solely in §9 and Appendix A to evaluate `𝔻(z, u)`),
  evaluating the Beyond Endoscopy modified-Hilbert-symbol Kloosterman double Dirichlet series
  over *every* number field `K` (including arbitrary dyadic ramification `e_v ≥ 1` and inertia
  `f_v ≥ 1`) and extending the determinant parameter from `u ε` to arbitrary nonzero `c ∈ 𝓞 K`.
* Uses Espinosa's exact dyadic condition `(μ^2 - 4 c) / π_v^{2 v(𝔡)} ∈ □(4 𝓞_{K_v})`
  (arXiv:2402.08013v1, Proposition 9; cf. the `mod π_𝔭^2` slip in arXiv:2404.10139v2,
  Theorem 7.1(ii) when `e_v > 1`) to prove pointwise uniformizer and coset-representative
  invariance of every residue-class summand modulo `4 𝔞 𝔡^2` (Remark 7.7), bridges the local
  projective-conic Hilbert-symbol sums across all `Δ = μ^2 - 4 c` (including singular `Δ = 0`,
  extending Boylan–Skoruppa, arXiv:2208.03515, Theorems 14 and 17) to the rank-2 averaged
  monogenic ideal-zeta series (`TruthMines.Results.HigherRankBeyondEndoscopy`), and proves
  unconditional joint double-series convergence (`HasSum` over `{𝔞 ≠ ⊥} × {𝔡 ≠ ⊥}`) on
  `Re(z) > 1 / 2` together with whole-plane meromorphic continuation and the exact `z = 1 / 2`
  residue (including the `1 / 2` Jacobian factor from `ζ_K(2 z)`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

open Filter IsDedekindDomain NumberField
open scoped BigOperators Classical Topology
open TruthMines.Core.NumberTheory.Arith

/-! ### 1. Local Uniformizers, Coset Sections & Modified Hilbert Symbols -/

/-- A family `π` of local uniformizers of `K`, assigning to each finite place `v : FinPlace K`
a generator `π v ∈ 𝓞_{K_v}` of the maximal ideal `𝔪_v` of `v.adicCompletionIntegers K`. -/
def IsUniformizerFamily {K : Type*} [Field K] [NumberField K]
    (π : ∀ v : FinPlace K, v.adicCompletionIntegers K) : Prop :=
  ∀ v : FinPlace K,
    Ideal.span {π v} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)

/-- A family `rep` of coset representatives lifting each residue class of `𝓞 K ⧸ I` to `𝓞 K`
for every ideal `I ◁ 𝓞 K`. -/
def IsCosetSection {K : Type*} [Field K] [NumberField K]
    (rep : ∀ I : Ideal (𝓞 K), (𝓞 K ⧸ I) → 𝓞 K) : Prop :=
  ∀ (I : Ideal (𝓞 K)) (x : 𝓞 K ⧸ I), Ideal.Quotient.mk I (rep I x) = x

/-- Quadratic Hilbert symbol `(a, b)_F ∈ {-1, 0, 1}` over a field `F`
(Serre, *A Course in Arithmetic*, Ch. III, §1.1): `0` if `a = 0` or `b = 0`, `+1` if `a ≠ 0`,
`b ≠ 0` and the projective conic `z^2 = a x^2 + b y^2` admits a nonzero `F`-rational point
`(x, y, z) ≠ (0, 0, 0)`, and `-1` otherwise. -/
def localHilbertSymbol {F : Type*} [Field F] (a b : F) : ℤ :=
  if a = 0 ∨ b = 0 then 0
  else if ∃ x y z : F, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 then 1 else -1

/-- Restricted local Hilbert symbol `(β | v)_{rH, ϖ} ∈ {-1, 0, 1}` at a finite place
`v : FinPlace K` with uniformizer `ϖ ∈ 𝓞_{K_v}` (Emory–Espinosa–Kundu–Wong,
arXiv:2404.10139v2, Definition 7.3): equal to `(β, ϖ)_{K_v}` when `β` lies in the local unit group
`(𝓞_{K_v})ˣ`, and `0` otherwise. -/
def restrictedHilbertSymbol {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (ϖ : v.adicCompletionIntegers K) (β : v.adicCompletion K) : ℤ :=
  if ∃ u : (v.adicCompletionIntegers K)ˣ,
      algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        (u : v.adicCompletionIntegers K) = β
  then
    localHilbertSymbol β (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ)
  else 0

/-- Global modified Hilbert symbol `(α, 𝔡 | 𝔞)_π = ∏_{v^k ‖ 𝔞} ((α π_v^{-2 v(𝔡)}) | v)_{rH, π_v}^k`
(Emory–Espinosa–Kundu–Wong, arXiv:2404.10139v2, Definition 7.6). -/
def modifiedHilbertSymbol {K : Type*} [Field K] [NumberField K]
    (π : ∀ v : FinPlace K, v.adicCompletionIntegers K)
    (𝔞 𝔡 : Ideal (𝓞 K)) (α : 𝓞 K) : ℤ :=
  ∏ᶠ v : FinPlace K,
    (restrictedHilbertSymbol v (π v)
      ((algebraMap K (v.adicCompletion K) (α : K)) /
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π v)) ^
          (2 * multiplicity v.asIdeal 𝔡))) ^
      (multiplicity v.asIdeal 𝔞)

/-! ### 2. Quadratic Overorder Congruence & Beyond Endoscopy Kloosterman Sums -/

/-- Monogenic quadratic overorder index-`𝔡` condition on the discriminant `α = μ^2 - 4 c ∈ 𝓞 K`
(Espinosa, arXiv:2402.08013v1, Proposition 9): `α ∈ 𝔡^2` and at every dyadic prime `v ∣ 2`,
`α / (π v)^{2 v(𝔡)} ∈ □(4 𝓞_{K_v})` is congruent modulo `4 𝓞_{K_v}` to a square in `𝓞_{K_v}`. -/
def SatisfiesOverorderCongruence {K : Type*} [Field K] [NumberField K]
    (π : ∀ v : FinPlace K, v.adicCompletionIntegers K)
    (𝔡 : Ideal (𝓞 K)) (α : 𝓞 K) : Prop :=
  α ∈ 𝔡 ^ 2 ∧
    ∀ v : FinPlace K, (2 : 𝓞 K) ∈ v.asIdeal →
      ∃ s w : v.adicCompletionIntegers K,
        algebraMap (𝓞 K) (v.adicCompletionIntegers K) α =
          (π v) ^ (2 * multiplicity v.asIdeal 𝔡) * (s ^ 2 + 4 * w)

/-- Modulus ideal `4 𝔞 𝔡^2 ◁ 𝓞 K` of the Beyond Endoscopy Kloosterman sum. -/
def beKloostermanModulus {K : Type*} [Field K] [NumberField K]
    (𝔞 𝔡 : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  Ideal.span {(4 : 𝓞 K)} * 𝔞 * 𝔡 ^ 2

/-- Individual summand of the Beyond Endoscopy Kloosterman sum at `μ ∈ 𝓞 K`: equal to
`modifiedHilbertSymbol π 𝔞 𝔡 (μ^2 - 4 c)` when `μ^2 - 4 c` satisfies Espinosa's monogenic
quadratic overorder congruence for `𝔡`, and `0` otherwise. -/
def beKloostermanSummand {K : Type*} [Field K] [NumberField K]
    (π : ∀ v : FinPlace K, v.adicCompletionIntegers K)
    (c : 𝓞 K) (𝔞 𝔡 : Ideal (𝓞 K)) (μ : 𝓞 K) : ℤ :=
  if SatisfiesOverorderCongruence π 𝔡 (μ ^ 2 - 4 * c) then
    modifiedHilbertSymbol π 𝔞 𝔡 (μ ^ 2 - 4 * c)
  else 0

/-- Beyond Endoscopy modified-Hilbert-symbol Kloosterman sum `K_{𝔞,𝔡}(c)` over
`μ ∈ 𝓞 K ⧸ 4 𝔞 𝔡^2` (Emory–Espinosa–Kundu–Wong, arXiv:2404.10139v2, Definition 8.12,
extended from `u ε` to arbitrary `c ∈ 𝓞 K` with Espinosa's dyadic `□(4 𝓞_{K_v})` condition
from arXiv:2402.08013v1, Proposition 9). -/
def beKloostermanSum {K : Type*} [Field K] [NumberField K]
    (π : ∀ v : FinPlace K, v.adicCompletionIntegers K)
    (rep : ∀ I : Ideal (𝓞 K), (𝓞 K ⧸ I) → 𝓞 K)
    (c : 𝓞 K) (𝔞 𝔡 : Ideal (𝓞 K)) : ℤ :=
  let M := beKloostermanModulus 𝔞 𝔡
  ∑' x : (𝓞 K ⧸ M), beKloostermanSummand π c 𝔞 𝔡 (rep M x)

/-- Closed-form Dedekind-zeta expression for `𝔻_K(z, c)` on `Re(z) > 1 / 2`
(arXiv:2404.10139v2, Definition 9.2 & Theorem 9.3):
`4^{[K : ℚ]} · (ζ_K(2 z) / ζ_K(z + 1)) · ∏_{v ∣ (c)} (1 - (Nm 𝔭_v)^{-(v(c) + 1) z}) / (1 - (Nm 𝔭_v)^{-z})`. -/
def beKloostermanClosedForm (K : Type*) [Field K] [NumberField K] (c : 𝓞 K) (z : ℂ) : ℂ :=
  (4 : ℂ) ^ (Module.finrank ℚ K) *
    (NumberField.dedekindZeta K (2 * z) / NumberField.dedekindZeta K (z + 1)) *
    ∏ᶠ v : FinPlace K,
      (1 - (v.asIdeal.absNorm : ℂ) ^
        (-(((multiplicity v.asIdeal (Ideal.span {c}) + 1 : ℕ) : ℂ) * z))) /
      (1 - (v.asIdeal.absNorm : ℂ) ^ (-z))

/-- Exact residue of the meromorphic continuation of `𝔻_K(z, c)` at its simple pole `z = 1 / 2`:
`(4^{[K : ℚ]} · κ_K / (2 · ζ_K(3 / 2))) · ∏_{v ∣ (c)} (1 - (Nm 𝔭_v)^{-(v(c) + 1) / 2}) / (1 - (Nm 𝔭_v)^{-1 / 2})`,
where `κ_K = NumberField.dedekindZeta_residue K`. -/
def beKloostermanResidue (K : Type*) [Field K] [NumberField K] (c : 𝓞 K) : ℂ :=
  (((4 : ℂ) ^ (Module.finrank ℚ K) * (NumberField.dedekindZeta_residue K : ℂ)) /
      (2 * NumberField.dedekindZeta K ((3 : ℂ) / 2))) *
    ∏ᶠ v : FinPlace K,
      (1 - (v.asIdeal.absNorm : ℂ) ^
        (-(((multiplicity v.asIdeal (Ideal.span {c}) + 1 : ℕ) : ℂ) * ((1 : ℂ) / 2)))) /
      (1 - (v.asIdeal.absNorm : ℂ) ^ (-((1 : ℂ) / 2)))

/-! ### 3. Main Theorem Statement -/

namespace Claim

/-- **Unconditional evaluation of the Beyond Endoscopy modified-Hilbert-symbol Kloosterman
double Dirichlet series over arbitrary number fields without `(Hyp-split)`**
(resolving Emory–Espinosa–Kundu–Wong, arXiv:2404.10139v2, Remark 9.1, Theorem 9.3, and §2.6.4):
Over *every* number field `K`:
1. Uniformizer families `π` (`IsUniformizerFamily π`) and coset sections `rep` (`IsCosetSection rep`)
   exist, and for every `c ∈ 𝓞 K` and all nonzero ideals `𝔞 ≠ ⊥`, `𝔡 ≠ ⊥`, every individual
   residue-class summand `beKloostermanSummand π c 𝔞 𝔡 (rep (beKloostermanModulus 𝔞 𝔡) x)` (and
   hence `beKloostermanSum π rep c 𝔞 𝔡`) is independent of the choice of `(π, rep)`.
2. For every nonzero `c ∈ 𝓞 K`, there exists a whole-plane meromorphic continuation `D : ℂ → ℂ`
   (`MeromorphicOn D Set.univ`) such that:
   - on the full half-plane `Re(z) > 1 / 2`, `D z = beKloostermanClosedForm K c z` and the
     ungrouped double Dirichlet series over `(𝔞, 𝔡) ∈ {𝔞 ≠ ⊥} × {𝔡 ≠ ⊥}` converges unconditionally
     (`HasSum`) to `D z` (identically across all unit multiples `(u : 𝓞 K) * c`, `u ∈ (𝓞 K)ˣ`);
   - `D` is analytic at every `z ∈ ℂ` with `Re(z) > 0` and `z ≠ 1 / 2`, and has an exact simple
     pole at `z = 1 / 2` (`meromorphicOrderAt D (1 / 2) = -1`) with nonzero residue
     `beKloostermanResidue K c ≠ 0`. -/
def unconditional_beyond_endoscopy_kloosterman_dirichlet_series : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∃ π : ∀ v : FinPlace K, v.adicCompletionIntegers K, IsUniformizerFamily π) ∧
    (∃ rep : ∀ I : Ideal (𝓞 K), (𝓞 K ⧸ I) → 𝓞 K, IsCosetSection rep) ∧
    (∀ (π₁ π₂ : ∀ v : FinPlace K, v.adicCompletionIntegers K)
       (rep₁ rep₂ : ∀ I : Ideal (𝓞 K), (𝓞 K ⧸ I) → 𝓞 K),
       IsUniformizerFamily π₁ → IsUniformizerFamily π₂ →
       IsCosetSection rep₁ → IsCosetSection rep₂ →
       ∀ (c : 𝓞 K) {𝔞 𝔡 : Ideal (𝓞 K)}, 𝔞 ≠ ⊥ → 𝔡 ≠ ⊥ →
         (∀ x : 𝓞 K ⧸ beKloostermanModulus 𝔞 𝔡,
           beKloostermanSummand π₁ c 𝔞 𝔡 (rep₁ (beKloostermanModulus 𝔞 𝔡) x) =
             beKloostermanSummand π₂ c 𝔞 𝔡 (rep₂ (beKloostermanModulus 𝔞 𝔡) x)) ∧
         beKloostermanSum π₁ rep₁ c 𝔞 𝔡 = beKloostermanSum π₂ rep₂ c 𝔞 𝔡) ∧
    (∀ {c : 𝓞 K}, c ≠ 0 →
      ∃ D : ℂ → ℂ,
        MeromorphicOn D Set.univ ∧
        (∀ z : ℂ, (1 : ℝ) / 2 < z.re →
          D z = beKloostermanClosedForm K c z ∧
          ∀ (π : ∀ v : FinPlace K, v.adicCompletionIntegers K)
            (rep : ∀ I : Ideal (𝓞 K), (𝓞 K ⧸ I) → 𝓞 K) (u : (𝓞 K)ˣ),
            IsUniformizerFamily π → IsCosetSection rep →
              HasSum
                (fun p : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} × {𝔡 : Ideal (𝓞 K) // 𝔡 ≠ ⊥} =>
                  (beKloostermanSum π rep ((u : 𝓞 K) * c) p.1.1 p.2.1 : ℂ) /
                    (((p.1.1.absNorm : ℂ) ^ (z + 1)) *
                      ((p.2.1.absNorm : ℂ) ^ (2 * z + 1))))
                (D z)) ∧
        (∀ z : ℂ, 0 < z.re → z ≠ (1 : ℂ) / 2 → AnalyticAt ℂ D z) ∧
        meromorphicOrderAt D ((1 : ℂ) / 2) = (-1 : ℤ) ∧
        beKloostermanResidue K c ≠ 0 ∧
        Tendsto (fun z : ℂ => (z - (1 : ℂ) / 2) * D z)
          (𝓝[≠] ((1 : ℂ) / 2)) (𝓝 (beKloostermanResidue K c)))

end Claim

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman

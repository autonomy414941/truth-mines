-- SPDX-License-Identifier: Apache-2.0
module

public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement.OrbitalZeta

/-!
# Higher-Rank `GL_n(K)` Beyond Endoscopy: Quartic Overorder Obstruction, All-Rank Orbital–Kloosterman Dedekind Zeta Identity, and Residual-Spectrum Isolation

Formal, proxy-free statements resolving the higher-rank arithmetic and spectral isolation problems
for Beyond Endoscopy on `GL_n(K)` over arbitrary number fields `K` and arbitrary discrete valuation
rings (including all ramified dyadic places `𝔮 ∣ 2`) posed by Arthur (`Adv. Math.` **327** (2018),
425–469, §3), Deng–Espinosa (`arXiv:2603.21506v2`, Remark 19; `arXiv:2608.22431v1`, §1.5), and
Emory–Espinosa–Kundu–Wong (`arXiv:2404.10139v2`, §§2.4, 2.6.1, 2.6.3, 2.6.4, & Theorem 9.3):

1. `Claim.quartic_overorder_mod_two_invariance_no_go`: Refutation of mod-`ϖ` isomorphism-invariant
   overorder zeta weights in rank `n = 4` (`ℤ_2[2^{1/4}]`), proving unconditionally why the
   Deng–Espinosa cubic Gorenstein overorder formula (`arXiv:2608.22431v1`, Theorem 1.1 & §1.5)
   cannot extend via mod-`ϖ` residue-algebra weights to `GL_4`.
2. `Claim.all_rank_gorenstein_duality_and_nakayama_periodicity`: Regular-locus coincidence of Yun's
   trace-dual orbital-integral zeta function with the monogenic ideal-counting series via Euler
   trace duality `R_{a,c}^∨ = P'_{a,c}(X̄)⁻¹ R_{a,c}`, canonical singular-locus completion across
   `disc(P_{a,c}) = 0`, unique `(𝓞 K)`-ideal Jordan–Hölder factorization, and exact modulus-`𝔪`
   periodicity across all ranks `n ≥ 2` and all ramified dyadic places (resolving
   `arXiv:2404.10139v2`, §§2.6.1 & 2.6.3).
3. `Claim.all_rank_local_orbital_kloosterman_formula`: Closed-form evaluation and unit-part
   independence of the local Beyond Endoscopy zero-frequency Kloosterman–orbital generating series
   over *every* discrete valuation ring with finite residue field across *all* ranks `n ≥ 2`
   (resolving `arXiv:2608.22431v1`, §1.5 locally and removing `(Hyp-split)` at `𝔮 ∣ 2` in
   `arXiv:2404.10139v2`, §§2.4 & 2.6.4).
4. `Claim.all_rank_global_orbital_dedekind_zeta_identity`: Exact global Dedekind-zeta product
   evaluation of the `GL_n(K)` Beyond Endoscopy zero-frequency Kloosterman–orbital Dirichlet series
   over *every* number field `K` and *every* rank `n ≥ 2` on `Re(z) > 1 / 2`.
5. `Claim.all_rank_residual_spectrum_isolation_and_pole_hierarchy`: Exact `z = 1` telescoping
   isolation of the trivial-representation spherical Hecke trace on `FinitePlaceGL n v`, global
   meromorphic continuation to `ℂ`, unconditional telescoping residue evaluation at every
   `z = 1 / m` (`2 ≤ m ≤ n`) with nonvanishing leading pole at `z = 1 / 2`, and local Satake-trace
   identification with the unramified minimal-Borel principal series at `(1 / m) ρ_{GL_n}`
   (answering `arXiv:2603.21506v2`, Remark 19 across all ranks `n ≥ 2`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open Filter NumberField Polynomial
open scoped BigOperators Classical Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

namespace Claim

/-- **1. Quartic Overorder Mod-`2` Invariance No-Go (`arXiv:2608.22431v1`, §1.5)**:
In the maximal order `𝓞_E = ℤ_2[X] ⧸ (X^4 - 2)` of `ℚ_2(2^{1/4})`, there exists no assignment of
formal power series `w : Subalgebra ℤ_[2] QuarticMaximalOrderZ2 → PowerSeries ℂ` invariant under
ring isomorphism of the mod-`2` Artinian reduction `T ⧸ (2 · T)` that satisfies the Deng–Espinosa
overorder zeta identity across all regular semisimple monogenic quartic `ℤ_2`-suborders `A ⊆ 𝓞_E`. -/
def quartic_overorder_mod_two_invariance_no_go : Prop :=
  ¬ ∃ w : Subalgebra ℤ_[2] QuarticMaximalOrderZ2 → PowerSeries ℂ,
      (∀ T₁ T₂ : Subalgebra ℤ_[2] QuarticMaximalOrderZ2,
        Nonempty ((T₁ ⧸ Ideal.span {(2 : T₁)}) ≃+* (T₂ ⧸ Ideal.span {(2 : T₂)})) →
        w T₁ = w T₂) ∧
      (∀ A : Subalgebra ℤ_[2] QuarticMaximalOrderZ2,
        IsRegularMonogenicQuarticOrderZ2 A →
        ∀ k : ℕ,
          PowerSeries.coeff k ((1 - PowerSeries.X) * subalgebraIdealZetaSeries A) =
            ∑' T : {T : Subalgebra ℤ_[2] QuarticMaximalOrderZ2 // A ≤ T},
              let idx := Nat.card (T.1.toSubmodule ⧸ A.toSubmodule.comap T.1.toSubmodule.subtype)
              let d := Nat.log 2 idx
              if 2 * d ≤ k then (idx : ℂ) * PowerSeries.coeff (k - 2 * d) (w T.1) else 0)

/-- **2. All-Rank Regular Gorenstein Trace Duality, Singular-Locus Completion & Mod-`𝔪`
Nakayama Periodicity (`[Yun13]`, `[DE26b]`, `arXiv:2404.10139v2`, §§2.6.1 & 2.6.3)**:
(a) Over every DVR `R` with fraction field `F` and finite residue field, on the regular semisimple
locus `Separable (P_{a,c}.map (algebraMap R F))`, `monogenicTraceDual R F n a c` is a free rank-`1`
`MonogenicOrder R n a c`-module inverted by `P'_{a,c}(X̄)` and Yun's trace-dual submodule count
coincides identically with `localIdealCount R n a c k`; across all `(a, c)` (including singular
`disc = 0`), `localIdealCount` and `localOrbitalCoeff` at level `k` are periodic modulo `𝔪_R^k`.
(b) Globally over every number field `K` and every rank `n ≥ 2`, every finite-index ideal of
`(𝓞 K)[X] ⧸ (P_{a,c}(X))` admits a unique nonzero index ideal `𝔪 ◁ 𝓞 K` with quotient cardinality
`𝔪.absNorm`, and `globalIdealCount` and `globalOrbitalCoeff` are strictly periodic modulo `𝔪` and
multiplicative across coprime nonzero ideals without dyadic splitting hypotheses. -/
def all_rank_gorenstein_duality_and_nakayama_periodicity : Prop :=
  (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Finite (IsLocalRing.ResidueField R)]
      (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
      {n : ℕ}, 2 ≤ n →
      (∀ (a : Fin (n - 1) → R) (c : R),
        ((steinbergCharPoly n a c).map (algebraMap R F)).Separable →
        (∃ δ_inv : monogenicTraceDual R F n a c,
          monogenicToEtale R F n a c
              (AdjoinRoot.mk (steinbergCharPoly n a c) (Polynomial.derivative (steinbergCharPoly n a c))) *
            δ_inv.1 = 1 ∧
          Submodule.span (MonogenicOrder R n a c) ({δ_inv} : Set (monogenicTraceDual R F n a c)) = ⊤) ∧
        (∀ k : ℕ, yunTraceDualCount R F n a c k = localIdealCount R n a c k)) ∧
      (∀ (a₁ a₂ : Fin (n - 1) → R) (c₁ c₂ : R) (k : ℕ),
        (∀ i : Fin (n - 1), a₁ i - a₂ i ∈ (IsLocalRing.maximalIdeal R) ^ k) →
        c₁ - c₂ ∈ (IsLocalRing.maximalIdeal R) ^ k →
        localIdealCount R n a₁ c₁ k = localIdealCount R n a₂ c₂ k ∧
        localOrbitalCoeff R n a₁ c₁ k = localOrbitalCoeff R n a₂ c₂ k)) ∧
  (∀ (K : Type) [Field K] [NumberField K] {n : ℕ}, 2 ≤ n →
      (∀ (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (I : Ideal (MonogenicOrder (𝓞 K) n a c)),
        0 < Nat.card (MonogenicOrder (𝓞 K) n a c ⧸ I) →
        ∃! 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ ∧ HasIndexIdeal I 𝔪 ∧
          Nat.card (MonogenicOrder (𝓞 K) n a c ⧸ I) = 𝔪.absNorm) ∧
      (∀ (a₁ a₂ : Fin (n - 1) → 𝓞 K) (c₁ c₂ : 𝓞 K) (𝔪 : Ideal (𝓞 K)),
        𝔪 ≠ ⊥ →
        (∀ i : Fin (n - 1), a₁ i - a₂ i ∈ 𝔪) →
        c₁ - c₂ ∈ 𝔪 →
        globalIdealCount K n a₁ c₁ 𝔪 = globalIdealCount K n a₂ c₂ 𝔪 ∧
        globalOrbitalCoeff K n a₁ c₁ 𝔪 = globalOrbitalCoeff K n a₂ c₂ 𝔪) ∧
      (∀ (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪₁ 𝔪₂ : Ideal (𝓞 K)),
        𝔪₁ ≠ ⊥ → 𝔪₂ ≠ ⊥ → 𝔪₁ ⊔ 𝔪₂ = ⊤ →
        globalIdealCount K n a c (𝔪₁ * 𝔪₂) =
          globalIdealCount K n a c 𝔪₁ * globalIdealCount K n a c 𝔪₂ ∧
        globalOrbitalCoeff K n a c (𝔪₁ * 𝔪₂) =
          globalOrbitalCoeff K n a c 𝔪₁ * globalOrbitalCoeff K n a c 𝔪₂))

/-- **3. All-Rank Characteristic-Free Local Orbital–Kloosterman Formula & Unit Independence
(`arXiv:2608.22431v1`, §1.5; `arXiv:2404.10139v2`, §§2.4 & 2.6.4)**:
Over *every* discrete valuation ring `R` with finite residue field of size `q = residueCard R`
(including arbitrarily ramified dyadic local rings), for *every* rank `n ≥ 2` and *every* nonzero
`c ∈ R` of valuation `e = v_R(c)`, the local zero-frequency Kloosterman–orbital coefficients are
strictly independent of the unit factor `u ∈ Rˣ`, and for every `z ∈ ℂ` with `Re(z) > 0` their
Dirichlet series converges to the closed-form rational Euler factor
`(∏_{j=2}^n (1 - q^{-((j-1)z+1)}) / (1 - q^{-j z})) · [e + n - 1 choose n - 1]_{q^{-z}}`. -/
def all_rank_local_orbital_kloosterman_formula : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ}, 2 ≤ n →
    ∀ {c : R}, c ≠ 0 →
      let q := residueCard R
      let e := multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})
      (∀ (u : Rˣ) (k : ℕ), localZeroFreqCoeff R n ((u : R) * c) k = localZeroFreqCoeff R n c k) ∧
      (∀ z : ℂ, 0 < z.re →
        HasSum (fun k : ℕ => localZeroFreqCoeff R n c k * (q : ℂ) ^ (-(k : ℂ) * z))
          ((∏ j ∈ Finset.Icc 2 n,
              (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
                (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
            qBinom e (n - 1) ((q : ℂ) ^ (-z))) ∧
        qBinom e (n - 1) ((q : ℂ) ^ (-z)) =
          ∏ j ∈ Finset.Icc 1 (n - 1),
            (1 - (q : ℂ) ^ (-(((e + j : ℕ) : ℂ) * z))) /
              (1 - (q : ℂ) ^ (-((j : ℂ) * z))))

/-- **4. All-Rank Global Beyond Endoscopy Kloosterman–Orbital Dedekind Zeta Identity
(`[Art18, §3]`, `[DE26b, §1.5]`, `arXiv:2404.10139v2`, Theorem 9.3 without `(Hyp-split)`)**:
Over *every* number field `K` (without assuming `2` splits in `K`), for *every* rank `n ≥ 2`,
*every* nonzero `c ∈ 𝓞 K`, and *every* `z ∈ ℂ` with `Re(z) > 1 / 2`, the global Beyond Endoscopy
zero-frequency Kloosterman–orbital Dirichlet series converges unconditionally to
`(∏_{j=2}^n ζ_K(j z) / ζ_K((j - 1) z + 1)) · ∏_v [v(c) + n - 1 choose n - 1]_{(Nm 𝔭_v)^{-z}}`. -/
def all_rank_global_orbital_dedekind_zeta_identity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {n : ℕ}, 2 ≤ n →
    ∀ {c : 𝓞 K}, c ≠ 0 →
      ∀ z : ℂ, (1 : ℝ) / 2 < z.re →
        HasSum
          (fun 𝔪 : {𝔪 : Ideal (𝓞 K) // 𝔪 ≠ ⊥} =>
            globalZeroFreqCoeff K n c 𝔪.1 * (𝔪.1.absNorm : ℂ) ^ (-z))
          ((∏ j ∈ Finset.Icc 2 n,
              NumberField.dedekindZeta K ((j : ℂ) * z) /
                NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) *
            ∏' v : FinPlace K,
              qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
                ((v.asIdeal.absNorm : ℂ) ^ (-z)))

/-- **5. All-Rank Trivial-Representation Hecke-Trace Isolation, Global Meromorphic Continuation,
and Scaled-`ρ` Satake Residue Hierarchy (`[DE26b, §1.5]`, `arXiv:2603.21506v2`, Remark 19)**:
Over *every* number field `K`, *every* rank `n ≥ 2`, and *every* nonzero `c ∈ 𝓞 K`:
(a) At every finite place `v` and valuation `e`, the integral determinant-`e` coset space
`integralDetOrbitQuotient n v e` in `FinitePlaceGL n v` is finite of cardinality
`(Nm 𝔭_v)^{(n-1)e} [e + n - 1 choose n - 1]_{(Nm 𝔭_v)⁻¹}`, and at `z = 1` all `n - 1` Dedekind
zeta ratios telescope identically so the global zero-frequency Dirichlet series isolates
`(Nm(c))^{-(n-1)} ∏_v |integralDetOrbitQuotient n v (v(c))|`;
(b) The global Dirichlet series admits a meromorphic continuation `D_mero` to `ℂ` whose punctured
residue limit at every `z = 1 / m` (`2 ≤ m ≤ n`) telescopes unconditionally to
`(Res_{s=1} ζ_K(s) / m) · (∏_{r=2}^{m-1} ζ_K^{mero}(r/m) / ∏_{r=n+1}^{n+m-1} ζ_K(r/m))` times the
local product, is strictly nonzero at `m = 2`, and has local eigenvalue factors matching the
complete homogeneous Satake trace of `scaledRhoSatakeParameter v n m` at `(1 / m) ρ_{GL_n}`. -/
def all_rank_residual_spectrum_isolation_and_pole_hierarchy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {n : ℕ}, 2 ≤ n →
    ∀ {c : 𝓞 K}, c ≠ 0 →
      (∀ (v : FinPlace K) (e : ℕ),
        Finite (integralDetOrbitQuotient n v e) ∧
        (Nat.card (integralDetOrbitQuotient n v e) : ℂ) =
          (v.asIdeal.absNorm : ℂ) ^ ((n - 1) * e) *
            qBinom e (n - 1) ((v.asIdeal.absNorm : ℂ)⁻¹)) ∧
      HasSum
        (fun 𝔪 : {𝔪 : Ideal (𝓞 K) // 𝔪 ≠ ⊥} =>
          globalZeroFreqCoeff K n c 𝔪.1 * (𝔪.1.absNorm : ℂ) ^ (-(1 : ℂ)))
        ((((Ideal.span {c}).absNorm : ℂ) ^ (n - 1))⁻¹ *
          ∏' v : FinPlace K,
            (Nat.card
              (integralDetOrbitQuotient n v (multiplicity v.asIdeal (Ideal.span {c}))) : ℂ)) ∧
      (∃ (D_mero g : ℂ → ℂ),
        IsContinuation K g ∧
        MeromorphicOn D_mero Set.univ ∧
        (∀ z : ℂ, (1 : ℝ) / 2 < z.re →
          HasSum
            (fun 𝔪 : {𝔪 : Ideal (𝓞 K) // 𝔪 ≠ ⊥} =>
              globalZeroFreqCoeff K n c 𝔪.1 * (𝔪.1.absNorm : ℂ) ^ (-z))
            (D_mero z)) ∧
        (∀ m ∈ Finset.Icc 2 n,
          Tendsto
            (fun z : ℂ => (z - (1 / (m : ℂ))) * D_mero z)
            (𝓝[≠] (1 / (m : ℂ)))
            (𝓝 ((g 1 / (m : ℂ)) *
              ((∏ r ∈ Finset.Icc 2 (m - 1), meromorphicZeta g ((r : ℂ) / (m : ℂ))) /
                (∏ r ∈ Finset.Icc (n + 1) (n + m - 1),
                  NumberField.dedekindZeta K ((r : ℂ) / (m : ℂ)))) *
              (∏' v : FinPlace K,
                qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
                  ((v.asIdeal.absNorm : ℂ) ^ (-(1 / (m : ℂ)))))))) ∧
        (∃ L₂ : ℂ, L₂ ≠ 0 ∧
          Tendsto
            (fun z : ℂ => (z - (1 / (2 : ℂ))) * D_mero z)
            (𝓝[≠] (1 / (2 : ℂ)))
            (𝓝 L₂)) ∧
        (∀ (v : FinPlace K) (m : ℕ), m ∈ Finset.Icc 2 n →
          ∀ e : ℕ,
            qBinom e (n - 1) ((v.asIdeal.absNorm : ℂ) ^ (-(1 / (m : ℂ)))) =
              (v.asIdeal.absNorm : ℂ) ^ (-((((n - 1) * e : ℕ) : ℂ) / (2 * (m : ℂ)))) *
                satakeCompleteHomogeneousTrace (scaledRhoSatakeParameter v n m) e))

end Claim

end TruthMines.Results.HigherRankBeyondEndoscopy

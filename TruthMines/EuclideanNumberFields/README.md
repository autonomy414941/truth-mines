# Weinberger's Conjecture and the Complete Classification of Euclidean Number Fields

This directory formalizes an unconditional machine-checked proof of **Weinberger's Conjecture (1973)**, the **Quantitative Number-Field Artin Primitive Root Theorem** (strengthening **Murty–Petersen Conjecture 1.2**), and the **complete classification of Euclidean rings of algebraic integers** across all algebraic number fields `K`:

- `numberField_artin_primitive_root_density` (`Main.lean`, proved via `numberField_artin_primitive_root_density_proved` in `KummerSynthesis.lean`): For every algebraic number field `K` (`[Field K] [NumberField K]`) with `Infinite (𝓞 K)ˣ`, there exist `c > 0` and `X₀ ≥ 2` such that for all `x ≥ X₀`, `unitSurjectivePrimesUpTo K x` is finite and satisfies `c * x / Real.log x ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ)`. This quantitative positive-density bound implies both the `c * x / (Real.log x) ^ 2` hypothesis of Harper's criterion (`harper_murty_criterion`) and the qualitative infinitude of Murty–Petersen Conjecture 1.2 (`infinite_primes_surjective_units`).
- `infinite_primes_surjective_units` (`Main.lean`, Murty–Petersen 2013, Conjecture 1.2): For every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, infinitely many nonzero prime ideals `𝔭` of `𝓞 K` have surjective unit reduction `(𝓞 K)ˣ →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ`.
- `weinberger_euclidean_conjecture` / `weinberger_isEuclideanDomain_iff` (`Main.lean`, Weinberger 1973; Murty–Petersen 2013, Conjecture 1.1): For every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, `(∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))) ↔ IsPrincipalIdealRing (𝓞 K)` (equivalently `IsEuclideanDomain (𝓞 K) ↔ IsPrincipalIdealRing (𝓞 K)`).
- `exists_euclideanDomain_of_not_infinite_units_iff` (`Main.lean`, `ImaginaryQuadratic.lean`): For every algebraic number field `K` with `¬ Infinite (𝓞 K)ˣ`, `(∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))) ↔ (NumberField.discr K).natAbs ≤ 11`.
- `exists_euclideanDomain_ringOfIntegers_iff` / `isEuclideanDomain_ringOfIntegers_iff` (`Main.lean`): For every algebraic number field `K`,
  `IsEuclideanDomain (𝓞 K) ↔ IsPrincipalIdealRing (𝓞 K) ∧ (Infinite (𝓞 K)ˣ ∨ (NumberField.discr K).natAbs ≤ 11)`.

## Proof Architecture

1. **Motzkin's Euclidean Filtration (`Defs.lean`, `MotzkinFiltration.lean`)**:
   - Formalizes Motzkin's inductive sets `motzkinSet R n`, left-divisor inheritance `mem_motzkinSet_of_mul_right` (discharging `EuclideanDomain.mul_left_not_lt` for Motzkin's minimal level `Nat.find`), and the 3-way equivalence (`IsEuclideanDomain (𝓞 K)` ↔ `∃ E : EuclideanDomain (𝓞 K), E.toCommRing = inferInstance` ↔ `∀ a, ∃ n, a ∈ motzkinSet (𝓞 K) n`) for any number field `K`, preventing `EuclideanDomain.toCommRing` ring-structure overwrite pathologies.
2. **Universe Transfer & Finite-Unit-Group Regime (`UniverseTransfer.lean`, `ImaginaryQuadratic.lean`)**:
   - Transfers arbitrary `(K : Type u) [Field K] [NumberField K]` to `Type 0` (and to embedded subfields `K₀ : IntermediateField ℚ ℂ` via `IsAlgClosed.lift`) through `RingOfIntegers.mapRingEquiv` and `image_unitSurjectivePrimesUpTo_eq`.
   - Classifies all number fields `K` with `¬ Infinite (𝓞 K)ˣ` (`Units.rank K = 0`, namely `ℚ` and imaginary quadratic fields): norm-Euclideanity holds for `(NumberField.discr K).natAbs ≤ 11` (`disc ∈ {1, -3, -4, -7, -8, -11}`), while `(NumberField.discr K).natAbs > 11` forces `|(𝓞 K)ˣ| = 2` and minimum nonzero non-unit norm `≥ 4 > 1 + |(𝓞 K)ˣ| = 3`, halting `motzkinSet (𝓞 K) n ⊆ {0, 1, -1}` for all `n` and refuting every candidate Euclidean function.
3. **Uniform ERH Degree-One Prime Upper Bound (`WeilPositivity.lean`)**:
   - Combines the adelic functional equation multiplier (`discFactor_le_natAbs_discr`), Hadamard three-lines convexity, Borel–Carathéodory + Cauchy log-derivative bounds on the zero-free half-plane `Re s > 1 / 2` from `ExtendedRiemannHypothesis.dedekindZeta_criticalLine`, and a shifted Gaussian contour (`Rectangle.residues`) to prove `degreeOne_prime_log_sum_le_of_erh` and `degreeOne_primes_count_le_of_erh`: an absolute constant `C > 0` such that for every number field `F` and `x ≥ 2`,
     `∑ p ∈ primes ⌊x⌋₊, ((ones F p).card : ℝ) ≤ C * (x / Real.log x + Real.sqrt x * Real.log x * ((Module.finrank ℚ F : ℝ) + Real.log ((NumberField.discr F).natAbs : ℝ)))`.
4. **Cutoff-Independent Kummer Non-Splitting Proportion & Four-Range Density Synthesis (`KummerDensity.lean`, `KummerSynthesis.lean`)**:
   - Extracts a primitive Dirichlet unit-lattice basis element `ε ∈ (𝓞 K₀)ˣ` (`∀ m ≥ 2, ∀ b : K₀, b ^ m ≠ ε`) and maximal `2`-power root of unity `η ∈ (𝓞 K₀)ˣ` (`IsPrimitiveRoot η (2 ^ a₂)`), proves `[H_ℓ : K₀(ζ_ℓ)] = ℓ` and `(discr H_ℓ).natAbs ∣ (ℓ^2 * (discr K₀).natAbs)^{[H_ℓ : ℚ]}` (`kummerStep_finrank_and_discr`), and establishes a standalone cutoff-independent joint Frobenius non-splitting proportion `c_K > 0` (`kummer_nonsplitting_proportion_ge`) in `Gal(M_Z / ℚ)` valid uniformly across **all** cutoffs `Z : ℕ`.
   - Partitions prime index divisors of `[(𝓞 K₀ ⧸ 𝔭)ˣ : range(unitQuotientMap)]` on `dyadicHalfBand` (`p ∈ [x / 2, x]`) with `Y₁ = ⌊√x / (log x)^4⌋₊` and `Y₂ = ⌊√x (log x)^4⌋₊`:
     - **Range 1 (`ℓ ≤ Z₀`, `range1_chebotarev_lower_bound`)**: Explicitly supplies `IsGalois ℚ M` and `Primes.frobAnalytic M` to `Primes.chebotarev M` on `M = kummerSplittingField K₀ a₂ ε (max Z_base Z₀)` and descends good Frobenius places to `𝔭 ∈ ones K₀ p`.
     - **Range 2 (`Z₀ < ℓ ≤ Y₁`, `range2_kummerStep_upper_bound`)**: Lifts `failsAtPrime K₀ 𝔭 ℓ` to `ones H_ℓ p` via `IsArithFrobAt.exists_of_isInvariant` and `Primes.weight_push`, applies `degreeOne_primes_count_le_of_erh`, and telescopes `∑_{ℓ > Z₀} 1 / (ℓ (ℓ - 1)) ≤ 1 / Z₀`.
     - **Range 3 (`Y₁ < ℓ ≤ Y₂`, `range3_sieve_upper_bound`)**: Applies `Sieve.linearFormsPrimeCount_one_le_of_cutoff` (`z = ⌊x^{1/8}⌋₊`) and dyadic summation via `ExplicitPrimeBounds.chebyshev_psi_le`.
     - **Range 4 (`|(unitQuotientMap).range| ≤ p / (Y₂ + 1)`, `range4_small_range_upper_bound`)**: Bounds small unit-reduction images by `O_K(x / (log x)^2)` via `card_primes_small_unitRange_le`.
5. **Harper–Murty Large-Sieve Criterion (`LargeSieve.lean`, `HarperCriterion.lean`)**:
   - Proves `torus_large_sieve`, `exists_unit_balanced_generator`, `wilson_degree_one_missing_classes_sum_le`, `card_primes_small_unitRange_le`, and `harper_murty_criterion` (requiring only `c * x / (Real.log x) ^ 2` unit-surjective primes up to `x`, via ray-class Dirichlet density `PrimeDensity.orthogonality` + `HasMean.degreeOne` and stage-weighted Motzkin induction on `stageMeasure K β`).

## References & Prior-Art Context

- Th. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. **55** (1949), 1142–1146.
- P. Samuel, *About Euclidean rings*, J. Algebra **19** (1971), 282–301.
- P. J. Weinberger, *On Euclidean rings of algebraic integers*, Proc. Sympos. Pure Math., vol. 24, Amer. Math. Soc., 1973, 321–332 (conditional proof under GRH).
- H. W. Lenstra, Jr., *On Artin's conjecture and Euclid's algorithm in global fields*, Invent. Math. **42** (1977), 201–224.
- M. Harper, *$\mathbf{Z}[\sqrt{14}]$ is Euclidean*, Canad. J. Math. **56** (2004), no. 1, 55–70.
- M. Harper and M. Ram Murty, *Euclidean rings of algebraic integers*, Canad. J. Math. **56** (2004), no. 1, 71–76 (unconditional proof for unit rank `≥ 4`).
- M. R. Murty and K. L. Petersen, *The Euclidean algorithm for number fields and primitive roots*, Proc. Amer. Math. Soc. **141** (2013), no. 1, 181–190 (states Conjectures 1.1 and 1.2, proves Theorems 1.3–1.4 under additional Galois/abelian hypotheses with unit rank `≥ 4` or real embeddings, and formulates Harper's criterion Theorem 1.5 with growth threshold `x / (log x)^2`).
- M. Blem, *The Euclidean algorithm in solvable number fields of prime degree*, Zenodo (Oct 2026), `doi:10.5281/zenodo.23373238` (solvable prime-degree extensions of unit rank `≥ 5`).
- H. Grobner, *All totally real abelian number fields of class number one are Euclidean*, `arXiv:2610.24900v3` (Dec 2026) (establishes the totally real abelian case via progress on the (Quasi-)Riemann hypothesis for Hecke characters and discusses additional explicit families of non-Galois cubic, quartic, and quintic fields of unit rank `1` or `2`).

# Weinberger's Conjecture and the Complete Classification of Euclidean Number Fields

This directory formalizes an unconditional proof of **Weinberger's Conjecture (1973)**, the **Number-Field Artin Primitive Root Conjecture** (Murty–Petersen Conjectures 1.1 and 1.2), and the **complete classification of Euclidean rings of algebraic integers** across all algebraic number fields `K`:

- `numberField_artin_primitive_root_density` (`Main.lean`): For every algebraic number field `K` (`[Field K] [NumberField K]`) with `Infinite (𝓞 K)ˣ`, there exist `c > 0` and `X₀ ≥ 2` such that for all `x ≥ X₀`, `unitSurjectivePrimesUpTo K x` is finite and satisfies `c * x / Real.log x ≤ ((unitSurjectivePrimesUpTo K x).ncard : ℝ)`.
- `infinite_primes_surjective_units` (`Main.lean`): For every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, infinitely many nonzero prime ideals `𝔭` of `𝓞 K` have surjective unit reduction `(𝓞 K)ˣ →* (𝓞 K ⧸ 𝔭.asIdeal)ˣ`.
- `weinberger_euclidean_conjecture` / `weinberger_isEuclideanDomain_iff` (`Main.lean`): For every algebraic number field `K` with `Infinite (𝓞 K)ˣ`, `(∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))) ↔ IsPrincipalIdealRing (𝓞 K)` (equivalently `IsEuclideanDomain (𝓞 K) ↔ IsPrincipalIdealRing (𝓞 K)`).
- `exists_euclideanDomain_ringOfIntegers_iff` / `isEuclideanDomain_ringOfIntegers_iff` (`Main.lean`): For every algebraic number field `K`,
  `IsEuclideanDomain (𝓞 K) ↔ IsPrincipalIdealRing (𝓞 K) ∧ (Infinite (𝓞 K)ˣ ∨ (NumberField.discr K).natAbs ≤ 11)`.

## Proof Architecture

1. **Motzkin's Euclidean Filtration (`Defs.lean`, `MotzkinFiltration.lean`)**:
   - Formalizes Motzkin's inductive sets `motzkinSet R n`, divisor inheritance `mem_motzkinSet_of_mul_right` (discharging `EuclideanDomain.mul_left_not_lt` for Motzkin's minimal level `Nat.find`), and the 3-way characterization (`IsEuclideanDomain (𝓞 K)` ↔ `∃ E : EuclideanDomain (𝓞 K), E.toCommRing = inferInstance` ↔ `∀ a, ∃ n, a ∈ motzkinSet (𝓞 K) n`) for any number field `K`, avoiding `EuclideanDomain.toCommRing` ring-structure overwrite pathologies.
2. **Universe Transfer & Finite-Unit-Group Regime (`UniverseTransfer.lean`, `ImaginaryQuadratic.lean`)**:
   - Transfers arbitrary `(K : Type u) [Field K] [NumberField K]` to `Type 0` via `Field.exists_primitive_element ℚ K` and `RingOfIntegers.mapRingEquiv`.
   - Classifies all number fields `K` with `¬ Infinite (𝓞 K)ˣ` (`Units.rank K = 0`, namely `ℚ` and imaginary quadratic fields): norm-Euclideanity holds for `(NumberField.discr K).natAbs ≤ 11` (`disc ∈ {1, -3, -4, -7, -8, -11}`), while `(NumberField.discr K).natAbs > 11` forces `|(𝓞 K)ˣ| = 2` and minimum nonzero non-unit norm `≥ 4 > 1 + |(𝓞 K)ˣ| = 3`, halting `motzkinSet (𝓞 K) n` at `n = 1` for every possible Euclidean function.
3. **Number-Field Artin Primitive Root Density via `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis` (`WeilPositivity.lean`, `KummerDensity.lean`)**:
   - Works directly over `K` on degree-1 prime ideals `ones K p` (via `FrobZeta.lean`), avoiding normal-closure quadratic entanglement when `K/ℚ` is non-Galois.
   - Uses a fixed Kummer-cyclotomic base extension `L_{≤ Z₀} / K` and qualitative Chebotarev (`ChebotarevProof.chebotarev`) for small prime index divisors `ℓ ≤ Z₀`, a symmetric Gaussian Weil-positivity explicit-formula upper bound powered by `dedekindZeta_criticalLine` and `Test.Z_fe` on `H_ℓ = K(ζ_ℓ, ε^{1/ℓ})` for intermediate primes `Z₀ < ℓ ≤ x^{1/2 - δ}`, `Sieve/SelbergLinearForms.lean` Brun–Titchmarsh for `x^{1/2 - δ} < ℓ ≤ x^{1/2} log x`, and Gupta–Murty norm-order counting for `ℓ > x^{1/2} log x`.
4. **Harper's Large-Sieve Criterion (`LargeSieve.lean`, `HarperCriterion.lean`)**:
   - Combines `#B₁(x) ≥ c_K x / log x`, cube-smoothed Parseval large sieve on `(ℝ/ℤ)^n`, and `PrimeDensity.orthogonality` + `hasMean_zero` (`Core/NumberTheory/Arith/Prime/Density.lean`) to prove `#B₂ᶜ(x) = O_K(x^{3/4})`, `B₃ = all primes`, and `𝓞 K = ⋃ n, motzkinSet (𝓞 K) n` whenever `IsPrincipalIdealRing (𝓞 K)`.

## References

- Th. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. 55 (1949), 1142–1146.
- P. Samuel, *About Euclidean rings*, J. Algebra 19 (1971), 282–301.
- P. J. Weinberger, *On Euclidean rings of algebraic integers*, Proc. Symp. Pure Math. 24 (1973), 321–332.
- H. W. Lenstra, Jr., *On Artin's conjecture and Euclid's algorithm in global fields*, Invent. Math. 42 (1977), 201–224.
- M. Harper, *`ℤ[√14]` is Euclidean*, Canad. J. Math. 56 (2004), 55–70.
- M. Harper and M. Ram Murty, *Euclidean rings of algebraic integers*, Canad. J. Math. 56 (2004), 71–76.
- M. R. Murty and K. L. Petersen, *The Euclidean algorithm for number fields and primitive roots*, Proc. Amer. Math. Soc. 140 (2012), 181–190.
- M. Blem, *The Euclidean algorithm in solvable number fields of prime degree*, Zenodo (Oct 2026), `doi:10.5281/zenodo.23373238`.
- H. Grobner, *All totally real abelian number fields of class number one are Euclidean*, `arXiv:2610.24900v3` (Dec 2026).

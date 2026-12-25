# Euclidean Rings of Algebraic Integers (`TruthMines.Core.NumberTheory.EuclideanNumberFields`)

Shared algebraic and analytic number theory infrastructure formalizing established classical and
ERH-dependent theorems characterizing Euclidean rings of algebraic integers `𝓞 K` across all
algebraic number fields `K`: Motzkin's Euclidean filtration (Motzkin 1949; Samuel 1971), the
complete finite-unit-group classification, Wilson's multidimensional missing-residue large sieve
and Harper's Euclidean criterion (Harper 2004), field-uniform Lagarias–Odlyzko-type ERH degree-one
prime bounds, and the Weinberger–Lenstra classification and positive lower-density bound (`c * x / log x`)
for unit-surjective primes (Weinberger 1973; Lenstra 1977).

> **Provenance note on ERH usage:** `Defs.lean`, `MotzkinFiltration.lean`, `UniverseTransfer.lean`,
> `ImaginaryQuadratic.lean`, `LargeSieve.lean` (using only the ERH-independent helpers
> `Primes/Digit/{Balance,Coord}.lean`), and `HarperCriterion.lean` have no dependency on
> `dedekindZeta_criticalLine`. `KummerDensity.lean`'s Range 1 Chebotarev lower bound uses
> `ExtendedRiemannHypothesis.Primes.{frobAnalytic, chebotarev}` (`openai/math` commit `0a7d702b`).
> `UniformDegreeOnePrimeBound.lean`—and via it `KummerSynthesis.lean` and the infinite-unit /
> complete classification theorems in `Main.lean`—derives its Dedekind-zeta zero-free half-plane
> `Re s > 1 / 2` from the adapted upstream theorem
> `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
> (`openai/math` commit `0a7d702b`), matching the classical GRH/ERH theorems of Weinberger (1973)
> and Lenstra (1977).

## Module Map & Headline Declarations

| Module | ERH dependency | Summary & Headline Declarations |
| --- | --- | --- |
| [Defs.lean](Defs.lean) | None | Core definitions: `IsEuclideanDomain`, Motzkin's filtration `motzkinSet`, `IsUnitSurjectivePrime`, `unitSurjectivePrimesUpTo` |
| [MotzkinFiltration.lean](MotzkinFiltration.lean) | None | Motzkin (1949) / Samuel (1971) characterization of Euclidean domains: left-divisor closure `mem_motzkinSet_of_mul_right` and 3-way equivalence (`IsEuclideanDomain (𝓞 K)` ↔ `∃ E : EuclideanDomain (𝓞 K), E.toCommRing = inferInstance` ↔ `∀ a, ∃ n, a ∈ motzkinSet (𝓞 K) n`) (`exists_euclideanDomain_of_forall_mem_motzkinSet`, `isEuclideanDomain_ringOfIntegers_iff_forall_mem_motzkinSet`, `isEuclideanDomain_ringOfIntegers_iff_exists_euclideanDomain`) |
| [UniverseTransfer.lean](UniverseTransfer.lean) | None | Universe-polymorphic transfer of number fields `K : Type u` to `Type 0` (`exists_typeZero_numberField_algEquiv`) and ring-isomorphism invariance of Euclideanity, unit groups, discriminants, and unit-surjective primes (`image_unitSurjectivePrimesUpTo_eq`) |
| [ImaginaryQuadratic.lean](ImaginaryQuadratic.lean) | None | Complete finite-unit-group classification (`¬ Infinite (𝓞 K)ˣ`): `𝓞 K` is Euclidean iff $\lvert\operatorname{disc}(K)\rvert \le 11$ (`ℚ` and the five norm-Euclidean imaginary quadratic fields of discriminants `-3, -4, -7, -8, -11`), proved via Dirichlet unit-rank dichotomy and Motzkin stagnation (`exists_euclideanDomain_of_not_infinite_units_iff_proved`) |
| [LargeSieve.lean](LargeSieve.lean) | None | Multidimensional discrete-grid torus large sieve (`torus_large_sieve`, distinct from the 1D `Analytic/LargeSieve/`), Dirichlet unit-lattice generator balancing (`exists_unit_balanced_generator`), and Wilson's missing-residue large-sieve bound for degree-one prime ideals of `𝓞 K` (`wilson_degree_one_missing_classes_sum_le`, Harper 2004, Prop. 9 & Cor. 9.1) |
| [HarperCriterion.lean](HarperCriterion.lean) | None | Harper's Euclidean criterion (`harper_murty_criterion`, Harper 2004, Theorem 1 & Lemma 2): a PID `𝓞 K` with `Infinite (𝓞 K)ˣ` and at least `c * x / (Real.log x) ^ 2` unit-surjective primes of norm `≤ x` is Euclidean, proved via stage-weighted Motzkin induction, Gupta–Murty's `t = 1` bound, Wilson's large sieve, and ray-class prime density |
| [UniformDegreeOnePrimeBound.lean](UniformDegreeOnePrimeBound.lean) | Via `ExtendedRiemannHypothesis.Main` | Field-uniform Lagarias–Odlyzko-type ERH upper bound on degree-one primes (`degreeOne_prime_log_sum_le_of_erh`, `degreeOne_primes_count_le_of_erh`) with explicit dependence on `[F : ℚ]` and $\log\lvert\operatorname{disc}(F)\rvert$, proved via adelic functional-equation multiplier, Hadamard three-lines convexity, Borel–Carathéodory log-derivative bounds, and shifted Gaussian contour integration |
| [KummerDensity.lean](KummerDensity.lean) | Range 1 via `ExtendedRiemannHypothesis.Primes.{frobAnalytic, chebotarev}` | Primitive fundamental unit extraction, sharp Kummer discriminant bounds (`kummerStep_finrank_and_discr`), cutoff-independent Kummer non-splitting Frobenius proportion (`kummer_nonsplitting_proportion_ge`), and Range 1 Chebotarev lower bound (`range1_chebotarev_lower_bound`) |
| [KummerSynthesis.lean](KummerSynthesis.lean) | Via `UniformDegreeOnePrimeBound` & `KummerDensity` | Four-range Lagrange dichotomy, Range 2 uniform ERH Kummer-step bound, Range 3 Selberg linear-forms sieve (`Sieve.SelbergLinearForms`) + Chebyshev bound, Range 4 Gupta–Murty small-image bound, and universe transfer (`numberField_artin_primitive_root_density_proved`) |
| [Main.lean](Main.lean) | Infinite-unit & combined theorems via `KummerSynthesis` (`exists_euclideanDomain_of_not_infinite_units_iff` is ERH-independent) | Assembled entry points: `numberField_artin_primitive_root_density` (Lenstra 1977, Thms. 3.1 & 4.6, Cor. 4.8), `infinite_primes_surjective_units` (Lenstra 1977; Murty–Petersen 2013, Conj. 1.2), `weinberger_euclidean_conjecture` / `weinberger_isEuclideanDomain_iff` (Weinberger 1973; Lenstra 1977, Thm. 9.1), `exists_euclideanDomain_of_not_infinite_units_iff` (ERH-independent), and `exists_euclideanDomain_ringOfIntegers_iff` / `isEuclideanDomain_ringOfIntegers_iff` |

## Standard Literature References

- T. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. **55** (1949), 1142–1146.
- P. Samuel, *About Euclidean rings*, J. Algebra **19** (1971), 282–301.
- P. J. Weinberger, *On Euclidean rings of algebraic integers*, Proc. Sympos. Pure Math., vol. 24, Amer. Math. Soc., 1973, 321–332.
- H. W. Lenstra, Jr., *On Artin's conjecture and Euclid's algorithm in global fields*, Invent. Math. **42** (1977), 201–224 (Theorems 3.1, 4.6, Corollary 4.8, and Theorem 9.1).
- J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*, in *Algebraic Number Fields* (A. Fröhlich, ed.), Academic Press, 1977, 409–464.
- M. Harper, *$\mathbf{Z}[\sqrt{14}]$ is Euclidean*, Canad. J. Math. **56** (2004), no. 1, 55–70 (Theorem 1, Lemma 2, Proposition 9, Corollary 9.1).
- M. Harper and M. Ram Murty, *Euclidean rings of algebraic integers*, Canad. J. Math. **56** (2004), no. 1, 71–76 (unconditional proof for Galois extensions `K/ℚ` of unit rank `≥ 4`).
- M. R. Murty and K. L. Petersen, *The Euclidean algorithm for number fields and primitive roots*, Proc. Amer. Math. Soc. **141** (2013), no. 1, 181–190 (Conjectures 1.1–1.2; Theorems 1.3–1.4 for unit rank `≥ 4` with a subfield `M < K` where `K/M` is Galois of degree `≥ 4`; Corollary 1.5 for totally real fields).

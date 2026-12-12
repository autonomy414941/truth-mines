# `TruthMines.ArtinRegularCofactorUnconditional`

Pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) formalization **unconditionally discharging `ArtinRegularCofactorFactorization` from `ArtinConjecture`** and eliminating the auxiliary cofactor factorization premise from `TruthMines.ArtinGRHStepanovBarriers.erh_artin_and_cofactor_factorization_implies_artin_grh_conjecture` to prove the unconditional two-premise implication
`ExtendedRiemannHypothesisStatement → ArtinConjecture → ArtinGeneralizedRiemannHypothesisConjecture`
directly on Levent Alpöge's 7 December 2026 Lean definitions (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`) and Mathlib's `NumberField.dedekindZeta`.

*(Note: the classical implication `ArtinConjecture → DedekindConjecture` is already marked `status: settled` in `frontier/notes/artin-holomorphy-implies-dedekind-quotients.md`; this package resolves the Mathlib local-to-global regular-representation cofactor factorization target `ArtinRegularCofactorFactorization` left open in `TruthMines.ArtinGRHStepanovBarriers`.)*

## Module Overview

1. **`RamifiedCosetEulerFactor.lean`** — *All-Prime Ramified Double-Coset Local Artin Euler Factors*:
   - `det_one_sub_smul_permEnd`, `cosetInvariantsLinearEquiv`, `det_one_sub_smul_cosetInvariants_dOrbit`, `isEulerFactor_cosetPermRep_tower`: proves that for any Galois-closed number-field tower `K → M → L` (`[IsGalois K L]`) and **every** height-one prime `v : HeightOneSpectrum (𝓞 K)` (including tamely and wildly ramified primes), the coset permutation module `cosetPermRep (L ≃ₐ[K] L) Gal(L/M)` has local Artin Euler factor `∏ᶠ w ∣ v, (1 - z ^ f(w/v))`.

2. **`DedekindZetaAndCofactorHolomorphy.lean`** — *`NumberField.dedekindZeta` Euler Product & Semisimple Cofactor Holomorphy*:
   - `hasProd_finsupp_eulerProduct`, `dedekindZeta_lseriesSummable`, `hasProd_dedekindZeta_eulerProduct`, `hasProd_dedekindZeta_tower_cosetPermRep`: establishes the convergent `HeightOneSpectrum` Euler product (`HasProd`) for Mathlib's `NumberField.dedekindZeta F s` on `1 < s.re` via Dedekind-domain unique ideal factorization and groups prime fibers above `𝓞 K` to match `cosetPermRep`.
   - `artinConjecture_entire_of_invariants_eq_bot`, `cosetPermRep_augmentation_split`: proves via strong induction on `Module.finrank` and Maschke's theorem (`Mathlib.RepresentationTheory.Maschke`) that under `ArtinConjecture`, **every** finite-dimensional invariant-free representation `ρ` (`Representation.invariants ρ = ⊥`) admits an entire function `g : ℂ → ℂ` representing its convergent Artin Euler product on `1 < s.re`.

3. **`UnconditionalArtinRegularCofactorAndGRH.lean`** — *Unconditional Cofactor Resolution & Cofactor-Free Artin GRH*:
   - `cosetPermRepTrivialEquivRegularRep`, `isEulerFactor_regularRep_all_primes`, `hasProd_dedekindZeta_regularRep`: identifies `cosetPermRep (L ≃ₐ[K] L) Gal(L/L)` equivariantly with `TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L)` to compute its local Artin Euler factor at all primes and prove `HasProd` convergence of its global Euler product to `NumberField.dedekindZeta L s`.
   - `artinConjecture_implies_artinRegularCofactorFactorization`, `erh_and_artin_implies_artin_grh_unconditional`, `erh_and_artin_implies_entire_cofactor_and_taylor_order_additivity`, `erh_and_artin_tower_subfield_zeta_critical_line_and_order_monotonicity`: proves `ArtinConjecture → ArtinRegularCofactorFactorization` unconditionally, deduces `ArtinGeneralizedRiemannHypothesisConjecture`, closed half-plane `1 ≤ s.re` non-vanishing, and exact `ℕ`-valued complex Taylor-order additivity `analyticOrderNatAt Z_L s₀ = analyticOrderNatAt Z_K s₀ + analyticOrderNatAt f s₀ + analyticOrderNatAt g s₀` from `ERH ∧ ArtinConjecture` alone, and establishes critical-line subfield Dedekind-zeta divisibility and vanishing-order monotonicity `analyticOrderNatAt Z_K s₀ ≤ analyticOrderNatAt Z_M s₀` across Galois towers `K → M → L`.

4. **`Questions.lean`** — *Frontier Catalog*:
   - Registers the three verified `#frontier` theorems alongside the open target `RationalArtinNonrealZeroSimplicityConjecture` (Murty–Perelli 1999).

# Frontier Note: `artin-regular-cofactor-unconditional`

## Context and Motivation

This note records the verified theorems and open frontier registered in `TruthMines/ArtinRegularCofactorUnconditional/`, closing the first open frontier target documented in `frontier/notes/artin-grh-stepanov-barriers.md` for Route C of Levent Alpöge's 7 December 2026 41-statement release (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`; [Hugging Face mirror](https://huggingface.co/datasets/nielsr/alpoge-lean-statements) and [Rubinstein et al. overview §XI](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf)).

In `TruthMines.ArtinGRHStepanovBarriers`, deducing `ArtinGeneralizedRiemannHypothesisConjecture` from `ExtendedRiemannHypothesisStatement` and `ArtinConjecture` (`erh_artin_and_cofactor_factorization_implies_artin_grh_conjecture`) required an explicit auxiliary hypothesis `ArtinRegularCofactorFactorization` asserting the existence of an entire cofactor $g$ satisfying $\zeta_L(s) = \zeta_K(s)(f(s)g(s))$ on $\operatorname{Re}(s) > 1$ for Mathlib's `NumberField.dedekindZeta`. While the external implication `ArtinConjecture → DedekindConjecture` is already settled in the literature (`frontier/notes/artin-holomorphy-implies-dedekind-quotients.md`), discharging `ArtinRegularCofactorFactorization` in pure-kernel Lean 4 on Mathlib's `NumberField.dedekindZeta` and Alpöge's ramified `IsEulerFactor` predicate remained open because it required:
1. Computing `IsEulerFactor` for `regularRep (L ≃ₐ[K] L)` (and coset permutation modules) at **all** height-one primes $v$ of $\mathcal{O}_K$, including tamely and wildly ramified primes;
2. Proving unconditional `HasProd` convergence of the `HeightOneSpectrum` Euler product to `NumberField.dedekindZeta F s` on $\operatorname{Re}(s) > 1$ and fiberwise prime grouping in Galois extensions; and
3. Decomposing arbitrary finite-dimensional invariant-free complements $U$ ($U^G = 0$) into nontrivial irreducibles via Maschke's theorem so `ArtinConjecture` assembles the entire cofactor $g$.

## Verified Results in `TruthMines/ArtinRegularCofactorUnconditional/`

1. **All-Prime Ramified Coset & Regular-Representation Local Artin Euler Factors (`RamifiedCosetEulerFactor.lean`, `UnconditionalArtinRegularCofactorAndGRH.lean`)**:
   - `det_one_sub_smul_permEnd`, `det_one_sub_smul_cosetInvariants_dOrbit`, `isEulerFactor_cosetPermRep_tower`, and `isEulerFactor_regularRep_all_primes` prove that for any Galois-closed tower $K \to M \to L$ and **every** prime $v \in \mathrm{HeightOneSpectrum}(\mathcal{O}_K)$ (ramified or unramified), the local Artin Euler factor of $\mathbb{C}[\mathrm{Gal}(L/K)/\mathrm{Gal}(L/M)]$ (and in particular `regularRep (L ≃ₐ[K] L)` at $M = L$) equals $\prod_{w \mid v} (1 - z^{f(w/v)})$.

2. **`NumberField.dedekindZeta` Euler Product & Invariant-Free Maschke Induction (`DedekindZetaAndCofactorHolomorphy.lean`)**:
   - `hasProd_finsupp_eulerProduct`, `dedekindZeta_lseriesSummable`, `hasProd_dedekindZeta_eulerProduct`, `hasProd_dedekindZeta_tower_cosetPermRep`, and `hasProd_dedekindZeta_regularRep` prove `HasProd` convergence of $\prod_w (1 - (\mathrm{absNorm}\,w)^{-s})^{-1}$ to `NumberField.dedekindZeta F s` on $\operatorname{Re}(s) > 1$ and equate `NumberField.dedekindZeta M s` (and `NumberField.dedekindZeta L s`) with the global Artin Euler product of `cosetPermRep` (and `regularRep`).
   - `artinConjecture_entire_of_invariants_eq_bot` proves by strong induction on `Module.finrank ℂ V` and Maschke's theorem that under `ArtinConjecture`, every finite-dimensional representation $\rho$ with `Representation.invariants ρ = ⊥` admits an entire completion of its global Artin Euler product.

3. **Unconditional Discharge of `ArtinRegularCofactorFactorization` & Cofactor-Free Critical-Line Artin GRH (`UnconditionalArtinRegularCofactorAndGRH.lean`)**:
   - `artinConjecture_implies_artinRegularCofactorFactorization` proves `TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture → TruthMines.ArtinGRHStepanovBarriers.ArtinRegularCofactorFactorization` unconditionally.
   - `erh_and_artin_implies_artin_grh_unconditional` eliminates the cofactor premise from `erh_artin_and_cofactor_factorization_implies_artin_grh_conjecture`, establishing `ExtendedRiemannHypothesisStatement → ArtinConjecture → ArtinGeneralizedRiemannHypothesisConjecture`.
   - `erh_and_artin_implies_entire_cofactor_and_taylor_order_additivity` and `erh_and_artin_tower_subfield_zeta_critical_line_and_order_monotonicity` establish closed half-plane $\operatorname{Re}(s) \ge 1$ non-vanishing, the unconditional $\mathbb{N}$-valued complex Taylor-order identity $\operatorname{ord}_{s_0}(Z_L) = \operatorname{ord}_{s_0}(Z_K) + \operatorname{ord}_{s_0}(f) + \operatorname{ord}_{s_0}(g)$, and critical-line subfield Dedekind-zeta divisibility $Z_M(s) = Z_K(s) F_M(s)$ with $\operatorname{ord}_{s_0}(Z_K) \le \operatorname{ord}_{s_0}(Z_M)$ across Galois towers $K \to M \to L$.

## Remaining Open Frontier

- **`RationalArtinNonrealZeroSimplicityConjecture`**: Registered in `Questions.lean` for nontrivial irreducible Artin representations over $\mathbb{Q}$ (Murty–Perelli 1999, *Amer. J. Math.* 121(2), 283–299), conjecturing that all non-real critical-strip zeros ($0 < \operatorname{Re}(s_0) < 1$, $\operatorname{Im}(s_0) \ne 0$) lie on $\operatorname{Re}(s_0) = 1/2$ and are simple (`analyticOrderNatAt f s₀ ≤ 1`), avoiding central real root-number zeros at $s_0 = 1/2$ (Armitage 1972) and base-change Selberg-class splittings over $K \ne \mathbb{Q}$.

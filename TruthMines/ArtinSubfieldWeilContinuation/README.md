# Subfield Non-Vanishing Reductions and Fixed-Embedding Weil Continuation

Ongoing Route C formalization campaign investigating how critical-line pole exclusion for non-rational irreducible Artin `L`-functions overcomes the `ord ζ_L = 4` Galois-conjugate dipole barrier (`Θ_blind = -χ_{3a} + χ_{3b} + χ₄`) identified in `TruthMines/ArtinDedekindGramBarriers`, and building the ramified Shapiro / induction bridge from `ArtinConjecture` to `DedekindConjecture` on `NumberField.dedekindZeta`.

## Current machine-checked results

- `anchored_monomial_carrier_nonneg` (`SubfieldNonvanishingAndWeilTwists.lean`): general unbounded-multiplicity pole-exclusion criterion for an irreducible character carried by a monomial representation whose complementary constituents are majorized by non-vanishing subfield zeta anchors.
- `icosahedral_quintic_sextic_nonvanishing_holomorphy` and `icosahedral_quintic_sextic_pair_minimal`: proves that non-vanishing of the quintic (`L^{A₄}`) and sextic (`L^{D₁₀}`) subfield Dedekind zetas at `s₀ ≠ 1` forces all five irreducible Artin `L`-functions of `A₅` to be holomorphic at `s₀` and forces `3 ∣ ord_{s=s₀} ζ_L` at arbitrary total zero order, and proves that `{L^{A₄}, L^{D₁₀}}` is minimal via the dual Galois dipoles at `ord ζ_L = 4` and `ord ζ_L = 5`.
- `weil_twisted_frobenius_trace_projection` and `weil_projected_kernel_sign_iff`: proves that fixed-embedding Fourier projection of twisted Frobenius traces isolates individual irreducible spectral weights `w_r` without `Gal(ℚ(χ_r)/ℚ)`-orbit averaging.

## Next milestones in this Draft PR

1. Prove the exact orbit-stabilizer / double-coset decomposition `I_Q \ G / H` on inertia invariants of permutation modules `(ℂ[G ⧸ H])^{I_Q}` at arbitrary ramified primes, yielding the local induction formula `det(1 - z • Frob_v | (ℂ[G/H])^{I_Q}) = ∏_{w ∣ v} (1 - z^{f(w/v)})`.
2. Connect the resulting Euler product over `HeightOneSpectrum` to Mathlib's `NumberField.dedekindZeta` (`LSeries` over ideal `absNorm`) to prove `ArtinConjecture → DedekindQuotient ∧ DedekindCompositum` directly on Alpöge's exact Lean statements.
3. Extend minimal subfield non-vanishing and fixed-embedding cyclotomic-anchor determinant criteria to `PSL₂(𝔽₇)` (order `168`, `ℚ(√{-7})`-conjugate 3D irreducibles) and general non-solvable groups.

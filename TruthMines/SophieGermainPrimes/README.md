# Sophie Germain Primes, Safe Primes, and Cunningham Chains

Pure-kernel Lean 4 formalization of the arithmetic, cyclotomic, Fermat-quotient, local admissibility,
and Maynard–Selberg / Bombieri–Selberg sieve-barrier theory of **Sophie Germain primes**
(`p` and `2p + 1` both prime), **safe primes**, and **Cunningham chains** of the first and second
kinds.

## Module Overview

- `Defs.lean`: Core definitions (`IsSophieGermainPrime`, `IsSafePrime`,
  `SophieGermainPrimeInfinitudeConjecture`, `cunninghamFirstTerm`, `cunninghamSecondTerm`,
  `IsCunninghamChainFirstKind`, `IsCunninghamChainSecondKind`), infinitude equivalences, closed-form
  iterated recurrences, and local residue laws modulo `6`, `12`, and `30`.
- `EulerLagrangeMersenneAndOrderRigidity.lean`:
  - Multiplicative order dichotomy in `(ZMod (2 * p + 1))ˣ` (`orderOf_zmod_safePrime_dichotomy`).
  - Self-contained Gauss–Frobenius eighth-root evaluation (`pow_2_eq_in_zmod_safePrime`) in
    `AlgebraicClosure (ZMod (2 * p + 1))` determining `(2 : ZMod (2 * p + 1)) ^ p`.
  - **Euler–Lagrange Composite Mersenne Theorem**
    (`safePrime_dvd_mersenne_of_mod_4_eq_3`,
    `not_prime_mersenne_of_sophieGermain_mod_4_eq_3`): for every Sophie Germain prime `p > 3`
    with `p ≡ 3 (mod 4)`, `(2p + 1) ∣ (2^p - 1)` and `2^p - 1` is strictly composite.
  - **Artin Primitive-Root Theorem on `p ≡ 1 (mod 4)` Safe Primes**
    (`orderOf_2_eq_2_mul_of_sophieGermain_mod_4_eq_1`): `2` has full multiplicative order
    `2p` modulo `2p + 1` whenever `p` is a `1 (mod 4)` Sophie Germain prime.
- `SophieGermainFermatFirstCaseTheorem.lean`:
  - Coprime `p`-th power extraction in `ℕ` and `ℤ` (`exists_int_odd_pow_of_isCoprime_mul_eq_pow`)
    and Barlow–Abel alternating quotient factorization (`odd_pow_add_eq_mul_barlowQuotient`,
    `isCoprime_add_barlowQuotient_of_not_dvd`).
  - **Sophie Germain's General Auxiliary-Prime Theorem**
    (`sophie_germain_auxiliary_prime_fermat_first_case`).
  - **Unconditional Case I of Fermat's Last Theorem for All Sophie Germain Primes**
    (`fermat_first_case_of_sophieGermainPrime`).
- `CunninghamChainLengthAndSieveBarriers.lean`:
  - Universal non-existence of infinite Cunningham chains of both kinds
    (`not_forall_prime_cunninghamFirstTerm`, `not_forall_prime_cunninghamSecondTerm`).
  - Primitive-root hitting and unconditional primorial divisibility
    (`dvd_succ_of_cunninghamFirstKind_double_pred`,
    `prod_primes_dvd_succ_of_cunninghamFirstKind`): `(∏ q ∈ S, q) ∣ (p + 1)` whenever `L ≥ 2q - 1`
    across primes `q ∈ S` with `ord_q(2) = q - 1`.
  - Bombieri–Selberg joint-parity linear-sieve lower-bound collapse
    (`sophieGermain_linear_sieve_lower_bound_collapse`).
- `MaynardSelbergSimplexAndAdmissibility.lean`:
  - **Universal Admissibility and Exact Local Forbidden-Residue Law**
    (`exists_nonZeroResidue_cunninghamFirstLinearForm`,
    `exists_nonZeroResidue_cunninghamSecondLinearForm`,
    `card_cunninghamFirstForbiddenSet_eq_min_orderOf`): for every odd prime `q` and every length `k`,
    the length-`k` Cunningham linear tuple `2^j x + (2^j - 1)` occupies exactly
    `min(k, ord_q(2)) ≤ q - 1 < q` forbidden residue classes modulo `q`.
  - **Tight Rational Sandwich `13859 / 10000 < M_2 ≤ 1388 / 1000 < 2` for the Two-Tuple
    Maynard–Selberg Sieve Constant** (`schurSimplexGap_nonneg`, `integral_schurSimplexProfile_le`,
    `maynardSelbergWitnessRatio_gt`, `maynardSelbergDiscreteSchur_le`), certifying via a degree-five
    Lukács–Bernstein polynomial Schur eigenweight that two-dimensional Maynard–Tao Selberg weights
    on `{n, 2n + 1}` cannot reach the Generalized Elliott–Halberstam threshold `M_2 > 2`.
- `Questions.lean`: Frontier registration (`@[open_question]`) for settled theorems and open
  conjectures.

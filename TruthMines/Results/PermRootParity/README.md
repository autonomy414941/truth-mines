# Parity of kth roots of permutations

This directory formalizes a complete proof of Conjecture 1.4 of L. M. Rivera, *"On the parity of $k$th roots of permutations"* ([`arXiv:2611.38356v1`](https://arxiv.org/abs/2611.38356), November 2026), together with an exact `p`-adic valuation theorem and the complete classification of universally sufficient values of `c` (`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`).

## Main results

Let `signedRootCount k c` be the signed number of solutions of `π ^ k = 1` in `Equiv.Perm (Fin c)`:

```text
T_k(c) = ∑_{π ∈ S_c, π^k = 1} sgn(π).
```

1. **Conjecture 1.4 (`signedRootCount_eq_zero_dvd`)**: For every positive integer `k` and every `c ≥ 2`,
   `signedRootCount k c = 0 → c * (c - 1) ∣ k`.
2. **Exact Universal Sufficiency & Canonical Product Classification (`forall_dvd_signedRootCount_eq_zero_iff`, `signedRootCount_mul_pred_eq_zero_iff`)**:
   For every `c ≥ 2`, the following are equivalent:
   - `∀ k > 0, c * (c - 1) ∣ k → signedRootCount k c = 0`,
   - `signedRootCount (c * (c - 1)) c = 0`,
   - `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`.

## Proof architecture

The proof avoids complex analysis and `p`-adic topology. Every step runs in formal power series `PowerSeries ℚ` with rational `p`-integrality `IsPIntegral p x := ¬ (p ∣ x.den)`.

- `Statement.lean`: Defines `signedRootCount`, `pValFloor p v n = -(n * (v + 1) + ν_p(n!))`, and the seven headline `Claim.*` propositions (`Claim.signedRootCount_eq_zero_dvd`, `Claim.riveraSignedRootDivisibility`, `Claim.signedRootExactPadicValuation`, `Claim.smooth2And3SignedRootZeros`, `Claim.smallSufficiencySignedRootZeros`, `Claim.signedRootSufficiencyExactSet`, `Claim.canonicalProductSignedRootZeros`).
- `Solution.lean`: Proves all seven public headline theorems corresponding to `Claim.*`.
- `Defs.lean`: Defines `signedRootEGF`, `signedRootLogPoly`, `IsPIntegral`, and elementary values of `signedRootCount`.
- `Recurrence.lean`: Proves the cycle-removal recurrence on `Equiv.Perm (Fin (n + 1))`, deduces the formal ODE `derivative (signedRootEGF k) = derivative (signedRootLogPoly k) * signedRootEGF k`, proves the complementary identity `signedRootEGF k = (1 + X) * exp(missingDivLog k)`, and establishes the unrepresentability sufficiency theorem along with `c(c - 1) ∣ k → T_k(c) = 0` for `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`.
- `DworkArtinHasse.lean`: Proves formal ODE uniqueness, exponential identities, Dwork's lemma for every prime `p` (including `p = 2`), `p`-integrality of the Artin-Hasse exponential `artinHasse p`, and the exact `p`-adic valuation of `coeff n (formalExp (β • artinHasseLog p))` for `β = ±1 / (u * p^(v + 1))` with `¬ p ∣ u`.
- `PadicValuation.lean`: Factors `signedRootEGF k = G * expand q H` where `q = p ^ (padicValNat p k + 1)`, proves `G` is `p`-integral by Dwork's lemma, proves every `coeff n H` has exact valuation `pValFloor p v n`, and deduces exact `p`-adic valuation formulas for `T_k(c)` (including the remainder valuation theorem `padicValInt_signedRootCount_eq_of_rem`).
- `MainTheorems.lean`: Proves `signedRootCount_eq_zero_dvd`, the exact classification for `k = 2^a` and `k = 2^a * 3^b`, the exact equivalence `T_k(c) = 0 ↔ c(c - 1) ∣ k` for `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`, and `p`-adic obstructions at `c = 8` (`k = 56`, `p = 5`) and `c = 11` (`k = 110`, `p = 2`).
- `SufficiencyClassification.lean`: Evaluates `signedRootEGF k` at the least non-divisor `q = leastNonDiv (c * (c - 1))` and `q + 1`, proves `q` is a prime power, establishes the polynomial divisibility dichotomy `¬ (c - q) ∣ c * (c - 1) ∨ ¬ (c - 1 - q) ∣ c * (c - 1)` for all `c ≥ 12`, and applies `padicValInt_signedRootCount_eq_of_rem` to prove `signedRootCount (c * (c - 1)) c ≠ 0` for every `c ≥ 2` outside `{2, 3, 4, 5, 6, 7, 9, 10}`, settling `Claim.signedRootSufficiencyExactSet` (`signedRootSufficiencyExactSet` in `Solution.lean`).

## Open question

- `SignedRootUnrepresentabilityCharacterization`: Does `T_k(c) = 0` hold if and only if neither `c` nor `c - 1` is a sum of integers `d ≥ 1` with `¬ d ∣ k`? The reverse direction is proved in `Recurrence.lean`. Because both `T_k(c)` and missing-divisor representability depend only on `{d ≤ c : d ∣ k} = {d ≤ c : d ∣ gcd(k, lcm(1..c))}` and `T_k(c) = 0` requires `c(c - 1) ∣ k` by `signedRootCount_eq_zero_dvd`, exhaustive checks in `experiments/perm-root-parity/verify_valuations.py` confirm the forward direction for all positive `k` and all `2 ≤ c ≤ 25`.

## Related work

- Adin, Hegedűs, and Roichman studied signed root enumerators as virtual characters of `S_n` and classical Weyl groups (*Journal of Algebra* 664, 2025; *Algebraic Combinatorics* 9, 2026).
- The Artin-Hasse factorization for the unsigned count `r_k(n) = |{π ∈ S_n : π^k = 1}|` has classical roots in the work of Ishihara, Ochiai, Takegahara, and Yoshida (*Annals of Combinatorics* 5, 2001).
- The present formalization adapts the Artin-Hasse factorization to the signed root enumerator `T_k(c)` (including the signed `p = 2` regime via `exp(2 X) * E_2(X)^(-1)`), resolves Conjecture 1.4 of [`arXiv:2611.38356v1`](https://arxiv.org/abs/2611.38356), and determines the exact set `{2, 3, 4, 5, 6, 7, 9, 10}` of universally sufficient degrees `c`.

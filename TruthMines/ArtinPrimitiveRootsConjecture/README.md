# `TruthMines.ArtinPrimitiveRootsConjecture`

Pure-kernel Lean 4 formalization of Kummer splitting criteria, Euler-product and Stevenhagen
entanglement-factor classifications, two-generator multiplicative-rank reductions, and Hooley
inclusion-exclusion sieve identities for **Artin's Primitive Root Conjecture**
(`ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i`, `parts.ii`, and power variants).

## Module Summary

- **`KummerSplittingAndOrderObstruction.lean`**: Proves the exact local Kummer splitting
  criterion `orderOf (a : ZMod p) = p - 1 ↔ (a : ZMod p) ≠ 0 ∧ ∀ q prime, q ∣ p - 1 →
  (a : ZMod p) ^ ((p - 1) / q) ≠ 1`, the `q`-th power equivalence
  `(a : ZMod p) ^ ((p - 1) / q) = 1 ↔ ∃ x : ZMod p, x ^ q = (a : ZMod p)`, the exact
  square / `-1` obstruction `primitiveRootPrimes a ⊆ {2, 3}` with `2 ∈ S(a) ↔ Odd a` and
  `3 ∈ S(a) ↔ (a : ZMod 3) = 2`, prime-power descent `p ∈ S(b ^ m) ↔ p ∈ S(b) ∧
  Nat.Coprime (p - 1) m`, and the squarefree Kummer-exponent equivalence for `d ∣ p - 1`.
- **`ArtinConstantAndEntanglementFactor.lean`**: Proves the uniform positive lower bound
  `7 / 20 < artinPartialProduct S ≤ 1` for every finite set `S` of primes via elementary
  telescoping `∑_{q=M+1}^{M+k} 1/(q(q-1)) = 1/M - 1/(M+k)` (plus `≤ 19/48` when `{2, 3, 5} ⊆ S`),
  the exact positivity/vanishing dichotomy `powCorrectionFactor m > 0` for `Odd m` vs. `= 0` for
  nonzero `Even m`, and the uniform lower bound `2 / 3 ≤ entanglementFactor b0 m` whenever `b0`
  is odd, squarefree, and `3 < b0`.
- **`HeathBrownThreePrimeAndRankReduction.lean`**: Proves the exact `Nat.totient (p - 1)` count
  of primitive roots in `(ZMod p)ˣ`, two-generator LCM primitive-root existence when
  `Nat.lcm (orderOf u) (orderOf v) = p - 1` with prime-index lower bound `q ≤ orderOf v`, and
  exact Fermat-prime (`p - 1 = 2 ^ k`) and safe-prime (`p = 2 * q + 1`) primitive-root criteria.
- **`HooleySieveAndNonAbelianBarriers.lean`**: Proves monotonicity, universal upper-bound
  soundness, and finite-prime completeness of `artinSieveIndicator a Q p`, the exact Hooley
  inclusion-exclusion identity expanding `artinSieveIndicator a Q p` as the signed powerset sum
  of squarefree Kummer divisor indicators `kummerDivisorIndicator a p (∏ q ∈ S, q)`, and the
  sieve tail-error dominance barrier.
- **`Questions.lean`**: Registers the four settled `@[open_question, search_keys ...]` theorem
  packages for Artin's primitive root conjecture.

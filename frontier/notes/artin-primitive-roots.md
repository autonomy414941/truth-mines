---
status: open
---

# Artin's Primitive Root Conjecture

Checked on 2026-12-12. Emil Artin's 1927 conjecture asks whether every integer $a \notin \{-1\} \cup \{n^2 : n \in \mathbb{Z}\}$ is a primitive root modulo infinitely many primes $p$, and whether the set $S(a)$ of such primes has positive natural density inside the primes equal to Artin's constant $A = \prod_q (1 - \frac{1}{q(q-1)}) \approx 0.3739558$ (when $a$ is not a proper power and its squarefree part $a_0 \not\equiv 1 \pmod 4$), or $A \cdot \prod_{q \mid m} \frac{q(q-2)}{q^2-q-1}$ times Stevenhagen's entanglement factor when $a = b^m$ or $b_0 \equiv 1 \pmod 4$.

- **Conditional and collective results**: Hooley (1967) proved both the qualitative and quantitative conjectures assuming the Extended Riemann Hypothesis (`HooleyHypothesis a`) for the Kummer fields $\mathbb{Q}(\zeta_k, a^{1/k})$ (`k` squarefree). Unconditionally, Gupta–Murty (1984) and Heath-Brown (1986) showed that Artin's conjecture holds for all but at most two primes and at most three squarefree integers (in particular for at least one of $\{2, 3, 5\}$).
- **Recent 2025–2026 developments**: Goldmakher and Péringuey (`arXiv:2502.19601`, 2025) formulated finer distribution conjectures under GRH; Murty and Naik (`arXiv:2608.21573`, 2026) reduced Artin's conjecture to a conjectured non-abelian large sieve inequality and established unconditional duality bounds toward it. A formalization of Hooley's conditional theorem under ERH is indexed in Palomar (`PALOMAR-2026-12-09-000042`), while unconditional positive density for any fixed $a$ remains open.

## Pure-kernel reductions and obstructions (`TruthMines.ArtinPrimitiveRootsConjecture`)

- **Local Kummer splitting, square/`-1` obstruction, and prime-power descent**: exact equivalence `orderOf (a : ZMod p) = p - 1 ↔ (a : ZMod p) ≠ 0 ∧ ∀ q prime, q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1`, equivalence with `q`-th powers `(a : ZMod p) ^ ((p - 1) / q) = 1 ↔ ∃ x : ZMod p, x ^ q = (a : ZMod p)`, exact `S(a) ⊆ {2, 3}` obstruction when `IsSquare a ∨ a = -1` (with `2 ∈ S(a) ↔ Odd a` and `3 ∈ S(a) ↔ (a : ZMod 3) = 2`), prime-power descent `p ∈ S(b ^ m) ↔ p ∈ S(b) ∧ Nat.Coprime (p - 1) m`, and exact squarefree Kummer-exponent equivalence for `d ∣ p - 1`.
- **Uniform Artin constant bounds and Stevenhagen entanglement positivity**: elementary telescoping `∑_{q=M+1}^{M+k} 1/(q(q-1)) = 1/M - 1/(M+k)` proves `7/20 < artinPartialProduct S ≤ 1` for every finite set `S` of primes (`≤ 19/48` when `{2, 3, 5} ⊆ S`), `powCorrectionFactor m > 0` iff `Odd m` (and `= 0` for nonzero `Even m`), and `2/3 ≤ entanglementFactor b0 m` whenever `b0` is odd, squarefree, and `3 < b0`.
- **Two-generator LCM primitive-root generation and safe-prime criteria**: exact `Nat.totient (p - 1)` primitive-root count in `(ZMod p)ˣ`, existence of a primitive root in `Subgroup.closure {u, v}` whenever `Nat.lcm (orderOf u) (orderOf v) = p - 1` with prime-index lower bound `q ≤ orderOf v`, and exact Fermat-prime (`p - 1 = 2 ^ k`) and safe-prime (`p = 2 * q + 1`) criteria.
- **Hooley inclusion-exclusion sieve identity and tail-error barrier**: exact monotonicity, soundness, and completeness of `artinSieveIndicator a Q p`, exact powerset expansion into squarefree Kummer divisor indicators `kummerDivisorIndicator a p (∏ q ∈ S, q)`, and the sieve tail-error dominance inequality.

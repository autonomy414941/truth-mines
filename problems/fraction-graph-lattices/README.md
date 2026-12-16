# A lattice construction for powers of fraction graphs

Status: solved

## Target

Solve the perturbation conjectures of [Buys, Polak and Zuiddam,
§5](https://arxiv.org/abs/2506.14654) and generalize to subgroup and
odd-cycle bounds. Compare with
[Donahue on odd cycles](https://github.com/0thernes/erdos-142-odd-cycle-infinite-family/releases/tag/v1.0.0).

## Central gap

Closed in Lean for every dimension d≥3 and ℓ≥0. The proposed
inverse-matrix perturbation equals an integral relation matrix B.
Its determinant is p′, A=p′B⁻¹ is integral, A−q′I has all principal
minors nonnegative and the exact lattice minimum is q′. The subgroup
has order p′. The ordinary independence inequality in this special case
was already known from Bohman's Theorem 1.4.

More generally, for n=bt+a take B with diagonal t, upper entries
−a b^(j−i−1) and lower entries floor(t/b^i)b^j (zero-based).
D=diag(b^(i+1)) B diag(b^(-j)) yields L−aJ where L is lower triangular
with diagonal n and strict lower entries n−b(t mod b^i). Its determinant
comes from a rank-one update. The sign argument uses monotonicity of
these remainders and a prefix induction, then continuity of principal
determinants. For the special case B(2,−1,0,…)ᵀ=m e₀ attains equality.

The order recurrence is p₀=1, p_{i+1}=floor(t/b^i)n^i+(t mod b^i)p_i.
The subgroup at modulus p_d has normalized distance ≥b/n, so rounding
gives α(E_{n/b}^d)≥p_d. On n=32j+41 the fifth power beats the
sixteenth-root family of Donahue. The new strict capacity lower bounds
20.3751695 and 36.4058182 for C₄₁ and C₇₃ also beat the stronger
individual bounds there.

## Ruled out

- **Computation.** The same construction at lengths 21 and 23 with
  d=4 improves the July 2026 preprint but falls below the authors'
  [subsequent updates](https://github.com/spectra-research/shannon-capacity-lean/blob/main/ShannonBounds/Main.lean).
  Those examples have been excluded from the claims.

## Next

The perturbation question is resolved. The exact odd-cycle capacities
and the problem of whether subgroups always suffice remain open.

## Branch / PR

[PR #623](https://github.com/tomato414941/truth-mines/pull/623)
on `fraction-graph-lattices`. All 12 Lean modules passed the compiled
audit, with only the standard axioms.

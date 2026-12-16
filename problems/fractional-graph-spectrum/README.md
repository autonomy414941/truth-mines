# Fractional homomorphisms and the finite graph spectrum

Status: solved

## Result (Lean)

Negative answer to [Fritz, Problem 6.8, p. 23](https://arxiv.org/pdf/1901.01090#page=23).
[PR #676](https://github.com/tomato414941/truth-mines/pull/676) proves
that there exist finite graphs G,H and a spectral point f for which

    G∘K₂ → H∘K₂,   H∘K₂ → G∘K₂,   f(G) > f(H).

TruthMines.FractionalSpectrum.fritz is unconditional. All 21 selected
modules passed the compiled Lean audit, and the static gate passed.
Edges denote distinguishability, sums are joins and products are OR
products. The first map is precisely Fritz's fractional condition.
[PR #604](https://github.com/tomato414941/truth-mines/pull/604) settled
Problem 6.10 and supplied the abstract separation argument. Its
failure of blow-up multiplicativity alone left 6.8 open. The new
argument rules out cancellation in the order itself.

## Proof (Lean)

Let D be the five-cycle with differences ±2 adjacent. Use
G = D∘KG(2d,2), keeping both orders of each pair as nonadjacent twins,
and H = D∘K_d. Tags select tokens in the forward map and a matching
gives the reverse. For all sufficiently large finite d the theorem
exponential_obstruction gives r in (0,1) such that an ordinary
conversion aG^n → bH^n with 0 < a ≤ b requires a² ≤ 4b² r^n.
Amplification and separation give f(H) < f(G).

Pull back the positive kernel with diagonal 1 and entries β/d between
neighboring sites (difference ±1), where β = (√5−1)/2. On support,
each entry is (β/d)^l for output site distance l. If k is the input
site distance, control the three moments with multipliers u^k, u^(−l)
and (d/β)^(l−k). They cancel with exponents m,m,1 if u^m=d/β.
The first two rates have no first-order loss in their product at u=1.

For the third, at a fixed input site word and output, large projected
families force marked tokens to agree. A high moment controls small
projections. On all ordered pairs the kernel testing equality of
the first token plus 0.01 times the number of shared tokens (with
multiplicity) plus the constant 2β/d is dominated in semidefinite
order by 2.15·2d times identity plus two thirds that amount times
the reversal. Sparsity of this majorant gives a factor 0.99^n
against the reference rate. The proof guide in the PR has details.

## Scope

The proof provides existence of a separating point and allows it
to depend on the alphabet. It does not give a small example.
The initial dimension-based approach in this card's first turn was
superseded by the pentagon and marked token argument.

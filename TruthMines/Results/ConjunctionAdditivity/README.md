# Sharp conjunction-additivity thresholds for unrestricted XOR–AND circuits

**Specification for early review; the two proofs are not yet formalized.**

The existing `TruthMines.Results.MultiplicativeComplexity.Statement` supplies
the unrestricted XOR–AND circuit model over the two-element field. Constants,
affine operations and fanout have zero multiplicative cost. Every AND gate
may read earlier nonlinear gate values. This is not a quadratic-only circuit
model and not the XOR direct-sum problem.

## Target claims

For a nonconstant scalar Boolean function `g` on $n$ inputs, let $s$ be its
exact minimum number of binary AND gates; `HasExactMC g s` is expressed using
the existing `MCLe`, `Circuit` and `Computes` definitions. Write
$\rho(g)=n-\dim\{v:\forall x,\ g(x+v)=g(x)\}$, the codimension of the
translation period subspace (zero derivatives, not all constant derivatives).

1. `Claim.conjunction_additivity`: for a nonconstant $g$, if either
   $\rho(g)\ge 2s-3$ or $s\le4$, its conjunction with one independent
   fresh input has multiplicative complexity exactly $s+1$.
2. `Claim.sharp_counterexample`: the explicit six-variable function
   $$g(a,b,c,d,e,f)=(1+abc)(f+(d+ab)(e+ac))$$
   has ANF degree five, $\rho(g)=6$, and multiplicative complexity five.
   Its conjunction with $m\ge1$ independent fresh inputs has complexity
   exactly $m+4$. Consequently the counterexample has the smallest
   gate count allowed by the second threshold and lies one unit below
   the first threshold.

The known dimension-five upper bound of Turan–Peralta puts the example
at the first possible input count if the all-dimension $s\le4$ threshold
is proved. That external upper bound is not a separate new formal claim
here. No exclusion of six-variable degree-four functions is asserted.
The nonconstant hypothesis is essential: constant zero and one have
zero AND complexity, and multiplication by a single fresh input also
has zero AND complexity for either constant.

## Intended proof and verification

The universal rank theorem uses the defect in the span of the linear
input forms of the AND gates of a putative optimal circuit for $y g$.
A triangular coordinate normalization, irredundancy at $y=1$ and the
first redundant gate at $y=0$ show that defect at most three is impossible.
The gate-count-four theorem combines the all-dimension orthogonal
dimension reduction to at most seven old variables with complete finite
prefix and quotient-oracle coverage. The recorded exact enumeration
alone is not a Lean proof: its normalization coverage, actual membership
witnesses and verifier correctness must be proved and all required
checks executed before submission.

The explicit five-gate circuit for $yg$ is
$(ab, c(1+a+y), (d+z_1)(e+z_2),z_1z_2,(y+z_4)(f+z_3))$.
It specializes to zero at $y=0$ and to $g$ at $y=1$.
The lower bound uses the reviewed three-AND quartic normal-form,
first-gate lifting and complementary quadratic-span argument (or its
complete proof-checked finite certificate). The ANF degree bound for
unrestricted circuits gives the remaining lower bounds for $m\ge1$;
appending $m-1$ fresh literal gates gives matching upper bounds.

## Prior art and intended mathematical delta

The established multiplicative complexity literature includes the
degree bound of Schnorr (1988/1989) and the quadratic rank theorem of
Mirwald–Schnorr (1992). The unrestricted model and affine invariance
are developed by Boyar–Peralta (2000) and Boyar–Find (2018).
Çalık–Turan–Peralta, [The Multiplicative Complexity of 6-variable
Boolean Functions](https://pmc.ncbi.nlm.nih.gov/articles/PMC7802510/)
(2018, §3), classify the AND costs of six-variable functions, and their
[Boolean Functions with Multiplicative Complexity 3 and 4](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=928931)
(2020, §3) studies the lower bound by affine-reduced input dimension
and classifies low-cost functions. These classifications and degree
bounds do not, by themselves, compare a function with its product
by an independent variable. The base repository's Obuchi separation
in `MultiplicativeComplexity` compares unrestricted and quadratic
models, not conjunction additivity.

Braulov et al., [Explicit Lower Bounds on Multiplicative Complexity](https://arxiv.org/abs/2612.22834)
(2026, Theorem 1.1), break the explicit linear $n-1$ lower-bound barrier
via directional affine dispersers; they do not imply the conjunctive
cost comparison for arbitrary nonconstant scalar functions considered here.
The intended advance is the sharp range of a one-variable conjunction
lower-bound reduction in the unrestricted model and its exact failure,
not a new general explicit superlinear circuit lower bound, a new
six-variable cost census or the XOR direct-sum conjecture.

Prior-art search scope checked 2026-12-31: published Boolean
multiplicative complexity, conjunction by a fresh/disjoint variable,
input-rank and small-gate classifications, recent explicit
lower bounds, and current repository results/active PRs.
No known result implying the combined sharp conjunction theorem
was found in this preliminary check; the external literature review
is not asserted exhaustive.

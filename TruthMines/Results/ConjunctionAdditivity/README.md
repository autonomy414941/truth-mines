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

The universal rank theorem uses the defect $2s-\dim U$, where $U$
is the span of the projections of the linear input forms of the AND
gates onto the **old** inputs (not including the fresh variable $y$)
of a putative optimal $s$-gate circuit for $y g$.
An old-input direction annihilating all these forms is a period of
every gate on each slice; the affine output derivative vanishes
because the $y=0$ slice is identically zero. This gives
$\rho(g)\le\dim U$. A triangular coordinate normalization,
irredundancy at $y=1$ and the first redundant gate at $y=0$ reduce
defect at most three to a smaller circuit for $g$; the proof needs
full minimality, not just independence of the gate classes on $y=1$.

The gate-count-four regime follows from the general rank theorem
without a seven-variable exhaustive enumeration. A function with
essential rank $r$ factors through a linear quotient of dimension
$r$ by its periods, and linear substitution is free. Thus a function
of essential rank at most four has complexity at most three by the
four-variable bound, and a function of essential rank at most two
has complexity at most one. Nonconstancy ensures positive essential
rank. For $s=4$ this forces $\rho(g)\ge5$, and for $s=3$ it forces
$\rho(g)\ge3$; the remaining $s$ already satisfy the rank inequality.
The proof will use a self-contained small four-variable bound, not
a large table of individual circuit witnesses.

The explicit five-gate circuit for $yg$ is
$(ab, c(1+a+y), (d+z_1)(e+z_2),z_1z_2,(y+z_4)(f+z_3))$.
It specializes to zero at $y=0$ and to $g$ at $y=1$.
The intended lower bound uses the three-AND quartic normal-form,
first-gate lifting and complementary quadratic-span argument, with
kernel-checked algebra rather than a large prefix-enumeration table. The ANF degree bound for
unrestricted circuits gives the remaining lower bounds for $m\ge1$;
appending $m-1$ fresh literal gates gives matching upper bounds.

## Published question and intended mathematical delta

The fresh-variable product question is posed explicitly by
Çalık–Sönmez Turan–Peralta, *The Multiplicative Complexity of
6-variable Boolean Functions*, Cryptography and Communications
11 (2019), 93–107, [§5 Conclusion, final paragraph before the
outlook](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=924738#page=16).
They note that, even for a six-variable function of complexity six,
it remains unproved whether multiplication by a seventh independent
variable increases the complexity to seven. This is a concrete
instance of the conjunction comparison considered here.

The proposed theorem fixes sharp all-dimension conditions for this
comparison and gives an explicit counterexample to the unrestricted
additivity principle immediately below that rank threshold and above
the four-gate threshold. **It does not decide the specific
six-input, six-gate case posed in the paper**; it delineates a
provable region and the failure outside it. This distinction is
important for the application to non-enumerative lower-bound
propagation beyond the six-variable census.

Obuchi's [point-indicator XOR padding theorem, Theorem A and the
scope discussion](https://raw.githubusercontent.com/ObuchiYuki/small-open-problems/main/problems/mc-padding-point-indicator/README.md)
(2026, research notes) instead studies $f(x)+1_{x_*}(x)y_1\cdots y_m$.
The author expressly separates that construction from the product
question in the Çalık–Sönmez Turan–Peralta paper. XOR padding does
not prove conjunction additivity.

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

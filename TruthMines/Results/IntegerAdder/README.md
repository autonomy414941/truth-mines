# A strict zero-error gap for every integer adder alphabet

Each sender uses the alphabet 0,…,q−1, with no feedback. A pair of
codes is admissible if coordinatewise integer sums identify the pair of
messages for every independent choice of the two indices. Write C₀(q)
for the supremum of log₂(|A||B|)/n over all such codes and lengths.

Put m=q−2. [Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves

    log₂(2(m+1)) ≤ C₀(q) ≤ log₂(2(m+√2)) − 0.00221/(m+√2).

The code for the lower bound uses the two endpoints for one sender and
the first q−1 symbols for the other. The sharper logarithmic bound in
the proof gives **C₀(3) ≤ 2.27024**.

[Kovačević, Theorem 2.1](https://arxiv.org/abs/2008.01138) gives
log₂(2(m+√2)) for the maximum entropy of the sum of two independent
inputs, the vanishing-error sum capacity. Thus the loss from requiring
zero error has order 1/q. This comparison uses the published value of
the maximum. Both inequalities above are proved independently in Lean.

The [ternary adder problem](https://www.gokhanmergen.com/agentic-information-theory/problems/zero-error-ternary-adder-mac.html)
also asks how the capacity grows with q. Its
[December 16 report](https://github.com/gokhanmergen/agentic-information-theory/blob/824f39aa58bfc6199e6803cc62357843f7015c56/attempts/zero-error-ternary-adder-mac/2026-12-16-gemini-referee.md)
gives 2.27137 for the ternary upper bound, using a reduction to binary
sections. For q=2 the direct binary bound of
[Yu](https://arxiv.org/abs/2609.33625) is stronger than ours.

## Proof

Use natural logarithms. Write Z=2(m+√2), r=(ln 2)/2, k=1−r. For a
message pair count three kinds of coordinates.

* A counts equal endpoints, so the sum is 0 or 2(q−1).
* B counts opposite endpoints.
* C counts all sums q−1, including those from two interior symbols.

In particular C≥B. Reflecting the second code about the midpoint
preserves decodability by swapping its two messages in a collision.
This interchanges A and B.

### A bound inside a rectangle

Give the pairs any product weights. In one slot let x,y be the masses of
the lowest and highest sums and c the mass of the center sum q−1.
The two opposite-endpoint orientations have product xy, so c²≥4xy.
Write a=x+y. For d=(x−y)/(a+c), or zero if the denominator vanishes,

    2d(x−y) − d²(a+c) ≥ a−c.

Assign the three outputs 0, 2(q−1), q−1 the log weights

    −r + 2d − d²,    −r − 2d − d²,    r − d²

and all other outputs log weight zero. The weights sum to at most Z
by cosh²(d)≤exp(d²). Their mean log weight, using the original
unnormalized masses, is at least k(a−c).
See [Endpoints.lean](Endpoints.lean), [Weights.lean](Weights.lean)
and [Bias.lean](Bias.lean).

### Marking opposite endpoints

Let β=3/40, t=ln(1+β), s=β/(1+β), and let S be the sum of exp(tB)
over all message pairs. Expand (1+β)ᴮ by marking any subset of the B
positions and specifying their orientations. Each marked pair has
weight β raised to its number M of marks. For fixed oriented marks the
allowed pairs form a rectangle. Given the messages the mean M is sB.

Use the preceding weights on each unmarked coordinate of that
rectangle. A marked coordinate has known sum and gets log weight −r.
Including the factor β and summing both orientations, the total budget
per coordinate is Z₁=Z+√2 β. For fixed marks the sum of product
weights over compatible messages is bounded by the product of the
budgets, by injectivity of the outputs. Sum over marks. The mean log
weight excluding βᴹ is at least the mean of

    G₁ = k(A−C) + (k−r)sB.

Indeed a marked slot has A=0 and C=1, and its contribution −r replaces
−k. Jensen's inequality gives ln S + E G₁ ≤ n ln Z₁, with expectation
under the tilted law exp(tB)/S.

### Removing the tilt

Give the extremes weight h/√2, the center j√2 and all others one.
Take h=1.02006 and j=1.042641, so Z₂=2m+√2(h+j). The same
count on outputs alone gives ln S + E G₂ ≤ n ln Z₂, where

    G₂ = (ln h−r)A + (ln j+r)C − tB.

[Coefficients.lean](Coefficients.lean) checks G₁+2G₂≥0 for every
A≥0 and C≥B≥0. Hence 3 ln S ≤ n(ln Z₁+2 ln Z₂).

Let L=ln(|A_code||B_code|) and use bars for uniform averages. Jensen
gives ln S ≥ L+t B̄. Finally apply the unweighted output count with
h=j=w=0.952931 and Z₃=2m+2√2 w. This gives

    L + (ln w−r)Ā + (ln w+r)B̄ ≤ n ln Z₃,

using C≥B. Apply both bounds also to the reflected code. Multiplying
the tilted bounds by 4 and the unweighted ones by 9 eliminates the
frequencies since 2t+3 ln w≥0. The result is

    L/n ≤ (4 ln Z₁ + 8 ln Z₂ + 9 ln Z₃)/21.

[Gap.lean](Gap.lean) evaluates this for q=3 and uses the tangent to
ln at Z to obtain the uniform gap for all q. All numerical log bounds
are checked in the kernel.

# How much cancellation does a short convolution circuit need?

2026-12-30. [Closed statements](Statement.lean) and [Lean proofs](Solution.lean) give a finite decomposition theorem and three consequences. The [applications](../../../papers/convolution-circuits/README.md) include disjoint-block counting, decomposable Boolean circuits and arithmetic circuits. The extractor constructions and model translations there are mathematical arguments outside the formal proof.

## Result

Take any finite commutative additive monoid G. A wire assigns a nonnegative real weight to each point. Write |p| for its total weight and w(p) for its support size. The free inputs have w(p)≤1. Each of s binary gates adds two available wires or convolves them. In a convolution every pair of points contributes the product of its weights at the sum of its indices. Reusing wires costs nothing. No depth, multilinearity or disjointness condition is imposed.

Fix an integer d≥2. Call p diffuse if d·p(x)≤|p| for every x. This includes the zero measure. Every output f admits an exact nonnegative decomposition

    f = a + ∑ᵢ pᵢ ∗ qᵢ ∗ rᵢ,       w(a) ≤ d + sd³,

where pᵢ and qᵢ are diffuse. There is no restriction on rᵢ or on the number of summands. The point is the size of the exceptional support.

For a target S⊆G suppose the sum of two independent diffuse probability distributions and an arbitrary independent third variable lands in S with probability at most δ. Then

    ∑_{x∈S} min(1, f(x)) ≤ d + sd³ + δ |f|.

Also, if δ<1 and supp(f)⊆S then w(f)≤d+sd³ with no bound on |f|. On a group the test is equivalent to testing just the two diffuse sources.

## Why the charge is per gate

Clip a measure at its d-th largest weight, taking the cutoff to be zero if the support is too small. The clipped measure is diffuse, since d entries attain the cutoff when it is positive. The excess is supported on at most d points.

The proof maintains a single set T of distinguished diffuse measures for the entire computation. Every t in T has w(t)≤d². Each available wire has a representation

    a + b + ∑_{t∈T} t ∗ cₜ,

where w(a)≤d and b is a sum of terms with two diffuse factors. The contexts cₜ may be different for each wire. Products of two distinguished factors join b. Convolving a term already in b with any further factor just enlarges its context. All occurrences of the same single t are collected by adding their contexts.

At a new gate only a+a′ or a∗a′ is unaccounted for. Its support size is at most max(2d,d²)=d². Clipping it adds at most one new member to T. Thus |T|≤s, even with repeated squaring. Finally clip each **accumulated** cₜ at the output. Its diffuse part pairs with t. Its small remainder contributes at most d³ points after convolving with t. This proves the decomposition.

Summing the test over paired terms controls their mass in S. The exceptional part contributes at most one per point to clipped coverage. If f is supported in S then every nonzero paired term would have its full mass there, impossible at δ<1. On a group convolution with any probability distribution preserves the diffuse bound, as it averages translates.

## Formal boundary

* **normalForm** proves the decomposition, using Pairs for the additive closure of products with two diffuse factors.
* **coverage** proves the clipped inequality.
* **contained** proves the support bound.
* **twoSources** proves the group reduction, including the unnormalized and zero cases.

The proof uses the nonnegative group or monoid algebra from Mathlib. A signed circuit gives a nonnegative majorant by taking absolute weights at the leaves and replacing subtraction by addition. Its total weight can greatly exceed that of the signed output. This distinction is essential to the counting application.

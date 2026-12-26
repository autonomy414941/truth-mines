# The quadratic cost of imbalance for cancellative pairs

For two nonempty families F,G of subsets of an n-set, write

    x = ln |F| / n,    y = ln |G| / n.

Assume that for each fixed b in G the differences a ∖ b distinguish
all a in F, and conversely. This is the cancellative pair condition.
The regions of (x,y) are precisely the length-n nonadaptive zero-error
rate pairs of Blackwell's binary multiplying channel in nats. Encode
a message by sending zero on the corresponding subset, so the common
output reveals the union. Each terminal knows its own set.

## Result

At every length n>0, for every 0<d≤1/25,

    |x−y| ≥ d    implies    x+y ≤ ln(9/4) − d²/8.

For each such d, **at every sufficiently large length** there are
cancellative pairs with

    x−y ≥ d    and    x+y ≥ ln(9/4) − 3d²/4.

Thus the optimal loss in the sum rate under a prescribed minimum
imbalance is of order d². In particular every sequence with sum rate
approaching ln(9/4) must have both rates approaching ln(3/2). The
point of maximal sum is unique in the closed region. The constants
in the two quadratic bounds differ. The exact curvature and the full
rate region remain open.

`TruthMines.Results.CancellativeStability.quadratic_imbalance` in
[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves both displayed assertions
after multiplying by n. The converse in that formulation includes n=0.

## Background

[Tolhuizen (2000)](https://doi.org/10.1109/18.841182) constructed
zero-error rate pairs, including the symmetric limit ln(3/2).
See also [Gu and Shayevitz (2021)](https://www.mdpi.com/1099-4300/23/11/1518)
on the capacity region. [Fang and Huang (2026)](https://arxiv.org/abs/2609.01483)
proved the sharp product bound (9/4)ⁿ. See also
[Chang (2026)](https://arxiv.org/abs/2609.09105) for a proof by
hypercontractivity. The product bound alone leaves the possibility
of a whole segment of unequal rates attaining the same sum.

## Proof of the converse

Use the noisy union of Fang and Huang with odds 2. The matrix scaling,
conditional independence, entropy identities and projection estimates
are imported from [Sandglass](../Sandglass/README.md). Write h for
binary entropy in nats and φ(t)=(1+t)ln(1+t)−t ln t.

At a coordinate let z denote its probability of belonging to the mask.
Conditionally on the mask let a,b be the respective probabilities that
the coordinate is absent from the two sets. Write S for expectation
restricted to masks omitting the coordinate, without renormalization.
The insertion identity gives z=S[2ab]. The first rate is bounded by
the average over coordinates of

    h(z) − z ln 2 + S[U(a,b)],
    U(a,b) = b h(a) − a φ(2b) + 2ab ln 2.

Exchange a,b for the other rate. Keep these directional terms separate
to measure imbalance. With g(t)=φ(2t)−h(t)−2t ln 2 one has

    U(a,b)+U(b,a) = −b g(a) − a g(b).

[Remainder.lean](Remainder.lean) proves g(t) ≥ 3t(1−2t)²/8 by
differentiating g(t)/t. The derivative is
−ln((1+2t)(1−t))/t². [Tilt.lean](Tilt.lean) and
[Directional.lean](Directional.lean) bound the possible excess of
one rate by

    U(a,b) ≤ b g(a) + 2ab ln 2 (|1−2a|+|1−2b|).

For example, bounding 2h(t)−φ(2t) on [0,1/2] reduces to studying
ln((1+2t)/(1−t))−4t ln 2. This vanishes at 0 and 1/4, is concave
in between, and changes sign under t ↦ 1/2−t.

For 0≤s≤1/25, completing squares in [Local.lean](Local.lean) yields

    (1+s)U(a,b)+(1−s)U(b,a) ≤ 5.95 s² · 2ab.

After applying S, the right side is 5.95 s² z. A quadratic upper
tangent to h at 1/3 absorbs this into the mask term.
[Upper.lean](Upper.lean) concludes

    (1+s)x+(1−s)y ≤ ln(9/4) + 2s².

If x−y ≥ d take s=d/4. The opposite sign follows by symmetry.

## Matching order

[Layers.lean](Layers.lean) and [Inner.lean](Inner.lean) check the
unequal parity-check construction. For weights k,l choose binary
labels of lengths k+1 and l+1, respectively, such that at least
half of each layer consists of linearly independent sets in its
own labeling. In each of these subfamilies, pass to a largest
fiber of the sum in the other labeling. Independence supplies
decoding, and the two sizes are at least

    binom(n,k)/(4·2ˡ),    binom(n,l)/(4·2ᵏ).

Taking k=⌊pn⌋ and l=⌊qn⌋ gives lower rates h(p)−q ln 2 and
h(q)−p ln 2 up to arbitrarily small losses. Choose
p=1/3+3d/8 and q=1/3−3d/8. The lower tangent to h with quadratic
error 5(t−1/3)²/2 in [Curvature.lean](Curvature.lean) gives the
desired sum. It also makes the first rate at least ln(3/2)+d/2,
so the product bound forces an imbalance of at least d.

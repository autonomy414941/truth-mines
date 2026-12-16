# Hedetniemi's identity for the fractional Haemers bound

Status: parked

## Target

Is the complementary fractional Haemers bound over a fixed field
of a categorical product always the smaller of the two bounds?
See [Zhu, Question 6.7](https://arxiv.org/abs/2502.16078),
[Simonyi, §3](https://arxiv.org/abs/1911.00944)
and [Csonka and Simonyi, §4.3 and Problem 5](https://arxiv.org/abs/2312.09224)
on spectral points and the Hedetniemi property.

## Central gap

Projection gives the upper bound. [Zeiss](https://arxiv.org/abs/2610.41977)
disproves the product identity for Shannon OR-capacity and for an
interpolated spectral point. The interpolation uses several different
fields and does not settle the product identity for the fractional
Haemers bound over one fixed field.

## Ruled out

- **Argument.** Taking just the overlap in a single fiber can lose
  almost all of the demand. Take m labels, each with d−1 private
  directions and one common direction. Their total span has dimension
  m(d−1)+1 < md yet every overlap with all other labels is a line.

## Construction

Lean verifies the identity for every product with a complete factor, the
family of Zeiss's Theorem 1 and spectral counterexamples. This rules
out every fixed-field fractional Haemers parameter as a witness on
all such products. More generally, projection and restriction give
equality if one factor has a clique reaching the smaller bound.

For a G representation of size (b,a), take m copies in parallel
and keep k=min(b,ma) columns per vertex, in ambient bm. Independently
change basis for each label of K_m. Tensor with the (n,d) factors
of a representation of G × K_m at that label. Concatenate over m
labels. Off-diagonal label pairs on edges vanish by the product
and equal labels by the auxiliary G representation. At a fixed
vertex the m auxiliary k-spaces can occupy disjoint blocks since
mk≤bm, making the diagonal invertible. The determinant argument
of the Mycielski proof works simultaneously over the algebraic
closure, followed by restriction of scalars. This gives
t ≤ bn/(kd), with t the bound of G. Let b/a tend to t.

## Alternative construction

Both clique numbers can be strictly below the smaller fractional
Haemers bound. To extend this approach one needs simultaneous
cross-label orthogonality also for nonadjacent pairs, while still
filling the entire auxiliary rank at any chosen vertex.

## Branch / PR

[Merged PR #637](https://github.com/tomato414941/truth-mines/pull/637),
branch `hedetniemi-haemers`. Lean theorems `complete_factor` and
`clique_threshold`. Build, compiled audit and static checks passed.

## Vertex-transitive factors

**Lean** in [Merged PR #647](https://github.com/tomato414941/truth-mines/pull/647), branch `transitive-haemers`. `transitive_product` passed the scoped build, compiled proof audit and static checks.  Let X_v,S_v be subspaces
of a common vector space with X_v ≤ S_w on edges. Write x,s,b
for dimensions of X,S and their intersection. If these three
dimensions are constant, a common generic slice of codimension b
followed by a generic projection to x+s−2b dimensions gives
a representation with demand x−b. Thus for t the bound,
(t−2)(x−b) ≤ s−x. This inequality holds in sum for vertex-transitive
graphs by taking direct sums across all automorphisms.

For a representation of G × H with demand d in dimension n, let
X be its columns, S the span of G-neighbor columns at fixed H-label,
and T the kernel of its rows. Apply the inequality first to X,S
on G, then to S,T on H. The two right sides sum to n−2d. The
two demands sum to at least d since X intersects T trivially.
This proves the exact product identity when both graphs
are vertex-transitive, without a clique assumption.

## Next

**Argument.** It would suffice to find a probability distribution
on the vertices of each graph making the expansion inequality valid
in expectation for every subspace assignment. Take their product to
telescope the two inequalities just as in the transitive case. Since
the set of vectors (t−2)(x−b)+x−s is additive under direct sums,
finite-dimensional separation from the open positive orthant makes
this equivalent to excluding a single assignment giving strict
violations at every vertex (approximate finite convex coefficients by
rationals, then clear denominators). For t≥2 replacing S by the
actual sum of neighbor spaces can only increase the violation.
Thus with f(A) the dimension of the span of all X indexed by A
and N the open neighborhood of v, one needs some vertex satisfying

    f(N) − f({v}) ≥ (t−2)(f(N∪{v}) − f(N)).

**Computation, exploratory.** I maximized the minimum violation over
all monotone submodular f with f(∅)=0 and f(V)=1. No positive
violation above 1e−8 on C5, M₂(K3), M₂(K4), M₃(K3), M₂(C5),
the wheels on C5 and C7, or the join of two C5s, using known values
of t. Sixty further random instances on 7–9 vertices used the
polymatroid lower bound for t. See the log. This is neither a proof
nor a test of every linear rank inequality.

**Argument.** A generic common slice can cut b and x,s by the same
amount at all vertices as long as it does not cut below the smallest
b. Cutting more can lose useful directions at the small-b vertices.
The dual operation by projection has the same obstruction. A positive
proof needs a way to handle nonuniform intersections and dimensions.

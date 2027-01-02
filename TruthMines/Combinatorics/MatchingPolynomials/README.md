# Weighted matching polynomials: the Heilmann–Lieb theorem

For a finite simple graph G and a finite subset S of its vertices,
`matchingsOn G S` enumerates the actual Mathlib matching subgraphs
whose vertices lie in S. The edges are unordered pairs (`Sym2 V`).
Write λₑ for edge weights and xᵥ for vertex activities. The two
standard weighted matching sums are
$$
 \widetilde M_S(x;\lambda)=
 \sum_{M\text{ matching on }S}
 \prod_{e\in E(M)}\lambda_e
 \prod_{v\in S\setminus V(M)}x_v,
 \qquad
 M_S(x;\lambda)=
 \sum_{M\text{ matching on }S}
 \prod_{e\in E(M)}\lambda_e
 \prod_{v\in V(M)}x_v.
$$
The second product in the matched-vertex normalization equivalently
weights each edge uv by λₑ xᵤ xᵥ, because each matched vertex belongs
to exactly one matched edge. This product identity is proved in
`matchingSum_eq_edgeProduct`. The definitions work over any
commutative semiring and the complex half-plane theorem assumes
nonnegative real edge weights on all ambient edges of G (whether or
not both endpoints lie in S). Restriction to a finite simple graph
is equivalent to allowing a finite loopless multigraph by summing
the weights of parallel edges; that reduction is not separately
formalized here.

## Main theorems

- `multivariate_halfPlane`: if Re xᵥ > 0 on S, then
  `complementaryMatchingSum` is nonzero, all one-vertex deletions are
  nonzero, the ratios to these deletions have positive real parts,
  and `matchingSum` is nonzero. This is the four-clause multivariate
  Heilmann–Lieb statement, not merely a real-rooted unweighted case.
- `monomer_polynomial_eval_and_imaginary_roots`: every complex root of the
  actual polynomial `monomerMatchingPolynomial` has zero real part.
  This specializes the complementary matching sum to a common
  monomer variable; its literal evaluation formula is proved.

Neither strict positivity of the edge weights nor connectedness of
the graph is assumed. The empty vertex set is allowed. The
imaginary-axis result does not claim a quantitative root band,
cluster expansion, or exponential decay of interacting correlations.

## Proof

The vertex deletion recurrence
$$
 \widetilde M_S =
 x_v\widetilde M_{S\setminus\{v\}}+
 \sum_{w\in S\setminus\{v\},\;vw\in E(G)}
 \lambda_{vw}\widetilde M_{S\setminus\{v,w\}}
$$
is proved from the matching sum itself. For the unmatched term,
restrict the same matching to the vertex-deleted graph. For each
matched edge vw, adjoining Mathlib's one-edge subgraph and deleting
both endpoint vertices are inverse operations on the actual matching
families; their weights give the second term.

Induct on S. For each v ∈ S divide by the nonzero deletion partition
function. Each remaining reciprocal deletion ratio has positive real
part, and each real edge weight is nonnegative. The resulting ratio
is strictly in the right half-plane because xᵥ is, giving
nonvanishing. The same proof with reversed signs handles the left
half-plane. The two matching normalizations are related by
$$
 M_S(x;\lambda)=\left(\prod_{v\in S}x_v\right)
   \widetilde M_S(1/x;\lambda)
$$
when none of the activities is zero. The common-monomer polynomial
therefore has no roots off the imaginary axis.

## Sources and existing formalizations

O. J. Heilmann and E. H. Lieb, *[Theory of monomer-dimer systems](https://doi.org/10.1007/BF01877590)*,
Commun. Math. Phys. **25** (1972), 190–232, Theorem 4.6 and Lemma 4.7.
The precise multivariate formulation and proof used here are in
Y.-B. Choe, J. G. Oxley, A. D. Sokal and D. G. Wagner,
*[Homogeneous multivariate polynomials with the half-plane property](https://www.math.lsu.edu/~oxley/ycjoasdw.pdf)*,
Adv. Appl. Math. **32** (2004), 88–187, Section 10.1, Theorem 10.1
and equations (10.1), (10.2), (10.5), (10.6).
The result follows their vertex deletion and reciprocal half-plane
argument, with both signs as in Remark 1 after Theorem 10.1.

Mathlib's native `SimpleGraph.Subgraph.IsMatching`, subgraph lattice,
one-edge subgraph and vertex deletion APIs are used throughout. The
pinned Mathlib and Core do not provide the weighted multivariate
matching-sum half-plane theorem. The closest checked external
formalizations are Carles Marín's
*[matching polynomial project](https://karlesmarin.github.io/formalizations/docs/Formalizations/Combinatorics/SimpleGraph/MatchingPolynomial/ForestRealRooted.html)*
and the
*[cslib-frontier Heilmann–Lieb module](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/Expander/GodsilAndStrictRamanujan/HeilmannLieb.html)*,
which establish real-rootedness of the unweighted simple-graph
matching polynomial; Marín's project also provides
[quantitative degree bounds](https://karlesmarin.github.io/formalizations/docs/Formalizations/Reusable/Combinatorics.html#Formalizations.Reusable.matchingPoly_root_bound),
while the cited cslib-frontier module proves vertex deletion interlacing.
For unit edge weights the imaginary-axis root statement corresponds to
real-rootedness of the usual signed matching polynomial by substituting
the common monomer variable ix and removing the scalar i raised to
the vertex count. These public scopes were checked, not
independently rebuilt. Our classical
weighted multivariate theorem makes no external priority or novelty
claim and uses no external source code or dependencies.

The modules are `Proof/MatchingSum.lean` (actual weighted sums and deletion
recurrence) and `Proof/HalfPlane.lean` and `Statement.lean` / `Theorem.lean` (half-plane nonvanishing and
the common monomer polynomial).

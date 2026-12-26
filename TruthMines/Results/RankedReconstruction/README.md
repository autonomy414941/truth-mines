# One-subdivision marked reconstruction

Let \(S\) and \(K\) be finite closed combinatorial \(d\)-manifolds, with
\(d\geq 3\). If the uncolored facet-ridge graph of the barycentric
subdivision \(\operatorname{sd} S\) is isomorphic to that of \(K\), then
**each** such graph isomorphism is induced by a unique simplicial
isomorphism \(\operatorname{sd} S\cong K\). In particular, a triangulated
sphere in this class cannot have a nonspherical manifold companion with
the same facet-ridge graph. This theorem uses neither orientability,
shellability, a prescribed target coloring, nor a bound on ridge-cycle
lengths.

The graph in the theorem is that of \(\operatorname{sd} S\), not \(S\).
The latter does not directly specify the identifications between ordered
flags on the two sides of an original ridge. The theorem therefore does
not prove the general Blind–Mani–Kalai conjecture for unsubdivided
simplicial spheres.

## Transport argument

A facet of \(\operatorname{sd}S\) is a maximal flag of nonempty faces.
A rank move replaces its face of one rank by the unique other choice.
At the matched target facet, name the corner omitted by this move after
the move's rank. Ridge thinness makes this a bijective chart.

1. Moves at nonconsecutive ranks give chordless squares of flags.
   The two same-rank ridges omit the same corner label, so a move fixes
   the labels at all nonconsecutive ranks. An endpoint rank then fixes
   all the other labels because only one shared corner is left.
2. Induct up from rank zero. For a move of an interior rank \(r\),
   use the alternating hexagon of ranks \(r-1,r\). It consists of
   the six maximal flags of the Boolean three-step interval.
   The already synchronized lower move and the distant-square
   transports fix every target corner outside \(r-1,r,r+1\)
   along the hexagon. Those fixed corners form a codimension-three
   face of the target, whose link is a triangulated two-sphere.
3. In that link, write the six triangles as
   \(A_i\cup\{b_i\}, A_{i+1}\cup\{b_i\}\), with
   \(A_i\) two-element sets and \(i\) modulo three. The three
   distinct \(A_i\) meet pairwise. If they had no common vertex,
   they would be the edges of a primal triangle. The three
   pair-preserving steps cross this triangle boundary and the
   other three do not. A closed dual walk on a two-sphere cannot
   cross a primal cycle an odd number of times.
4. The common label belongs to rank \(r+1\), not the omitted
   rank \(r-1\) at any lower move. Thus the two still-unknown
   shared labels both synchronize across the middle move.
   The charts now agree over every ridge. Connectivity inside
   each vertex star glues them to the unique vertex bijection.

## Exact Lean statement

`TruthMines.Results.RankedReconstruction.barycentric_reconstruction` proves
`Claim.barycentric_reconstruction` in [Statement.lean](Statement.lean) via [Solution.lean](Solution.lean) and [Main.lean](Main.lean). Original facets are finite sets of
size \(n=d+1\). The vertices of a barycentric facet are exactly the
members of its maximal flag; the source subdivision is not an arbitrary
chart assumed to have square and hexagon residues. The proof constructs
both types of residue in the actual flag model. It also constructs the
target charts and derives all their compatibility.

The finite hypotheses are: two original facets per ridge, connected
barycentric vertex stars on the source, and uniform facets, two facets
per ridge, connected vertex stars, and spherical triangle links on the
target. A spherical triangle link is specified by thin edges, connected
triangle dual graph, and Euler characteristic two. Every finite closed
combinatorial manifold has these properties: its proper face links
are spheres, and barycentric subdivision is again a combinatorial
triangulation. The identity marking of a barycentric subdivision of
the boundary of a \((d+1)\)-simplex is one instance; the hypotheses
also permit subdivisions of nonspherical manifolds such as a
triangulated closed three-torus.

The conclusion is an equivalence of the used vertex sets preserving
each marked facet, hence an isomorphism of their downward closures.
Its uniqueness is for the given graph marking, not merely up to
automorphism. All proofs are Lean 4 kernel proofs.

## Relation to prior work

- [Yang, Problem 1.1 and Theorem 1.2](https://arxiv.org/abs/2401.04220)
  treats shellable simplicial spheres via acyclic orientations and
  \(k\)-systems. The theorem here uses flag residues rather than
  shellings and permits arbitrary closed combinatorial manifold
  comparators.
- [Ceballos–Doolittle, Section 7](https://doi.org/10.1007/s00454-025-00733-6)
  asks about relaxing the hypotheses on competing triangulations.
  In this subdivision family the comparator need not belong to the
  same class.
- [Adiprasito–Lackenby–Souto–Yashfe, Proposition 42
  and proof of Lemma 48](https://arxiv.org/abs/2509.06275)
  respectively reconstruct from a colored dual graph and state that the
  dual graph of a *second* barycentric subdivision of a triangulated
  3-manifold determines the original isomorphism type. The present
  result explicitly proves lifting for *one* subdivision, in every
  \(d\geq3\), and identifies the subdivided triangulation against
  arbitrary manifold competitors. No colors are supplied.
- The Truth Mines research card already recorded a paper approach
  using automatic balance for sphere competitors and a finite switch
  lemma. Here the local two-sphere crossing argument applies without
  balance or global simple connectivity, and the full lift is formalized.

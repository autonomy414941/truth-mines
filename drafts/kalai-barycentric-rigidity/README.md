# Reconstruction when one sphere is a barycentric subdivision

Proof checkpoint. Let K and L be finite simplicial spheres of dimension
d >= 2 (or restrict K to combinatorial spheres for the standard link
formulation). Every facet-ridge graph isomorphism from sd(K) to L
extends uniquely to a simplicial isomorphism. The proof below uses
the balanced-coloring theorem of Joswig (arXiv:math/0102186; see also
the sphere-specific Theorem 4.2 in doi:10.5802/igt.13).
Novelty and machine verification are not yet established.

The dual graph of sd(K) is bipartite (balance and orientability, or
facet orientations and the parity of the rank order). Consequently L
has a bipartite dual graph and by Joswig it is balanced. Pull its
edge coloring back to the common dual graph, with each edge colored by
the changed vertex color. The standard edge coloring on sd(K) is by
the changed rank 0,...,d. At a facet F let pi_F send its incident rank
names to the corresponding pulled-back edge colors.

For nonconsecutive ranks i,j, the two missing ranks of a flag admit two
choices each independently (the top rank, when applicable, has two
because a ridge has two incident facets). Thus their incidence cycle
is a square. In a balanced complex every color occurring around a
closed walk of facets occurs at least twice: that color's vertex
changes on its edge and does not change on other colors. A square in
the common graph must therefore be alternating in two colors (it
cannot repeat a color on adjacent edges). Its opposite j-edges have
the same pulled-back color. Across every rank-i edge, pi_F therefore
fixes the rank i assignment and all rank j assignments with |i-j|>=2.
The only possible change is precomposition with the transposition
(i-1 i+1), allowed only for an interior rank i.

For each consecutive pair i,i+1 other than the top pair, its
two-missing-ranks flags form a Boolean three-step interval inside a
simplex, hence a simple six-cycle in the dual graph. The possible
permutation changes along the two edge types of this cycle are
(i-1 i+1) and (i i+2), respectively (a nonexistent boundary
transposition is disabled). They have disjoint supports, commute, and
each nontrivial transposition must occur an even number of times on
the closed walk. If the rank-i transposition occurs twice, the three
rank-(i+1) edges use both colors assigned to i-1 and i+1, with one
occurring just once. Any other enabled transposition affects only the
colors assigned to i and i+2, not those two colors. Thus the
once-occurring color cannot occur elsewhere on the walk, a
contradiction. Interchange the roles for the other transposition.
No change is possible on such a six-cycle.

Every interior rank has an adjacent partner forming a non-top pair,
so every interior-rank edge lies in one of these Boolean six-cycles.
The endpoint ranks could not change the correspondence to start with.
Dual connectivity therefore makes pi_F constant globally. After this
single color renaming the edge colorings agree. For a fixed rank, the
components after deleting that edge color are exactly the sets of
facets containing each vertex of that rank (dual connectivity of its
link). The pulled-back graph identification therefore fixes the
vertex classes and all facet incidence, which proves the claim and
uniqueness. Dimension two is also covered independently by Whitney.

The proof does not reconstruct two arbitrary simplicial spheres.
No new Draft PR. Public backup of the proof text only.

# Square expansions with an averaged tree law and one-edge profile tracking

Let G be a simple three-edge-connected cubic bipartite graph. Work with a law of a perfect matching M and a spanning tree of the quotient after contracting the complementary 2-factor. Each matching edge has marginal 1/3, and each edge's marginal of occurring in the selected tree is at most 1/9. Thus the 2-factor plus doubled tree gives an ordinary 8/9 uniform cover. The trees are sampled as part of the states; a particular contracted graph in this law need not have three edge-disjoint trees.

At an edge e=xy write its four external matching profiles (when e is absent from M) as a 2-by-2 matrix according to the choice of one other incident edge at x and one at y. Its rows and columns sum to 1/3, so it has two equal diagonal entries a and two equal off-diagonal entries b, where a+b=1/3. Call the edge centered if a=b=1/6. The square replacement's matching lift preserves all original edge status variables other than e, and gives every new square edge matching marginal 1/3: conditional choices in e-selected states allocate two perfect matching types with unconditional masses b and a, complementing the forced square edges in e-unselected states.

## Carry the old tree instead of requiring three trees in every new contraction

If a square expansion leaves the factor components unchanged, keep the old tree. If it merges two components, contract the old tree and remove any redundant edges. If it splits one component, the old tree with its edges reattached to the two new components is a two-component spanning forest. (A path between the split copies in the inherited tree would project to a nontrivial closed walk with distinct edges in an old tree.) Either of the two new square matching edges joins these split components. Choose one with probability one half in this case. Old edge tree marginals can only decrease. Each new square edge is used in the tree only if its matching type was chosen in an e-selected state and a split occurred, and then with probability one half. Hence if a,b are in [1/9,2/9], all new tree marginals are at most 1/9. This proves closure at that edge without requiring any bound on the factor contraction in each individual output state.

In particular, any set of pairwise endpoint-disjoint edges initially in this eligible interval can all be expanded in any order: the port profiles at untouched endpoints depend only on the original incident matching status variables, which are preserved even if one of their other incident edges has been redirected to a new port. The conclusion is an averaged tree law at the end, not an all-good 3-tree matching decomposition.

## Tracking a single next edge across an adjacent expansion

Suppose e=xy and the next edge f=xz are both centered in the input law. The latter becomes f' after the replacement of xy. We can preserve its centered profile while lifting e. The old root e is absent or present in M; condition throughout on f being absent in M. If e is absent, the third edge at x is present and the two choices at y (which determine the new square matching partner at the port of f') each have mass 1/6 by centering at e. Similarly the two choices at the far endpoint z each have mass 1/6 by centering at f. Let H be the 2-by-2 matrix of these fixed joint masses, in row coordinates giving the square partner and column coordinates giving the far endpoint's matching choice. Every entry is between zero and 1/6, and rows and columns have sum 1/6.

If e is present, then f is automatically absent and the two far-end choices each have mass 1/6, again by centering at f. We can assign in each far-end class the two square perfect matchings so as to contribute the complement matrix `H'_{ij}=1/6-H_{ij}`. This has the required column sums and its row sums of 1/6 are exactly the prescribed unconditional square matching type masses for a centered expansion edge. Its combined new f' profile is all 1/6. The tree argument therefore applies, in fact with new tree marginals bounded by 1/12 at this step.

Consequently an arbitrarily long simple path of originally centered edges may be expanded successively, following each surviving next edge. At each step its next-original neighbor edge has both endpoints intact up to the step and still has the original centered profile. Correct its successor as above. This is a no-buffer construction even for adjacent expansions; it tracks one successor, not multiple simultaneous branching successors.

## Seeds and finite replay

The Heawood graph has edges L_i--R_(i+d) for d=0,1,3 modulo seven. Its 24 perfect matchings can be counted exactly, giving four instances of every external profile for every edge, so all edges are centered. Its cubic bipartite girth is six and cyclic cut minimum is at least five (the latter can be checked by the small cut census), hence its complementary contractions pack three trees. Choose them uniformly to give the initial averaged tree law.

Further seeds of unbounded order result from repeated three-edge sums of such Heawood torsos. Matchings on the three seam edges use exactly one edge (parity and 3-edge coloring), so their marginals couple immediately. Complementary factors cross the seam in two edges and merge one cut cycle from each side, losing two old matched root incidences and replacing them by one matched seam edge. For a cut in the joined contraction, if both old sides are split, their old counts at least six each can lose at most two; if one side is all in the shared seam-cycle part, the one old incidence on the other side and its new seam replacement have the same crossing indicator. Thus the six-edge-connected contraction property is preserved. Original edges whose endpoints were not removed keep their local matching-variable distribution, so those originally centered remain centered. Choosing one intact centered edge per torso gives arbitrarily many disjoint expansions; choosing a surviving simple path of them permits the adjacent tracking construction.

An exact replay in Heawood starts along original path 7--0--8--1--11, expanding its first three edges while tracking the next. The centered profile counts of each newly tracked edge at the exact denominators are respectively (16,16,16,16) / 96, (256,256,256,256) / 1536, and (65536,65536,65536,65536) / 393216. The changing H matrix at the last step is not uniform, so independence would not in general suffice. This replay checks matching profile preservation independently of the analytic tree transport proof.
## Exact branching compatibility and a cube obstruction

Consider two candidate successors f and g, assumed centered before expanding e and with e centered. Conditional on the event that e is matched, let U,V be the fair signs specifying the far-end matching choices for f,g. Let Y be the fair sign selecting the new square matching. For either successor, two fixed non-e profiles form its H table as above. With consistent sign encodings, the new diagonal entry is `H_00 + (1+E[Y U])/12`, and analogously for V. Exact centering therefore requires prescribed correlations r=1-12H_00 and s=1-12H'_00.

Writing t=Pr(U=V | e matched), the requirements r,s are jointly feasible if and only if
`abs(r+s) <= 2t` and `abs(r-s) <= 2(1-t)`.
Necessity follows by splitting the two expectations into the classes U=V and U=-V. For sufficiency choose the conditional mean of Y in each class to be U times (r+s)/(2t) or (r-s)/(2(1-t)), respectively, omitting empty classes. Because U,V are both fair, U is fair inside each of these two classes, so Y is fair overall. This also supplies an exact test for eligibility rather than centering: each r may range over the interval giving a diagonal value in [1/9,2/9].

Here is a failure of two-way eligibility on a fixed cover, even with every edge initially centered. Use the 8-vertex cube with edges ordered as
`04,05,07,15,16,14,26,27,25,37,34,36`.
Take these six matchings with equal weights (edge indices are zero-based):
`[0,3,11,7], [0,4,9,8], [1,4,10,7], [1,5,9,6], [2,3,10,6], [2,5,11,8]`.
Every edge is selected in two states. For every edge the four patterns conditional on its absence have one occurrence each. Every complementary 2-factor has at most two cycles, so the uniform cover follows by three-tree packing. Expand e=04, attempting to retain both successors from f=05 and g=07. The two e-selected states have identical far-end columns at both successors, attained once per column; hence t=1. In clockwise order of the incident stubs as supplied by the edge list, f has fixed table H diag(1/6,1/6), and g has off-diagonal (1/6,1/6). Thus exact centering requires r=-1 and s=1, impossible. Even to remain in [1/9,2/9] requires r<=-1/3 and s>=1/3, incompatible with r=s. This is an obstruction to preserving this fixed law and both local profiles, not to another cover or to the graph-level 8/9 conclusion.

A positive compatibility bound: when t is in [1/3,2/3], both successors can be kept eligible. Choose each desired r or s within its eligibility interval nearest to zero: its magnitude is at most 1/3 because H_00 ranges from zero to 1/6. The two inequalities then hold. More generally for up to four successors with conditionally independent fair far-end signs, all can be made eligible from initially centered profiles. For k<=4 the fair signed-majority rule (fair tie break) achieves absolute correlation at least 3/8 with every input, for any prescribed sign vector. By taking convex combinations its attainable correlations contain the cube of radii 3/8. This covers the required correlations of magnitudes at most 1/3. These are single-step conditions with centered inputs, not self-maintaining independence or a claimed arbitrary branching recursion.
## What changes if the old law can be redesigned?

The centered law in the displayed cube is unique. There are nine perfect matchings in total. Among the profiles on edges 04, 05 and 07, six distinct cells each occur in exactly one perfect matching. Each of these matchings must therefore have probability 1/6 in any law that centers every edge, leaving zero for the other three. The cube obstruction thus cannot be removed by substituting another fully centered law.

But allowing both old and new profiles to be merely eligible does repair this example. The companion exact seven-state law with denominator nine assigns joint old/new matchings consistent with the square replacement. Every edge on each side has matching probability 1/3 and every profile cell on each side has mass at least 1/9. It gives the usual averaged-tree guarantee since every old cube factor contraction has at most two vertices and minimum cut at least four. Hence this is a problem with the overly strict centering invariant, neither a graph-level impossibility nor a counterexample to a weaker eligibility-invariant conjecture. The analogous adjustment is not known for arbitrary old graphs, or simultaneously at all future branch sites.

The centered property in fact holds on all edges of a three-sum of centered seed laws, including its new seam. Choose the unique selected seam label uniformly, using the conditional distributions from the two sides independently. An unselected seam edge has two possibilities for the selected label, each of probability 1/3. For either label, the far incidence choices on both sides are each fair by the old centered laws and are independent by construction. Each of the four final port-profile cells therefore has mass (2/3)*(1/4)=1/6. The internal profiles are unchanged because their incident seam-edge statuses are unchanged. Thus a simple original path may cross any number of seams of the centered Heawood three-sum seed, not only run inside one torso.

## A graph with no centered seed law at all

A separate ten-vertex simple cubic bipartite three-edge-connected example has no centered matching law. Its exact edge list, 13 matchings (independently regenerated), and six cells suffice for a short nonnegative contradiction. In units of 1/6 the equations force w1=1, w1+w3=1, w3+w6=1, w0+w1=1, and w0+w4=1; the last cell needs w4+w5+w6=1. The first five give w4=w6=1. In contrast the same graph has a denominator-nine uniform matching law with every profile cell of mass at least 1/9. Thus full centering may be unavailable already on the seed, independently of the cube branching issue. This fixture is evidence for studying the weaker interval law, not a proof of arbitrary eligibility. As its order is ten, every complementary factor has at most two components or at most three for the longer variants, so the corresponding capacity argument is available.

## Arbitrary eligible paths: centered profiles are unnecessary

Fix a common threshold h in [1/9,1/6]. Suppose the four profile cells at e=xy and f=xz are all at least h. In the joint event e,f absent, x matches its third edge. Form H with rows indexed by the new square partner of the f port (equivalently the two selected edge choices at y), columns by the far matching choice at z. Its row sums are the two cells in one row of the old e-profile, and its column sums are the two cells in one row of the old f-profile. Thus all are in [h,1/3-h]. The mapping from the square types in the e-present case onto these two partners is bijective. For each partner, exactly one of the e-absent choices at x (f absent or f present) and one particular choice at y forces the corresponding square edge; the other square edge of that same matching type has the same forced mass, since the e-profile has equal opposite entries. The total additional mass of e-present states allocated to that type must therefore be 1/3 minus its H row sum. The e-present mass in each far class is likewise 1/3 minus the corresponding H column sum.

Set L_ij=max(H_ij,h). Each row and column of L has sum <=1/3: when both entries below h the sum is 2h; when exactly one is below h the sum is at most (1/3-h)+h; when neither is below h the sum is unchanged. The residual row and column targets 1/3-L(row/column) are nonnegative and have a common total. Fill them by any complete bipartite transportation (product divided by this total if positive, zero otherwise), producing T with both margins 1/3 and all cells >=h. Allocate the e-present states to types via T-H separately within each far class. This preserves the uniform matching marginals and gives f' profile T. By the averaged-tree proof the new square-edge tree use is at most (1/3-h)/2 <=1/9. Cases of null far classes are immaterial (in fact the e-present mass is >=h). No restriction on how H depends on the old tree is needed.

Iterate on an initially h-eligible simple path; each next untouched edge retains its profile up to the point where it becomes the designated successor, even when remote incidences have been redirected. This closes the unbuffered path construction starting from noncentered eligible laws, uniformly for real weights and arbitrary path length. It does not show that an arbitrary seed admits an eligible law, or that several successors can be kept eligible at the same time.

## Exact eligibility for two successors with an arbitrary input law

Choose the new matching type whose prescribed mass is k. In the e-present
subpopulation write J_ij for the joint masses of the two far labels U=i,V=j,
with sum m=1/3; do not normalize. Let u be the mass assigned this type in U=1,
and v the mass assigned it in V=1. For a designated successor regard its
U=1 column and the designated type row as index 1. The desired diagonal
cell T_11 is H_11+u. Since both new margins equal m, eligibility and
domination of the fixed table are exactly the interval
  max(h,H_11,H_00)-H_11 <= u <= m-max(h,H_01,H_10)-H_11.
Use the analogous interval for v, allowing the row order for each successor
to differ initially but relabeling it to refer to the same square type.
The use of the endpoint-specific h is allowed. Intersect each interval with
its ordinary capacity limits (for example max(0,k-J_00-J_01) <= u <=
min(k,J_10+J_11)) to give [uL,uU], [vL,vU].

For any u in that row-capacity range the allowed v interval is
  max(0,u-J_10)+max(0,k-u-J_00)
  <= v <=
  min(u,J_11)+min(k-u,J_01).
Indeed the allocated mass in each U row can be split arbitrarily over its
two cells up to those capacities; add the independent projected intervals.
Consequently, assuming both initial intervals nonempty, joint extension
exists exactly when
  vU >= max(0,k-J_10-J_00),
  vL <= min(k,J_11+J_01),
  max(uL,k-J_00-vU,vL-J_01) <= min(uU,vU+J_10,k+J_11-vL).
The last conditions follow by expanding each sum of two extrema into four
affine extrema and intersecting in u. Conversely, pick any u in the
intersection, any v in the two overlapping intervals, and split v between
the U rows within the projected ranges. Dividing each assigned cell mass
by its input J mass gives the conditional type policy, ignoring zero-mass
cells. Old tree couplings can be retained; if h at the expanded edge is
at least 1/9 the preceding tree estimate applies. These tests are exact for
the fixed incoming matching law at a binary branch (including biased and
zero cells). They do not imply that the tests always pass or are preserved
at the next branch. The cube obstruction for a fixed centered law remains.

## Three-sum closure for eligible, cap-avoiding averaged-tree laws

Let each torso be cubic bipartite with a uniform 1/3 matching law and associated
contraction spanning trees having edge marginals <=1/9. Mark distinct mutually
nonadjacent cap vertices, and require the trees to avoid edges incident to
all marked caps; matching and factor edges incident to caps are not forbidden.
Consider any finite assembly tree with one distinct cap per incident assembly
edge. At each three-sum identify corresponding exterior labels, orient
bipartitions compatibly, delete both caps, and match the three exterior ports.
Assume every local cap-incident edge has its four matching-profile cells >=h,
where 1/9<=h<=1/6. Interior edges are not required to be eligible.

Root the assembly tree, draw the root torso law, and draw each child from its
own matching/tree law conditioned on the selected label at the parent's seam.
The selected label is uniform on three labels. Every torso law therefore has
its original marginal, and the adjacent paired torso draws are independent
conditional on the selected seam label. Every surviving old matching status
is preserved, and each new seam edge is in the matching with probability 1/3.
In the two cases when a particular seam edge is absent, the far-end external
choice on each side is Bernoulli with parameters p and 1-p on one side, q and
1-q on the other, after fixing a physical order of the two choices. This
complementarity follows from the equal opposite cells of the old cap-edge
profile; p,q lie in [3h,1-3h]. Each of the new seam profile's four masses is
one third of either pq+(1-p)(1-q) or p(1-q)+(1-p)q. The minimum over the
rectangle is at a corner and equals 2(3h)(1-3h)/3 >= h. Non-seam profiles
are unchanged because the status on each redirected cap edge is preserved.

Removing each cap opens the one cycle of its complementary factor at that
cap; gluing joins two cycles into one. This description can be iterated along
the assembly tree, even if several caps originally share a factor cycle:
each operation merges two previously disjoint assembled sides. In the
contraction, identify the two corresponding quotient vertices. Because the
local trees avoid every removed cap edge, the union consists exactly of trees
joined at one vertex at each assembly operation and is a spanning tree.
New seam edges are not used by this tree, and old tree marginals are unchanged.
Thus the output is an ordinary 8/9 cover with eligible new seams, into which
the path theorem can expand. The argument also allows keeping unused marked
caps for future joins.

One sufficient source of cap-avoiding laws is a uniform matching mixture with
all complementary contractions 6-edge-connected and at most three marked
caps per torso. In each draw, at most three selected cap edges disappear
from the contraction (discard loops before counting). A k>=2-part partition
had at least 3k crossing edges by summing cut sizes and dividing by two.
After deletion it still has at least 3(k-1). Nash-Williams--Tutte gives three
edge-disjoint spanning trees, or use the empty tree for the singleton
contraction. Choose uniformly: each non-cap edge is selected by the tree
with unconditional probability <=(1/3)/3. This certification step is not
needed for already cap-avoiding laws. In particular one can first square-expand
unmarked edges while carrying cap avoidance, then join, or join first and
expand eligible seams. This does not provide a cap-avoiding law for all
cubic bipartite torsos or solve the arbitrary coarse core.

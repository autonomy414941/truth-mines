# Fresh cube four-sum: exact canonical budget threshold

Use the [cap-avoiding tree lift](fresh-four-sum-qsplit.md) on a cubic
bipartite three-edge-connected parent A having a uniform 1/3 matching and
coupled averaged contraction-tree law. For a double split the inherited
old tree becomes a two-component forest (one component per split copy);
the cube repair connects them using fresh edges only. At a chosen cap, let a be the
mass of each of the two nonempty masks aligning the opposite-color
open path pairing of the cube; call these masks A1,A2. The other two
masks B1,B2 each have mass 1/3-a. Let p be the old topological
empty-mask mass with the cube's opposite-color open path pairing.
The empty mask has total mass m=1/3.

Enumerate the nine cube perfect matchings, with the edge order
01,02,04,13,15,23,26,37,45,46,57,67. The center is 01 and the four
ports are 02,04,13,15. The following table lists matching indices
starting at zero and the edges that can be used by a fresh-only tree
repair or by a fresh cap-avoiding tree. The neutral row's candidates
are for its ordinary fresh tree.
    matching      mask   kind                     possible fresh edges
    0 5 8 11      empty  neutral                   5,8,11
    0 5 9 10      empty  split against old type p   9,10
    0 6 7 8       empty  split against old type p   6,7
    1 3 8 11      A1     Hamilton factor           none
    1 3 9 10      A1     two factor cycles          9,10
    1 4 7 9       B1     Hamilton factor           none
    2 3 6 10      B2     Hamilton factor           none
    2 4 5 11      A2     Hamilton factor           none
    2 4 6 7       A2     two factor cycles          6,7

If r,s are the masses of the two nonempty two-cycle rows, the uniform
old marginal constraints on cube edges force the two opposite-path
empty rows to have masses u=a-r and v=a-s, respectively. For example,
edge 9 receives u+r+(m-a)=m. The neutral empty mass is
n=m-2a+r+s. Conversely these formulas, the fixed mask totals and
nonnegativity suffice for all twelve cube marginals (check the
listed nine states).

For the canonical lift, all additional repair edges must be from the
fresh side, the tree avoids removed fresh cap edges in these states,
and the parent forest is inherited. Each of the two nonempty two-cycle
rows needs one edge of its indicated pair. Each double split needs an
edge of its indicated pair. Neutral empty states use one of the three
neutral candidates; all other states need no fresh edge. The fresh
double split mass is at least max(0,p+u+v-m). Therefore the total
expected use of the four non-neutral candidate edges is at least
r+s+max(0,p+2a-r-s-m) >= p+2a-m. Their total budget is 4/9. This
proves necessity of p+2a<=7/9 for this restricted lift only.

For sufficiency choose r=s=max(0,a-m/2), so u=v=min(a,m/2).
Couple the old p states to neutral empty first and distribute remaining
forced overlap D=max(0,p+u+v-m) equally between the two opposite-path
rows. This is feasible: the allowed totals of the two rows are equal,
D<=u+v, and other old states have enough mass to fill the residual
empty table. Sample uniformly from each required fresh candidate pair.
Each non-neutral candidate then has total rate (r+D/2)/2, at most
1/9 because r+s+D=max(r+s,p+2a-m)<=4/9 (indeed r+s<=m).
Each neutral candidate's rate n/3 is <=1/9 and their edges are
disjoint from the first pairs. All inherited parent-edge rates and
the new seam rates obey the usual one-sided budgets. Empty cases with
a neutral old side are covered by the ordinary connectivity argument.

Hence any fixed cube wiring works when the parent's cap profile is
eligible: a<=2/9 and p<=1/3. If wiring is freely chosen, the two
parity-respecting alternatives can match either parent opposite-path
type to the cube's only opposite-path type. The corresponding values
of p+2a sum to at most m+2m=1. At least one is <=1/2, automatically
meeting the threshold. This yields repeatable cube attachments with
free wiring on arbitrary old averaged trees; it does not show every
fixed wiring works without eligibility or redesign of the parent law.

## Internal eligibility and arbitrary specified assembly trees

The cube-minus-cap fragment contains the cycle 2-3-7-5-4-6-2,
so a cut splitting that fragment has >=2 internal edges. Any cut
splitting the old fragment has >=1 internal edge by its old
three-edge-connectivity and cap restoration (a component disconnected
from the remaining fragment would require at least three exterior
ports, and two such components would need six). If only one side
splits, putting both corresponding deleted caps on the side of the
other fragment maps to a cut of its old torso. If neither splits
there are four seam edges crossing. Hence the joined graph is
three-edge-connected; this justifies iteration for the cube even
though its torso is not cyclically five-edge-connected.

Let the old cap's four profile cells be at least h in [1/9,1/6].
Then a and m-a are in [h,m-h]. In the cube law above, the seven
internal edges' two distinct profile entries, up to exchange, are
    edges 5,8,11: a and m-a;
    edges 6,7: u and m-u;
    edges 9,10: v and m-v.
Here u=a-r, v=a-s in the previous section. These associations follow by checking each edge's four port-pair cells. The variable governing an edge's profile need not name the same candidate pair in which the edge is used as a connector. The affected endpoint edges
to caps are replaced by seam edges with identical matching
indicators. Thus this is also the exact profile on each surviving
internal edge after gluing. Our chosen u=v=min(a,m/2) belongs to
[h,m-h], so all seven remain h-eligible.

The budget theorem applies for every specified compatible wiring,
because p+2a<=m+2(m-h)<=7/9. Iterating is now automatic for a prescribed
finite rooted tree of cube torsos with vertex-disjoint cap edges in
each torso: the initial cap(s) on the initial graph are eligible, all
other child caps are surviving internal cube edges, and an earlier
sibling attachment does not change the matching profiles of subsequent
caps whose endpoints remain. The stronger condition of vertex-disjoint
caps is for transparent indexing; no eligibility claim is made about
new seam edges or future caps with overlapping endpoints. This yields
an unbounded mixed family under fixed arbitrary seam wirings, not
simply a choice-of-wiring extension.

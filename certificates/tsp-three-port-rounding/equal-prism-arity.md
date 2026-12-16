# Universal connected lifting for equal prisms of arity k>=4

Replace a compressed prescribed unit by k prescribed pairs
(A_i,B_i). Put residual weight 1/k on every edge of each complete
column and attach the compressed endpoints' exterior incidences
to the new slots in groups of mass 1/k each. If necessary, split
an incidence into labeled fractional parts and assign each
traversal proportionally and independently. This preserves the
original exterior joint law before refinement and the expected
loads of its parts. The new point satisfies degree one. A cut
that includes a nonempty proper subset of r new pairs has
exterior mass t=2r/k and internal cut capacity c=2r(k-r)/k.
It follows that c>=max(t,2-t). With R the selected outside
pairs, X_R and Y_R the attachment masses into R from the
selected and excluded new slots, and C the exterior crossing
mass, the cut is c+t-X_R+Y_R+C. For empty R this is at
least c+t>=2; otherwise the contracted cut gives
X_R+Y_R+C>=2 and X_R<=t, yielding c+2-t>=2.
Cuts containing all or none of the new pairs are inherited.

**Theorem.** For every k>=4, every robust law of the contraction
admits a robust connected-interior lift, preserving exterior
multiplicities and even-port modes. In particular the operation
can be iterated at arbitrary child pairs.

## Projected complete graph

Collapse each prescribed pair to a vertex. Each projected edge
has budget 8/(3k), and the required odd set U comprises those
pairs whose two exterior parity bits disagree. Its size ell
is even. For ell=0, a uniform Hamilton cycle meets the budget
since 2/(k-1)<=8/(3k).

For ell>0, give each outside-U vertex degree two, a uniformly
chosen (ell-2)/2 members of U degree three, and the remaining
members degree one. Use a uniform labeled tree conditional
on that degree sequence. For a fixed degree vector d, edge ij
has probability (d_i+d_j-2)/(k-2): contract an included edge
in the Pruefer tree count and distribute its neighbors between
i and j with the prescribed degrees. This formula also gives
zero for two leaves. The mean U degree is 2-2/ell, so every
edge probability is at most 2/(k-2)<=8/(3k) for k>=8.
For k=4 through 7, this works for ell>=4 except (6,4) and (7,4).

For the remaining small cases, average every motif under
all permutations preserving U, so class totals control
each edge (the classes are UU, U outside-U, outside-U
outside-U). For ell=2 at k=4,5,6,7, use the Hamilton path
between the two odds, except with respective probabilities
1/3,2/5,1/3,4/21. In the alternative, delete one edge between
consecutive even vertices c,d of the path and add ab, ac, bd,
where a,b are the odd endpoints and c lies on the a side
of the deletion. The graph stays connected and keeps the
same odd set. Its class totals change by (+1,+2,-1) from
the original (0,2,k-3), meeting all class caps under the mixture.
For (6,4), subdivide a star on the odd vertices with the two
even vertices on separate star edges with probability 2/3,
or on a common edge with probability 1/3. For (7,4), put
the three even vertices on two star edges in amounts two
and one. The class totals of these laws are
(4/3,10/3,1/3) and (1,4,1), respectively, within the caps.
The companion program audits every small motif exactly.

## Restoring the two columns and the prescribed units

Conditional on any exterior state and a sampled projected graph,
put a chosen subset of the projected edge copies into the A
column and the remainder into the B column. Any even odd set
can be realized by such a subset (use a tree T-join).
Thus one can prescribe any parity pattern of the k units
whose total parity equals the compressed unit multiplicity s.
Choose all units odd if k and s have the same parity.
Otherwise make exactly one unit even, choosing it at a
disagreed pair when some pair disagrees. Use a realizing
column assignment or its column complement with equal
probability. This gives each actual horizontal edge half
of the projected expectation, hence at most 4/(3k).
At every disagreed pair i the flip contributes exactly
delta_i/2 to its even probability. No even state at
other pairs is forced except when k and s have opposite
parities and there are no disagreements.

Every exterior bit has probability at most 4/(3k) of being
odd, so delta_i/2<=4/(3k)<=1/3. Their sum is at most 4/3.
For odd k>=5 the exceptional synchronized states have even
s and probability at most 1/3, leaving enough total slack
because the k unit-even budgets sum to k/3. For even k
the exceptional synchronized states have odd s and contribute
at least two odd exterior bits. The expected total odd bits
is at most 8/3, hence the sum of baseline even masses plus
exceptional state probability is at most 4/3<=k/3.
Distribute the exceptional even unit among pairs using that
remaining slack. Every unit is used once at odd parity and
twice at even parity; projected connectivity therefore
implies connected interior support, which preserves the
external state's connectivity and all node parities.

Each new slot has one former exterior group and k-1 new
horizontal incidences of weight 1/k. Thus any child admits
the next equal refinement without a new law-selection condition.
This is a proof for a family of admissible residual points,
not a claim that all prism supports yield LP extreme points.

## A weighted complete-column family

The two columns may instead have the same real edge weights w_ij.
Let gamma_i=1-sum_j w_ij be the exterior group mass at each
copy of i, with sum gamma_i=1 and 0<=gamma_i<=1/4. It suffices
that every horizontal w_ij is at least b_k, where

    b_4=1/4, b_5=3/16, b_6=9/56, b_7=3/22,
    b_k=3/(4(k-2)) for k>=8.

For k>=8 the preceding uniform-degree-tree law and Hamilton
cycle law both have loads at most 2/(k-2)=(8/3)b_k.
For k=5,6,7 keep all the small motifs, but mix the exceptional
two-odd path replacement with probability 1/2,3/7,4/11,
respectively. Direct class totals are at most (8/3)b_k per
edge, including the other small motifs and the Hamilton cycle.
The companion exact check audits these tighter bounds.
After a fair column complement, each individual edge
has load at most (4/3)b_k <= (4/3)w_ij.
The exterior bit total is still at most 8/3, and now
delta_i/2 <= (4/3)gamma_i <= 1/3. The same even-unit argument
applies without change.

Feasibility follows from the same cut calculation with
t=2 times the sum of the gamma_i over the selected pairs
and c=2 w(delta S). For a singleton or its complement,
w(delta S)=1-gamma_i reaches max(gamma_i,1-gamma_i).
For a nontrivial cut with at least two pairs on each side,
w(delta S)>=2(k-2)b_k>=1, more than enough.
Thus actual nonuniform horizontal weights are allowed whenever
b_k<1/k. The weighted theorem still requires equal columns.

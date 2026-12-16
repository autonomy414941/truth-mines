# Quarter-mass depth filter with free orders (1,6,35)

This is a modified arithmetic input for the main candidate's
geometric reduction, not a new assertion that every finite
depth pattern lifts. It replaces (1,12,144) by (1,6,35).
Common positive integral multiples give the same comparisons
and residue-mass conclusion. The prime is still \(p=7\) or \(31\).
The extra-auxiliary exclusion below is genuinely needed: the
old independent-linear-coefficients argument fails at these
smaller orders.

## Ordinary-only cycles

Use the proof in corrected-proof.tex, with a sharper final
distance-cap inequality. A simple cycle has equally many
plus/minus ordinary edges and equally many plus/minus auxiliary
edges, from its primary weight sum (ordinary \(2g\),
auxiliary \(-g\); \(g>0\)). Let \(O_i\) be signed ordinary
incidence counts at free labels 4,5,6. If there are no free
auxiliary labels on the cycle, its secondary mass equality is
\[
 O_4+6O_5+35O_6=0,\qquad |O_i|\le5.
\]
If \(O_6=0\), all counts vanish. Otherwise the unique signed
possibility is \((5,5,-1)\) or its negative. This would use all
five edges at both 4 and 5 with one sign, nine distinct edges
of the same sign, while a balanced subset of the 15 ordinary
edges has at most seven of either sign. Thus all counts vanish.

In an ordinary-only cycle, take a largest free label \(j\)
and two incident edges \(jh,jk\) carrying opposite signs and
consecutive in the list of edges at \(j\). The path between
them omits \(j\) and yields
\(\Delta=|B_{jh}-B_{jk}|\le 8S\), where \(S\) is the sum of
all lower free orders. Relabel \(h,k\) if needed so
\(B_{jh}\le B_{jk}\). Ultrametricity and the two exact selected
sums give
\[
 A_{hk}+B_{hk}\ge 2\gamma+2d_j+
                      \min(2d_h,2d_k-\Delta).
\]
Since \(d_j>\max(d_h,d_k)\), the distance cap on \(hk\)
would require \(\Delta\ge2(d_j-d_h)\). This is inconsistent
with \(d_j>4S+\max_{i<j}d_i\). The required strict inequalities
are \(1>0\), \(6>5\), and \(35>4(1+6)+6=34\).
So there is no ordinary-only cycle containing a free label.
Ordinary-only all-fixed parallel edges still force the fixed
triangle exactly as in the main proof.

## Free auxiliary edges: exact site exclusion

Any selected auxiliary edge has a simple depth cycle (the site
balance makes a bridge impossible). For such a cycle put
\[
 k_i=2O_i-\varepsilon_{0i},\qquad
 |k_i|\le11,\qquad  k_4+6k_5+35k_6=0,
\]
where an absent auxiliary edge has \(\varepsilon_{0i}=0\).
Its indicator is exactly the parity of \(k_i\). For the search
it suffices to consider every nonzero vector in this box
having an odd entry; no assertion is made that all are
realizable by signed edge sets. There are twelve such vectors.

Start each cycle at its least free auxiliary label, with the
first traversal from the left to right vertex, so its first
sign is positive; both possible directions at it are covered by
viewing the depth graph as undirected before choosing the
starting traversal. Subtract a common depth shift to make the
first left coordinate zero, and shift the right coordinate
oppositely. Each next pair of depths is prescribed by the
edge's exact sum
\[
  A+B=2\gamma+2(d_i+d_j)\quad (i,j>0),\qquad
  A+B=-\gamma-d_j\quad(i=0).
\]
A repeated full vertex is not allowed, except return to the
initial left vertex on the closing edge. There are at most 20
edges in a simple even cycle, since there are 21 possible
labelled edges. The two coordinate depth systems must satisfy
max-min closure and the ordinary cap for every ordinary pair.
This allows extra cycles that do not satisfy the rest of the
force equations, as intended.

For each remaining closed cycle, pick an endpoint \(i\) of one
of its edges at a vertex depth \(L\). A necessary condition for
its site balance is another selected edge incident to the same
depth vertex, with some endpoint \(k\) in the same site:
\(v(z_i-z_k)>L\) (or the corresponding w condition). This
possible edge need not be among the edges already on the
cycle. Try all allowed labelled edges and both endpoints;
its other depth is prescribed by its edge sum. Check both
coordinate closures, all prescribed exact depths, and all
ordinary caps after adding the strict difference constraint.
One impossible-to-partner endpoint suffices to reject the
original cycle. Every one of the 384 closed cycles that clear
closure and cap has such an endpoint. The search never claims
that a closed cycle not ruled out by this test is a solution.

The C++ program quarter-free-aux-general.cpp uses incremental
exact closure and a necessary signed incidence pruning; the
independent verify-quarter-1-6-35.py rebuilds max-min closure
by descending-level set union and emits an explicit failed
site for each closed cycle. Both reject all 384. In the
two engines full depths are encoded as
\(10^6\ell+2b\) for \(\ell\gamma+b\), with a separate odd
bit for a strict bound. The mass-order refinements of any
cycle prefix are bounded by the sum of absolute secondary
edge weights, which is less than \(21\cdot4(35+6)=3444\);
all compared depth sums fit well within the primary
gap. For caps add the two *even parts*, and reject equality
if either lower bound is strict. The ceiling is on **ordinary**
pair depth sums: no false upper cap is imposed on auxiliary
pairs.

This restores the statement that at most the first three fixed
auxiliary labels may be selected. The existing mixed tree
reduction now applies, including the active-row/column geometric
bound and the prime-field square comparison. The rerun with
\(d=(0,0,0,1,6,35)\) gives the original mixed counts:
\((690,180,24)\) for two auxiliary labels, with orientation
always \(+,+\), and \((837,168,0)\) for three auxiliary labels.
The independent Python tree checker uses its original separate
closure and endpoint-set partitions. Nothing requires all
ordinary secondary coefficient relations to be absent in the
mixed tree case once free auxiliary edges are excluded and
ordinary-only free cycles have been dealt with.

## First failure when relaxing this particular certificate

The ordinary ultrametric proof above has a strict gap at
\(d_6=35\); at 34 one comparison can tie and is not excluded by
that inequality. This is a proof boundary, not a counterexample.
Nor is passing the augmented sieve monotone in the third order:
at (1,6,37) or (1,6,42) there are free-auxiliary cycles with
compatible depth/closure and site degree conditions, so that
local test does not certify those profiles. Their residues,
global edge balances, and realizability are not established.
The coarse old signed-subset screen already allows a coefficient
relation \((-6,1,0)\) at the new \(d_5=6\), and cannot replace
the additional site check even at \(d_6=78\).

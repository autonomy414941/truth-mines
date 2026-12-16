# Nine-slot extension and a minimal nine-state boundary law

Use the same three-port local cut rule, with six internal slots covered
by a prescribed matching of three unit edges and residual y of degree
one at every slot.

## Unit contraction

If y has a unit edge, its two endpoints have no other positive residual
neighbors. It cannot join two ports: that would isolate the two-port
cut. If it joins two internal slots, it joins different prescribed
pairs and hence makes a three-edge unit chain between the two opposite
terminals. Contract that chain into one prescribed unit edge, removing
two slots. The original four chain vertices have no ports; their
cut has capacity 2-2y(ab) where a,b are the two surviving terminals.
The lower bound 2 forces y(ab)=0, so the new prescribed edge never
duplicates a positive residual edge. If it joins a port and an internal slot, move the port to
the internal slot's prescribed partner, removing the original port and
the saturated internal slot. This last chain can be traversed once in
the mode in which the moved port is odd, and twice in its even mode.

Reduced cut feasibility holds because every cut lifts, putting the
deleted chain vertices on a corresponding endpoint's side, so that the
capacity and separated port labels agree. The seven-slot full theorem
then lifts in the internal-chain case by its robustness under arbitrary
prescribed unit subdivisions. In the port relocation case, the added
chain preserves connectivity and transfers parity, with expected
multiplicity 4/3. Both extensions allow arbitrary subdivisions of the
original prescribed unit edges. For larger slots, the same reduction
applies subject to solving the smaller residual block.

## A unit-free denominator-six extreme

On ports 0,1,2 and prescribed matching 34,56,78, the residual positive
coordinates below are shown in sixths:

    06:1, 07:5, 14:2, 15:4, 24:2, 28:4, 36:4, 38:2, 45:2, 67:1.

The degree and tight cut rows have rank 10 on these ten coordinates,
so the point is extreme in the full local cut-restricted polytope.
All 510 proper subset cuts were verified exactly. An explicit nine-state
certificate is replayed by verify_three_port_nine_sixth.py. There are
eight distinct states, with one repeated; all three chosen even-port
classes have three states counting multiplicity, and prescribed unit
edges meet the robust budget after replacing each even state on them
by two copies.

This cannot be certified by the seven-slot style of one equally
weighted state per even port. More generally consider k equally weighted
states for each even port. At a port, connectedness forces degree at
least one in the 2k odd states and at least two in the k even states.
The total is therefore at least 4k. The aggregate coordinate bounds
sum to exactly 4k at the port, so every incident marginal must be
saturated, including edge 06. Its aggregate is 4k/6, an integer
only when 3 divides k. Thus nine states are necessary and sufficient
in the equally weighted convention. This is an obstruction to short
boundary certificates, not to general probability laws or to 4/3.

The candidate came from exploratory randomized LP optimization; the
integer certificate came from finite state MILP. Neither discovery
solver is needed to verify the result. No claim on all unit-free
nine-slot points is made.

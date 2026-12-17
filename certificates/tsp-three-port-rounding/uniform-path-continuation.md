# Local factor continuation with a mixed closing bundle

In a cycle quotient, suppose each bundle except one is a single
alternating template of winding k in {1,2,3}. Its k distinct marks
on each side have deficit 1/(2k), and its 2k seams each have
weight 1/(2k). The factor's two sets of marks are disjoint.
Marks may be adjacent (add and later contract a compulsory
zero-length gap); all other unmarked path lengths are arbitrary.
At the remaining bundle use a short mark on each side and the
complete bipartite 2x2 seam matrix of weights 1/4. Then x admits
a coordinatewise 4/3 Eulerian law, with no restriction on
adjacency among winding-two and winding-three bundles.

Open the factor ring at the mixed bundle and use two common modes
for the entire resulting chain. With probability 2/3, each
bundle provides a uniformly distributed singleton seam label;
with probability 1/3 each bundle provides a uniformly distributed
two-element subset of distinct labels. For the two missing
boundary interfaces the labels are the two respective ports.
For each factor an exact local law on its simple cycle realizes
both prescribed subset marginals and the required internal
endpoint parities, stays connected, and uses every edge at most
4x/3 in expectation. Its identity is just a cyclic binary word
of its marked edges specifying the two bundles, up to reflection,
rotation, and swapping side names. The verified table covers all
10 words for the six unordered pairs of winding counts; endpoint
orientations within marks are immaterial under uniform subset
marginals. All unmarked gaps are compulsory and thus may be
expanded at the assigned multiplicity.

Condition on the common mode and glue the local laws successively
along the open chain, each time conditioning the next factor on the
subset already selected. The uniform subset marginals agree upon
every prescribed seam matching. Each factor retains its entire
unconditional average law, not just selected-edge moments.
Every conditioned factor is internally connected and every internal
bundle is nonempty. On a bundle of winding k the per-edge
expected use is (2/3)/(2k)+(1/3)*2/(2k)=(4/3)/(2k).

In the singleton mode the two terminal port labels have a joint
2x2 probability matrix P, each row and column summing to 1/2.
Use the uniquely labeled seam between those two terminals.
In the two-label mode all four terminals are present. Select a
perfect matching with matrix of marginal probabilities Q=1-2P,
where 1 denotes the all-ones matrix. It is nonnegative
doubly stochastic, so has such a matching decomposition. All
parities close and connectivity remains. Each closing seam has
expected multiplicity (2/3)P_ij+(1/3)Q_ij=1/3=(4/3)x_ij.
If the closing seam instead has any nonnegative 2x2 matrix Y
with row and column sums 1/2, the identical proof works whenever
P<=2Y entrywise, taking Q=4Y-2P. In particular, an independent
singleton step would make P uniform (one quarter per entry) and
allow every such Y with entries at least one eighth. That step
has been feasible for some, not all, local words.

The closing-cut support permits both matchings and prices them
through the actual endpoint correlation, not by assuming it is
a product. The argument does not yet handle arbitrary last-bundle
weights, repeated local marks, or quotient branching.

## Repeated marks and winding four

The exact local table extends to all 388 cyclic words with
winding at most four on each side, including repeated marks.
A mark is represented by counts (a,b) between zero and two
for its visits from the left and right bundles (not both
zero); its deficit is a/(2k)+b/(2l). Distinct seam labels
may now share one physical vertex. For a sampled label subset
the terminal parity is the symmetric difference of all its
endpoint occurrences, not the set of occupied ports.
Uniform marginals on labels still match across each bundle.
The verifier independently regenerates all cyclic count words,
checks the full mode marginals and all coordinate budgets,
and checks that omitted edges are even, marked, and at most
one per local state. The mixed closing proof is unchanged,
since its two boundary labels still represent the endpoints
of one marked edge.

## Closing at a simple factor instead

No mixed bundle is needed if some factor has two simple
bundles incident to distinct marks. Remove this factor from
the chain, leaving its two simple port pairs as exposed
boundary labels at the respective ends; the actual matching
seams transfer these labels to the removed factor. The
chain law continues to apply at all remaining factors.

In singleton mode, use the selected seams and complete the
removed factor between their two endpoints. If the endpoints
are on the same high path, make that path even and use the
opposite arc once (both marks are used). If on different
paths, choose one of the two arcs fairly to be even and
omit its marked edge. In the same-path case, each high path
is the even path with probability half conditional on that
case, because both terminal labels have uniform marginals.
In the different-path case the orientation is fair. Thus
singleton-mode average multiplicity is at most 3/2 on
every high edge and one on every mark. Within singleton
mode the completion is connected.

In two-label mode, take both actual matching seams and
both high paths, and no mark. The two high paths may be
separate locally, but both attach to the outside chain,
which is internally connected in every state. The full
multigraph is consequently connected Eulerian. Multiplying
by the mode probabilities gives high use at most 4/3 and
mark use at most 2/3. No assumption of independence of the
two terminal singleton labels is needed.

## A limitation of absorbing arbitrary joint correlations

For a grouped factor of winding two on both sides (mark word
RRLL), impose a singleton permutation coupling between the
four labels of each side, pairing corresponding ranks. Require
only uniform pair marginals in double mode. Even with up to two
local components in that mode, each required to meet the outside
chain, the coordinate ratio is at least 13/9 in the
compulsory-unmarked-path model. The supplied independent
dual checker enumerates all 306 normalized states.

For the alternating word RLRL the 24 singleton permutations
do admit full connected completions if only DOUBLE-MODE
MARGINALS are prescribed. This, by itself, cannot close an
arbitrary chain: its joint pair law is already fixed by
the chain. Indeed with the rank identity singleton
permutation and the double-mode permutation
(0,1,4,3,5,2) on lexicographically ordered two-element
subsets (zero-based), the lower bound is 25/18, again
allowing two components meeting the chain and forcing
all unmarked paths. The exact dual checker covers all 71
states. Neither obstruction concerns the general metric gap
or laws that may omit unmarked path edges.

## Closing by destroying both correlations inside the chain

A stronger local table lists 45 verified types of winding at
most three whose left/right subset marginals are a PRODUCT
conditional on each of the two modes. A ring containing any
two such factors can be closed with no mixed closing bundle
or simple-factor requirement. Remove one of the two product
factors, retain the other as a reset step, and sample the
open-chain local laws as above. In each common mode the
reset's output is independent of its input and is uniform;
therefore both endpoint subsets of the entire open chain
are independent and have the prescribed uniform marginals.
The removed factor can then be sampled conditional on this
product input. This recovers its exact prescribed average
law, and all factors and seams connect. The other factors
can be any of the 388 verified winding-at-most-four types.
No assertion that the 45 listed types are all feasible
product types is needed.

This addresses the joint-mode closure obstruction by
constructing appropriate correlations in the chain, rather
than requiring one factor to absorb arbitrary correlations.

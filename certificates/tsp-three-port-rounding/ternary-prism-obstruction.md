# A connected-interior obstruction for a ternary refinement

Replace a contracted unit pair by three prescribed pairs
(A_i,B_i), i=0,1,2. Put residual weights 1/3 on each edge of
the A triangle and likewise the B triangle. Partition each
side's exterior mass into three groups of mass 1/3, attached
to the three new slots. The result has residual degree one.
A union cut containing all or none of the three new pairs
inherits the contracted cut. Otherwise the selected pairs
have exterior mass t in {2/3,4/3} and internal cut capacity
c=4/3. With R the outside selected pairs, X_R and Y_R the
masses from included and excluded new slots into R, and C
the cut capacity wholly outside, the expanded cut has
capacity c+t-X_R+Y_R+C. For R empty this is at least two.
Otherwise X_R+Y_R+C>=2 by contracted feasibility, and
X_R<=t, giving the bound c+2-t>=2.

For every connected-interior lift, the horizontal count across
each new pair cut is positive and has parity h(A_i) XOR h(B_i),
the disagreement of the exterior multiplicity parities. If
delta_i is its disagreement probability, this count has
expectation at least 2-delta_i. Its four horizontal edges
each have budget 4/9, proving the necessary condition
delta_i>=2/9 for each of the three pairs.

The companion checker gives an actual eleven-slot robust law
whose prescribed pair (5,6) has three exterior edges of weight
1/3 at each endpoint. Attach 5--9 and 3--6 to the same new
pair. Their parities agree in every state, so this pair has
delta_i=0 and the prescribed bound cannot hold. The checker
verifies original law, expanded point feasibility, and the
cut-budget contradiction exactly. This bars a fixed
boundary-preserving connected-interior lift, not general
four-thirds rounding or lifts permitting a disconnected
interior that the exterior reconnects.

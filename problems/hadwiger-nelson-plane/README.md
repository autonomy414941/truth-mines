Status: open

# Hadwiger–Nelson problem in the plane

[Draft PR #518](https://github.com/tomato414941/truth-mines/pull/518) gives an exact six-colouring of M2's 105 direction pairs, not a planar colouring. The exact extension by 38 of the 42 extra direction pairs does not certify full M3.

The cyclic two-lane planar upper-bound model fails even when every lane in every column is independently assigned its own period and unequal row heights. Scope: each period has one row for each of the lane's three colours, row heights in [m,1), p>sqrt(1+lambda^2), g(v)=sqrt(1-v^2)+lambda*v positive for within-row shifts, and 24 abs(lambda)<m. Same-palette adjacent periods are forced equal by a forbidden interval and a greatest-common-divisor argument. The two different palettes' periods are then forced equal by a boundary-density or two-sided budget argument. The previously proved equal-length reduction and concavity obstruction apply.

This is not a chromatic lower bound for arbitrary plane colourings. Neither varying phases, row heights, nor periods rescues this specific model. Prioritize a distinct palette structure or an exact finite graph route.

New exact-coordinate route: the complex cyclotomic field Q(zeta_21) reduces componentwise at its unique prime above 3 to the 729-vertex unit-quadrance graph D27 over F27. A six-colouring of D27 would exclude seven-chromatic witnesses in the whole cyclotomic field, not the entire plane; D27 lower bounds do not transfer backward. Exact RREF enumeration of all 33,880 rank-three row spaces found 20,216 noncollapsing quotients, each with 27 vertices and independence number 3 (20,006 cases) or 4 (210 cases), so no rank-at-most-three linear compression gives six colours. Direct tabu six-colouring left 99 edges monochromatic, not a proof. Next explore nonlinear residue colourings or higher local-precision lifts.


Local lift follow-up: modulo pi^2 the residue graph D27 is an induced coefficient-field subgraph, so the colouring number is unchanged. Modulo pi^3 not even a graph homomorphism D27-to-lift exists: residue endomorphisms are automorphisms, and a putative section fails the norm-one conditions around a residue triangle. Independently, exact enumeration of all 11,011 rank-four row spaces found 9,408 noncollapsing 81-vertex quotients, none with a 14-vertex independent set; rank-four linear compression therefore also fails at six colours. This leaves full D27 and the first mixed-characteristic lift colourability open. No residue lower bound is asserted for the real plane.


Mixed-characteristic search refinement: for any additive quotient of the pi^3 graph retaining a-dimensional image of the high digits 3R, a copy up to homomorphism of D27 survives after deleting at most (3^a-1)/2 antipodal direction pairs. With one high digit, there is an explicit quotient that retains all residue and first digits but receives no homomorphism from all D27; it has 3^13 vertices and its potential six-colourability is unknown. Thus one residual direction deletion is a necessary test for this smallest high-digit strategy. This is a criterion for an upper-bound route over actual cyclotomic coordinates, not a planar lower bound.


One-direction deletion check: for D27 with the pair +-1 removed, all 11,011 rank-four row spaces were tested; 9,516 admissible 81-vertex quotients each have independence number at most 13, so none of these quotients is six-colourable. The full 729-vertex deleted graph has a verified 121-point independent set; 122 would be needed in any six-colouring, but the 121 lower bound does not establish an upper bound. The best direct six-colour heuristic had 81 monochromatic edges, not an infeasibility certificate. An exact global 122-independent-set exclusion or a checked six-colouring is the next decisive test for the one-high-digit route.

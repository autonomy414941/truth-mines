# Few distances in arbitrary normed spaces

Status: open

Swanepoel's conjecture asks whether every finite set in a d-dimensional real normed space with at most k nonzero distances has at most (k+1)^d points, with equality forcing a parallelotope unit ball.

**Literature (checked statements).** Swanepoel, Discrete Math. (1999), Conjecture 1, arXiv:0712.0953 and survey arXiv:1702.00066 §8, Conjecture 15. The plane, equilateral sets and parallelotope norms are settled. See also AIM problem 571.


**Benchmarks (checked statements).** Swanepoel (1999) Theorem 5 gives 2^(kd). Polyanskii arXiv:1610.04400 Theorem 2 gives k^O(d·3^d) for k>1. A recent preprint by Correia listed at aiXiv:2612.03341 concerns k=2, d=3.

**Advance (Lean).** [PR #730](https://github.com/tomato414941/truth-mines/pull/730) proves |S| ≤ (1+4(k+1)^8)^((1+⌊√(12k)⌋)d). Subexponential dependence on k per dimension. For k=d growing, improves the exponent O(d²) to O(d^(3/2) log d). All seven modules passed the compiled audit. The sharp (k+1)^d bound and equality question remain open.

**Method (Lean).** Let K=k+1, B=K^6. Select a subset T of the positive distance list D with successive ratios greater than B and covering every δ in D by some [t,Bt]. At scale t choose a center c_t(x) in S within KBt of x, constant when d(x,y)≤Bt. This uses an empty interval of length Bt in the distance list. Sum (x−c_t(x))/t over t of each color, separately in each coordinate of a product of copies of the given space.

Color scales so s<t of the same color have B²s<t and no consecutive gap of D ending in [t,2Bt] lies in [s/K^4,KBs]. Each gap can forbid at most two lower scales for each of at most two upper scales. Greedily assign nonnegative labels with total sum ≤6k. Thus ≤1+⌊√(12k)⌋ labels occur. For a pair at distance δ in [t,Bt] project the t-color sum onto a norming functional for x−y. Scale t gives at least 1, larger ones are nonnegative. At any smaller scale s of that color, the distances d(c_s(x),y), d(x,c_s(y)) are ≤δ+KBs. Every gap from δ up to either distance is <s/K^4, so each increase is at most ks/K^4. Total negative interference is ≤1/2. The image lies in radius K^8 and is separated by 1/2, giving the bound by volume packing.

**Next direction (argument to investigate).** The counting uses only that D is an arbitrary list of k numbers. Can a dense graph of forbidden scales be compatible with a large point set? Alternatively, for a typical pair the distribution of its distance has entropy at most log k. Try to exploit this in place of conflicts defined by worst-case pairs. A direct averaging argument would have to survive conditioning on pairs whose packed images collide.

## Sharp obstruction to sparsity of the distance-list conflict graph (argument)

The distance-list-only conflict graph in PR 730 can have a clique of order proportional to sqrt(k), even on normed point sets of nearly conjecturally maximal exponential size. Fix integers p,m >= 2, let k=p+m(m+1)/2-1, K=k+1, B=K^6, and choose an integer L>B^2+p. Put t_i=L^(i-1) for i=1,...,m. Form the distance list D from 1,...,p and, for each j=2,...,m, the j distances t_j+sum_{i=1}^r t_i, r=0,...,j-1. The bands are disjoint. A set of scales satisfying the existing spacing and directed cover axioms must select each band minimum t_j (including t_1=1), because nothing in a preceding band reaches it after multiplying by B. It cannot select an additional scale within any band. For each i<j there is a consecutive gap equal to t_i ending within [t_j,2 B t_j], so the exact 'forbidden' definition in FewDistances/Gaps.lean excludes sharing a color. This gives a clique on all m scales, independently of scale selection.

Realize D as the exact positive distance list of a rectangular point set in the sup norm: one binary axis {0,d} for each d in D outside {1,...,p} and arbitrarily many q axes {0,...,p}. Every distance is the maximum of allowed coordinate differences and every d is realized by changing one coordinate. There are (p+1)^q 2^(k-p) points in dimension q+k-p, so its exponential base in dimension tends to p+1. For fixed small epsilon>0 take parameters with m proportional to sqrt(epsilon*k) and p >= (1-epsilon)k. Thus even near-extremality in exponential base cannot give an o(sqrt(k)) coloring of this conservative distance-list graph. This is not a counterexample to Swanepoel: the construction uses a parallelotope norm where the conjectured bound is known.

Reopening this route: use pair-specific norming functionals or a different multiscale map that can tolerate these cliques. In the example above any pair at a large distance has a norming coordinate on a binary axis of exactly that width, which smaller-scale center shifts cannot change. The list-only graph cannot see that zero interference. Finding a replacement for this functional invariance or an amortized signed-interference bound in arbitrary norms would remove the sqrt(k) loss. The obstruction is an argument, not Lean, and is not a standalone PR result.


### Optimizing the existing centers does not rescue an uncolored sum (argument)

Take S={0,1,R,R+1,2R,2R+1} in the real line, with R arbitrarily large compared to K B. Its positive distances are 1, R-1, R, R+1, 2R-1, 2R, 2R+1, and the scale axioms force T={1,R-1}. Any valid scale-1 center map assigns the same center within each two-point block, with c_1(iR)=iR+a_i, a_i in {0,1}; the distance-to-center condition excludes other blocks. The larger-scale center is common throughout S. Hence the uncolored image is, up to a constant, F(iR+u)=(iR+u)/(R-1)+(u-a_i). Among a_0,a_1,a_2 there is an adjacent nondecreasing pair a_i<=a_(i+1). If equal, F(iR+1)=F((i+1)R); if strictly increasing, F((i+1)R)-F(iR)=1/(R-1). Thus even optimizing all centers cannot give a uniform positive separation for the existing additive normalization with all scales in one color. This is about the actual map, not only its list-based sufficient criterion or a particular projected direction. It does not rule out other coefficients or a nonlinear map. Next test whether a multiscale packing based on center-tree branches and bounded nonuniform weights avoids accumulating a factor exponentially in the number of separated scales. No Lean result or PR.


### Convexified centers preserve safe estimates, but not universal signed separation (argument)

Replacing an admissible center by a probability mixture of admissible representatives in its common cluster preserves the radius and every safe pair's linear projection bound by convexity. However, even such centers cannot make all the original norming functionals give positive projections for the uncolored sum. In sup norm in dimension three take centers v1=(0,R/2,R), v2=(R,0,R/2), v3=(R/2,R,0), and the six points v_i, v_i+e, with e=(1,1,1) and R large. Distances are exactly 1,R-1,R,R+1. The two scales are 1 and R-1; use respective centers v_i+a_i e with a_i in [0,1] and a center common to all six points at the larger scale. In the cyclic direction i to j, choose x=v_j and y=v_i+e. Then dist(x,y)=R-1 and its unique norming functional is the positive coordinate i. In that functional the larger normalized summand is 1 and the smaller is -1+a_i-a_j. Thus the signed unit-weight projections are a_i-a_j and sum to zero around the three-cycle. With weights alpha on the small scale and beta on the large, a uniform signed margin eta requires beta-alpha >= eta. This is a constraint on recovering separation using the *original* norming functional, not a counterexample to norm separation via another functional or to the conjecture. It gives a concrete directed-cycle certificate for the convexified linear feasibility problem. The next possible route is a uniformly bounded scale weighting or rounding using multiple norming directions after perturbation; without such a mechanism, further center tuning in the single original direction does not suffice. No PR.


### Fixed smooth norm at large ratios: at most 12 points (argument)

Fix a differentiable norm on R^3. Above a threshold depending on this norm, every two-distance set of ratio R has at most 12 points. Otherwise choose a sequence R tending to infinity and normalize the smaller distance to 1. The short-distance equivalence classes are equilateral, and representatives form another equilateral set at distance R. Both counts are at most 6 by Schuermann--Swanepoel, Theorem 2.2 (https://arxiv.org/abs/math/0506240). Pass to a subsequence with constant class sizes, representative positions divided by R converging to unit-equilateral positions a_i, and all within-class offsets converging without rescaling to unit-equilateral offset sets E_i containing zero. For i != j and u in E_i, use the original exact identity ||a_i^(R)-a_j^(R)+u^(R)/R||=||a_i^(R)-a_j^(R)||=1 (and symmetrically for offsets in E_j). Continuity of the derivative away from zero, by convex differentiability in finite dimension, implies that the unique norming functional at a_i-a_j annihilates span(E_i) and span(E_j).

Each E_i thus lies in a plane, whose restricted smooth norm has no equilateral four-point set (the planar equality case would require a parallelogram unit ball); there are at least two classes for the sequence in question. If no E_i is a triple, the six representative limit gives total at most 12. If E_i is a triple, its span is two-dimensional, hence all norming functionals at directions from a_i to other representatives are among f and -f for one unit f. Both signs cannot occur, because that would force distance at least 2 between two other representatives. Those other representatives therefore lie in one affine plane and form at most a triple. There are at most four classes of size at most three, again total at most 12.

No uniform threshold across arbitrary norms follows; this does not replace the general 37-point record or warrant a stand-alone PR. The general bridge is to derive comparably useful dimension or size constraints from limiting *faces of the dual ball*, rather than the singleton norming functional used here. In the non-smooth case cross pairs select potentially different norming functionals from the limiting dual face, so the shared-kernel step needs replacement.


### A seven-point class forces at most two classes when R>4 (argument)

Put one seven-point short-distance class in the Schuermann--Swanepoel Theorem 2.4 normal form Q={(0,0,lambda),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)} with P_lambda inside the unit ball B inside the unit cube (https://arxiv.org/abs/math/0506240). The polytope P_lambda contains the three coordinate unit vectors and the half-unit cube, by its full-height mixed-sign xy rectangles and same-sign xy triangles |x|+|y|<=1. Let a be a reference point in Q; for one representative b per different short-distance class put t=(a-b)/R, with ||t||=1 and coordinates bounded by one. For each vertex x in Q, a norming functional f at x-b maximizes over Q at x and satisfies f(t)>=L=1-1/R. Its coordinate coefficients are bounded by one.

If both t_x and t_y are nonpositive, take x=(1,1,z) with z opposing the sign of t_z: the three available adjacent vertices force f(t)<=0. If t_x<=0<t_y, take x=(1,0,z); now f_y<=0, (1-2z)f_z<=0, and comparison with (0,0,lambda) gives f_x>=(lambda-z)f_z. Choosing z against the sign of t_z implies |t_z|<=1-L=1/R, by bounding f(t) by 1-|t_z| (if t_z=0 this already holds). Choosing z to minimize |lambda-z| instead gives f(t)<=1/2+|t_z|, impossible when R>4. Interchange x,y for the reverse case. Thus t_x,t_y>0, and using (1,0,z),(0,1,z) with z opposing the sign of t_z then gives t_x,t_y>=L.

At p=(0,0,lambda), comparison with (1,0,z),(0,1,z) for both z shows t_z>=L+2L(1-lambda) if f_z>0, and t_z<=-L-2L lambda if f_z<0; f_z=0 cannot give positive f(t). Since |t_z|<=1, the allowed lambda intervals for these two signs are disjoint when R>4. Hence all other representative directions lie in the same cube of side 1/R (x,y in [L,1], and z either in [L,1] or [-1,-L]). Their mutual distance in the original norm after scaling is at most 2/R, whereas distinct classes need distance one. Thus there is at most one other class. For non-parallelotope unit balls the total here is at most 14, since an eight-point equilateral class forces a parallelotope.

This corrects and strengthens the preliminary limiting five-class argument, which used an unchecked sign at a corner missing one adjacent vertex. It does not control R in (3,4] or configurations with no seven-point class. Progress on the general 37-to-27 question requires further class types, not a stand-alone PR for this branch.


### Removing seven on both levels when R>2 (argument)

The preceding short-class proof works already for R>2. In the mixed-sign step t_x<=0<t_y apply both z=0 and z=1 at (1,0,z). The respective bounds on f(t) are (lambda |t_x|-t_z)|f_z| and ((1-lambda)|t_x|+t_z)|f_z| for the independently chosen functionals. Both must be at least L, forcing the sum of their coefficients |t_x| >= 2L > 1, impossible. All subsequent steps require only R>2.

If there are seven long-distance classes, normalize long distance to one and put seven representatives in the same Q normal form. All points lie in the unit cube [0,1]^3, because each coordinate attains both zero and one among the representatives and all distances are at most one. Within each class coordinate offsets from its representative have absolute value <= r=1/R. For any two of the six actual cube vertices of Q that form a cube edge, the associated two classes must be individually fixed at the endpoint values in that edge coordinate. Indeed, every cross difference has norm one. Both other coordinate differences have absolute value <=r, since the representatives agree there at a cube boundary and all shifts are inward. If the edge coordinate difference has absolute value <1, the difference is strictly interior to P_lambda: for a z-edge the xy absolute sum is <=2r<1; for an x- or y-edge the cutoff of the available z interval from either end is at most max(0,|x|+|y|-1)<=r, whereas |z|<=r<1-r. The latter containment follows by interpolation of the corners from Theorem 2.4, or the full-height rectangles and triangles and the vertical segment at each same-sign xy corner of the cube.

Thus both (1,1,z) classes are singletons (incident edges in all three directions); the four classes at (0,1,z) and (1,0,z) lie on lines (two incident directions) and each has at most two points. The remaining class has at most seven points unless B is a parallelotope, giving at most 17 points outside the already solved parallelotope case. Consequently any potential >27 example at R>2 has both at most six classes and at most six points in each. This does not prove the general bound. The credible next step is to apply the six-point classification to the surviving large classes and representative sets; do not submit the seven-only analysis as if it settled the six-point cases.


### Removing the six-point octahedral type on both levels (argument)

Use the octahedron normal form of Schuermann--Swanepoel Theorem 2.3: representatives are +/-e_i/2 at distance one and the one-skeleton of the coordinate octahedron belongs to the unit sphere. Hence B contains the l1 ball and is contained in the cube: support the edge between the signed basis vectors of a vector's two largest absolute coordinates; the resulting functional evaluates on the vector to at least its largest absolute coordinate.

For the short-class case, let y be any external point at distance R from all six vertices. The cube containment gives m=max |y_i|<=R-1/2. Pick a maximum coordinate and the same-sign vertex x there. A norming functional for y-x minimizes at x over the class. Hence its coefficient in that coordinate is opposite in sign and dominates the others in absolute value, and has magnitude at most one. It follows that R<=sum |y_i|-2m+1/2<=m+1/2<=R. Equality forces all |y_i|=R-1/2. Repeating at each of the three same-sign vertices forces as norming functionals all three sign vectors obtained by flipping exactly one sign of y. None of these sign patterns or their negatives can occur for another external point, because it would then have norm >=3(R-1/2)>R. The remaining possible exterior points are y and -y, which cannot coexist because their distance is >=2R-1>R. Thus the total is at most seven for R>2.

For the long-representative case, take long distance one, r=1/R<1/2. Each point lies in [-1/2,1/2]^3 by the cross-distance upper bound and the cube containment. In the class of e_i/2 take point x and select j with larger absolute coordinate of the other two j,k. Its l1 distance to the same-sign j vertex is 1/2+|x_i|-|x_j|+|x_k|<=1, and its norm distance is one. Equality forces x_i=1/2 (sign fixed by proximity to its representative) and |x_j|=|x_k|. An internal nonrepresentative therefore has the two remaining coordinates +/-r/2, because signed edge midpoints have norm one. Opposite diagonal candidates are distance 2r and cannot coexist, so at most three points per class, eighteen in total.

Thus any >27 candidate must use the parallel-triangle type, not the octahedral type, at every occurrence of six short-equilateral points or six long representatives. Since both class count and class size have already been reduced to at most six, at least one of those six-point occurrences is necessary. This leaves a concrete structural branch rather than a general theorem or PR.


### Interior cross-differences give planar clusters (argument)

In the parallel-triangle six-representative shape normalize long distance to one and write r for short distance. Let D be the difference of the filled top and bottom triangles in the common supporting plane f=1 of the unit ball, with ||f||=1. For a representative cross-difference d in the relative interior of D let delta=dist(d, relative boundary D) in the original norm. If delta>4r/(1-2r), both endpoint classes lie in planes parallel to D. Indeed any perturbed difference d+e still has norm one and ||e||<=2r. If f(d+e)<1, normalize by its positive f-value, moving by at most 4r/(1-2r) relative to d within f=1. The normalized point lies in D, so the unnormalized difference is in the open unit ball, impossible. Thus f(d+e)=1 for all corresponding pairs, including when one endpoint is its representative, proving planar confinement.

If such interior differences touch at least five of the six representatives, the total is at most 5*4+6=26 by the planar equilateral bound. If they touch four, one needs an extra saving of one among the two remaining classes to reach 27. To complete this branch, classify the distribution of interior pairs through the two planar triangle normal fans, and handle degenerating face margins, as well as the separate short-class parallel-triangle case. This is a local tool, not an advance eligible for a stand-alone PR.


### Four planar classes already suffice (argument)

If two confined classes in the same representative triangle layer each have four points, the common plane has a parallelogram unit ball by equality in the planar equilateral bound. Both four-point configurations in that plane are the axis-aligned equilateral squares of the same side in linear sup-norm coordinates, hence translates. A functional supporting the difference of corresponding vertices at the long distance would have to annihilate all the differences within a square: the two orders of the offsets in the two translates yield both signs of every difference while all cross distances equal one. This is impossible for a norm-one functional evaluating to one on a direction in that same plane. Among four confined classes at least two lie in the same layer, so at least one has at most three points, giving the required 4*4+2*6-1=27.

For two projected triangular normal fans with disjoint sets of boundary rays, there are six open angular cells in their common refinement. Any boundary vertex-pair difference has intersecting normal cones of the top triangle and negative bottom triangle, and that intersection contains an open interval because their boundary rays are distinct. Thus at most six of the nine pairs are boundary pairs; the other three or more interior pairs cover at least four endpoints in the simple bipartite incidence graph. If their positive face margins dominate 4r/(1-2r) as in the preceding test, the 27 bound follows. In particular the difficulty in the long-representative branch is now short-distance ratio versus degeneration or coincidence of the two fans, rather than the generic separated-fan incidence count. The six-point short-class case still needs its own method.


### Interior incidence even at shared fan rays (argument)

For the two equilateral triangles T and -U in the shared plane, two common outward edge normals force translation equivalence: their counterclockwise directed edge vectors on those normals agree in direction and unit norm, and two side vectors determine the triangle. The original six representatives are then centrally symmetric, hence of the affine regular octahedron type. If precisely one outward edge normal is common, translate the triangles to share that base [0,e], with ||e||=1. The third vertices have the same positive height parallel to that base. Otherwise at the strictly lower height the chord in the planar unit ball consists exactly of the lower apex and that apex minus e (both are boundary points and this height is strictly between the central and highest heights). Its width in units of e is exactly one, while the chord through zero has width two and the upper apex yields a chord of width at least one, contradicting concavity of width. At the common apex height h in T+(-U), using horizontal positions a<b for the two third vertices, the four vertex sums are a,b,a+1,b+1. Both b and a+1 are strict interior to the horizontal chord between a and b+1, and h is strictly between the extremal heights 0 and 2h, so those two sums lie in the polygon's relative interior. They touch four distinct representatives. Combining with the disjoint-normal count, every non-octahedral six-representative shape has interior pairs touching at least four representatives. For a fixed such shape the previously derived margin criterion therefore yields the sharp 27 bound for all sufficiently large ratios. The remaining asymptotic obstruction is degeneration of the margin as the representative shape varies, and the separate parallel-triangle six-point short-class branch. No PR.


### Uniform large-ratio control when there are six long representatives (argument)

Take a hypothetical sequence of counterexamples with six long representatives and ratios R tending to infinity. Put the varying norms in uniformly bounded John coordinates and scale the long distance to one. Pass to convergent norms, long representatives, and within-class offsets divided by the short distance r=1/R; pass also to constant class sizes and to a fixed labeling. The limiting representatives are still unit equilateral, and all limiting offsets in each class still distinct and unit equilateral. If the limiting six are not octahedral, they and the approximating representatives admit the parallel-triangle form (octahedral symmetry is closed); take a fixed triangle partition along a subsequence. Their supporting face polygons and the relevant differences converge. Interior margins at four covered representatives therefore stay bounded away from zero, and the four-plane argument applies eventually.

If the limiting representative class is octahedral, normalize it to +/-e_i/2 by a fixed further linear map and consider a limiting offset u in the class of e_i/2. For any j different from i and either sign s, d_n from the i representative to the s e_j/2 representative and d_n+r_n u_n both have norm one. A norming functional at d_n evaluates nonpositively on u_n; one at d_n+r_n u_n evaluates nonnegatively. Their subsequential limits norm the edge midpoint (e_i-s e_j)/2, so both have coefficients f_i=1, f_j=-s, |f_k|<=1 for the remaining coordinate, because the signed basis vectors are on the limiting sphere. This forces |u_i-s u_j|<=|u_k|. Both signs and both j,k force u_i=0, |u_j|=|u_k|. Thus each limiting class again has at most three points (the representative and at most two of the four unit candidates, since opposite candidates are distance two). This gives at most 18 points in the octahedral limit.

Together the two limits rule out counterexamples with six long representatives uniformly for all sufficiently large R, even allowing the norms and shapes to vary. This eliminates the previously recorded degeneration obstruction in this branch. With the seven-point reductions, the remaining large-ratio case has exactly five long classes, at least three of which are six-point parallel-triangle short classes: otherwise their total is <= 2*6+3*5=27. Finite ratios above three and this remaining limiting case are open. No stand-alone PR.


### Excluding the parallelotope limit with five representatives (argument)

Suppose a varying-norm large-ratio counterexample sequence remains in the five-long-class branch and its John-normalized norm converges to a parallelotope norm. Pass to limits of the long representatives and of the short-distance-normalized offsets, as in the preceding argument. The limiting long representatives still form a five-point unit equilateral set, and at least three representatives have six-point unit equilateral offset sets. At any incident long direction with a unique norming functional in the limit, the two supporting inequalities from the original and offset pair imply that this functional kills every within-class offset. A six-point offset set cannot lie in a plane. Thus all edges from those three marked representatives must be nondifferentiability directions.

In cube coordinates, unit distances are coordinate saturations and nondifferentiability requires at least two of them. Put the five limiting points into [0,1]^3 (translate each coordinate interval, of length at most one). Arbitrarily replace their interior coordinates by binary values, fixing 0 and 1. All original saturated separations are retained, so all five binary images are distinct, and three marked images have Hamming distance at least two from every other image. Such a five-element subset of the binary three-cube is impossible: two marked vertices of distinct parities would be antipodal, and no remaining vertex can be at distance at least two from both. Thus all three marked vertices have the same parity, but every opposite-parity vertex has distance one to at least two of these three. There is only one further vertex of the marked parity. This contradiction rules out convergence to a parallelotope, not merely the exactly parallelotope norm. The remaining five-class limiting norms must be genuinely nonparallelotope and have a two-dimensional face from the surviving six-point parallel-triangle offset types. No PR.


### Full-dimensional offset classes require vertex directions between them (argument)

Continue with a large-ratio sequence in John coordinates. For a pair of long representatives let t_n be their oriented difference (norm one) and let r_n be the short distance. The convex functions g_n(u)=(||t_n+r_n u||_n-1)/r_n are uniformly Lipschitz and zero at zero, hence subconverge locally uniformly to a convex g. For each fixed u,v, support at t_n+r_n u and t_n+r_n(u+v) gives lower and upper secant bounds on g_n(u+v)-g_n(u). These supporting functionals have all limits in F_t, the dual unit face exposed by t=lim t_n. If F_t is a singleton, g is linear. If it is a segment f0+[0,1]q, the secant bounds give g(u)=f0(u)+phi(q(u)) for some convex scalar phi (increments along ker q equal f0 exactly).

Let A,B be the two limiting normalized short offset sets, with zero as chosen representative in each. All g(a-b)=0. If both A,B affinely span the ambient space, q(A) and q(B) have positive widths a,b when q is nonzero. The four extreme projected choices cancel the f0 terms, giving phi(x)+phi(x+a+b)=phi(x+a)+phi(x+b). Equality in the two chord inequalities at the two interior points forces phi affine across the entire interval. Then all A and B lie in the kernel of the same linear functional, which equals one at t because f0(t)=1 and q(t)=0. Contradiction; the singleton case gives the same contradiction immediately. Thus F_t must be two dimensional, and t is a vertex of the primal ball (three affinely independent supporting functionals give three linearly independent equalities).

For a five-class candidate above 27 there are at least four full-dimensional limiting offset sets: a planar class has size at most four and three total full-dimensional classes would yield at most 3*6+2*4=26. Hence the six mutual long directions of four representatives, with negatives, are all vertices of the limiting unit ball. If the four representatives are affinely independent this specifies a full affine cuboctahedron's twelve vertices, while at least three six-point short offset sets force planar faces from the parallel-triangle classification. This is the next geometric compatibility problem, not yet a contradiction or a proof of the general bound. No PR.


### All twenty long directions must be primal vertices (argument)

In the five-class limit, if exactly four offset classes are full-dimensional, the only size pattern above 27 is (6,6,6,6,4); the fifth is a planar equilateral square in a parallelogram-norm plane. Every edge from its representative to one of the other four again exposes a dual face of dimension two. The singleton case is excluded already by the full-dimensional class. For a segment f0+[0,1]q, a positive q-width in the planar class gives the same four-corner convexity argument as before. If q vanishes on its plane, use g(-b)=0 for every offset b of the planar class; phi(0)=0 implies f0 vanishes on that plane as well. This is impossible because f0 and q are independent (f0(t)=1, q(t)=0), but the annihilator of the plane is one-dimensional. If all five classes are full-dimensional the preceding result already covers all edges.

Thus every limiting candidate on this branch has five representatives whose twenty oriented differences are primal vertices. In particular they form a strictly antipodal five-point set: a vector interior to the normal cone at an extreme difference strictly exposes that difference within the finite difference list. No four representatives can lie in a plane, since a planar equilateral four-set is a parallelogram and some edge difference would be a midpoint of two other differences. The twenty-vector polytope is therefore full-dimensional. Schuermann--Swanepoel, Proposition 5.2 (https://arxiv.org/abs/math/0506240), supplies a candidate three-parameter triangular-bipyramid normal form for the next investigation of compatibility with planar semiregular-hexagon faces. No new numerical bound.


### Strict triangular-bipyramid parameter region (argument and primary-source check)

In Schuermann--Swanepoel Proposition 5.2 (https://arxiv.org/abs/math/0506240), place the planar triangle a,b,c at height zero, apex projections both p, and apex heights -alpha,beta where alpha+beta=1 and alpha<=beta. Let the positive barycentric coordinates of p be lambda_a,lambda_b,lambda_c (positive here because no four representatives are coplanar). The known weak constraints lambda_i<=alpha are strict in our branch: if lambda_a=alpha, put r=alpha/beta. Then a-d lies in the open segment between (1-r)(a-b)+r(e-b) and (1-r)(a-c)+r(e-c), with respective weights lambda_b/beta,lambda_c/beta. Both endpoints are in the difference polytope, so a-d cannot be a vertex of the ambient unit ball. Thus all lambda_i<alpha and alpha>1/3.

For analyzing the apex pair, a dual norming functional at e-d has vertical coefficient one. Its horizontal part h is in the explicit polygon -alpha<=h(a_i-p)<=beta for a_i in {a,b,c} and |h(a_i-a_j)|<=1, with the latter inequalities redundant because alpha+beta=1. This is only an outer bound on the allowed slopes, since the ambient ball can strictly contain the difference polytope. The next challenge is to combine such slope caps (also for the six apex/base and three base/base pairs) with the convex cross-offset compatibility and the parallel-triangle face condition. The antipodal-family result of Csikos--Kiss--Swanepoel--de Wet, Theorem 4 (https://personal.lse.ac.uk/SWANEPOE/antipodal-revised.pdf), concerns six families of sufficiently large cardinality and does not by itself remove our five-family case. No PR.


### Necessary quotient constraints for each short-offset direction (argument)

For any two limiting short offsets a,a' in one class A_i, set v=a-a' (nonzero). For each other class j fix b in A_j. The cross-offset limit g satisfies g(a-b)=g(a'-b)=0. The secant bounds with common exposed dual face F_ij imply min_{f in F_ij} f(v)<=0<=max_{f in F_ij} f(v), so some f in this convex face annihilates v. Its norm remains one on the quotient by span(v), and it evaluates to one on the projected difference of the long representatives i and j. Thus each short direction has a two-dimensional quotient in which its associated representative is still at distance one from all other representatives, while all other pairs have distance at most one. If several classes have a common short direction, their representatives simultaneously retain all their incident unit distances. This gives a necessary geometric test on a triangular bipyramid and its candidate short edges, in addition to the dual caps. It does not prove that short directions must be shared or that such quotient configurations are impossible. No PR.


### Shared short directions are governed by the complementary representatives (argument)

If two classes share a short direction v, their quotient representatives have distance one to all four other representatives. If the remaining three projections are distinct, they are three points of mutual distance at most one in the common unit-circle intersection of the two marked projections 0,e. They must then lie on one support line parallel to e. To see this, take planar sections of the unit ball along e at height h. A common unit-circle point x at a strictly interior height has x and x-e as the two endpoints of its chord, hence width exactly one in e units. The chord through zero has width two and the width is concave, so at most one positive and at most one negative interior height qualify, each giving a unique point. A nondegenerate common intersection segment can occur only at an extreme height, and if present excludes any qualifying interior height on that side and, by symmetry, on the other side. A pair on the two opposite supporting lines would be at distance at least two. Thus three distinct points are on a single supporting line.

Consequently v lies in the direction plane of the remaining three original representatives. If two projections coincide, the conclusion instead follows immediately from their difference being parallel to v. If three classes share v, the other two representatives must coincide in the quotient: otherwise the remaining three projections after marking two are distinct and collinear, with the third marked projection at distance one from both others, impossible at diameter one. Four classes cannot share v at all. These restrictions do not show that two short-direction sets must intersect. No PR.


### Base-plane restrictions in the triangular bipyramid (argument)

Under the single marked-class quotient test, every projected representative lies on the boundary of the projected representative hull: the marked point and every other point lie on opposite supporting lines for their unit-distance difference. For the long triangular bipyramid a,b,c,d,e, projection along its axis d-e sends both apices to p in the interior of the base triangle, violating the test. If the quotient kernel v lies in the direction plane of the base, the three base projections are collinear at height zero and the apex projections lie respectively strictly above and below. Any strict middle point of the projected base interval is interior to the full projected hull. Thus two base projections must coincide, i.e. v is parallel to a base edge, and neither endpoint class of that collapsing edge can be the marked class. An equilateral triangle in a short-class layer parallel to the long base has three distinct edge directions, so must use all three base directions. Only one of the two apex classes can be its marked class, not any of the three base-vertex classes. Therefore any remaining >27 candidate has at least one six-point short class with tilted layers. This is a constraint for subsequent geometric elimination rather than a standalone PR.
















### Uniform six-class branch completed (Lean)

For exactly six nonempty short-distance classes, each with at most six points, there is a single positive threshold on the short-to-long ratio that works simultaneously in all real three-dimensional normed spaces. Below it the total cardinality is at most 25. The final statement uses actual point configurations, not a normal form or a limit assumption. Lean checked the result with standard axioms only. The threshold is existential.

The proof extracts the two parallel triples by an affine Gale transform: each nonzero affine-dependence row has two positive and two negative entries, and affine support comparison limits the sorted signed minors. A finite exact check of 71 admissible order/sign masks yields either a Plücker contradiction or a zero-sum triple of Gale columns. The latter lifts to a two-level functional. Exact support geometry bounds both the reflected and nonreflected layer cases, and finite norm witnesses transfer the result from a limit to a uniform ratio. This closes the six-class, size-at-most-six branch alongside the previously checked five-class branch; the seven/eight-point classification interfaces and the intermediate ratios remain.


### Seven-point structural split (Lean)

Every seven-point equilateral set in a real three-dimensional normed space contains a centrally paired six-point subset or has a strictly exposed face containing exactly four of its points. This alternative and the planar four-point parallelogram conclusion have been checked in Lean with standard axioms. The conclusion is an intermediate step toward the known seven-point classification of Schürmann and Swanepoel (Theorem 5.8), not a new classification claim.

The proof avoids counting planar graphs. Each six-point deletion yields a reflected arrangement or two parallel three-point supporting layers. If all seven deleted points are strictly between their two layers, the distinct deletions supply fourteen distinct exposed triangles. Each pair of vertices can be in at most two strict exposed triangles; one pair can be in at most one because an affine dependence among five points rules out exposing every pair. Double counting against the 21 vertex pairs excludes fourteen triangles. Separately, an equilateral point added to a reflected sextuple has three coordinate magnitudes one in its paired-axis basis (Lean). In the four-point-face branch, local norm interpolation forces equal heights in the normalized prism chart (Lean); deriving all the chart data and assembling the global seven/eight classification remains.


### Unconditional seven-point normal form completed (Lean)

The full seven-point equilateral normal form is now checked with standard axioms: seven points in a real three-dimensional normed space are an affine image of the vertices of a cube with two adjacent vertices replaced by one point of their joining edge. There is no hypothesis on the arrangement of the points. The proof covers both centrally paired six-point deletions (where the added point completes all three signed axial coordinates) and strict four-point faces (where the axis seams from the three upper pairs and exact height interpolation yield the edge parameter). This verifies the equilateral specialization of the known Schürmann–Swanepoel classification and removes the seven-point normal-form hypothesis from the ongoing large-ratio formalization. Separate verified work gives the coordinate lower norm bounds and a half-cube inside the near-cube unit ball; the full large-ratio 25-point theorem and the eight-point classification are not yet checked.


### Uniform large-ratio 25-point bound completed (Lean)

There exists a real threshold R₀>3, uniform over the norm, such that any finite two-distance set in a three-dimensional real normed space with long/short>R₀ has at most 25 points. The final finite-set theorem (including its quantifiers, original pair distances, and cardinality conclusion) has passed Lean using standard axioms only. It combines the five- and six-class compactness theorems, unconditional seven- and eight-point normal forms, short-class exclusion, and the exact cube constraint. No hypothesis restricting the unit ball or pattern of the configuration is imposed.

This is a partial advance on Swanepoel's conjecture, not its complete resolution. In particular, the threshold is existential, no 27-point equality configuration can occur in this large-ratio regime, and the interval 3< long/short ≤R₀ is still open in general. The nearest located external result is Correia's 37-point bound for unrestricted ratios and 27 for ratio at most three or for at most four opposite facet pairs. The large-ratio result was merged in PR #850.


The checked source is submitted as [PR #850](https://github.com/tomato414941/truth-mines/pull/850) (merged). The shared-geometry refactor, full scoped Lake build, compiled-axiom audit, and static gate passed. The main card stays open because the intermediate ratio range and the original equality assertion are unresolved.


### The six-class branch and the 30-point bound (Lean)

[PR #852](https://github.com/tomato414941/truth-mines/pull/852) is Ready. At ratio greater than two, a finite two-distance set in a real three-dimensional normed space has at most 30 points; if it has exactly six short-distance classes it has at most 26. Both are statements on actual finite normed-space sets. Swanepoel's classical bound of 27 for ratios at most two combines with the new result to yield the unrestricted mathematical upper bound 30, improving Correia's 37. Only the ratio-above-two result is newly formalized here. Compiled Lean, the standard-axiom audit and the static gate passed.

The geometric proof uses the six-transversal split. A reflected transversal is handled by octahedral coordinates. Otherwise the tetrahedron of fixed representatives gives seven possible supporting slab types. Actual point configurations yield exact masks and cardinality bounds for their fibers. The finite check uses 726 local linear contradictions and 431 active-type/orientation choices, proved to apply to the actual geometry. Neither the numerical threshold of #850 nor any assumption on the norm ball is used in the new theorem. Five short-distance classes remain the only unresolved intermediate-ratio branch.

### Two checks for the remaining five-class branch (argument)

For long/short greater than two, if at least two short classes affinely span the space, all points are vertices of the convex hull: a facet-interior point has only one outward support ray, which cannot expose it opposite every point of a different full-dimensional class. An edge-interior point would have distances to its endpoints adding to the long distance and both short, contrary to the ratio. This applies to the exact 27- and 28-point five-class profiles. A next route is to exploit this polytope's antipodal graph and control its non-strict supporting pairs, not to reduce the asymptotic bound.

A simultaneous outer/inner radius aim in the packing proof is false. Let A consist of (0,0,0), (4,0,0), (0,4,0), (0,0,4), (4,-2,-2), and take the unit ball to be the convex hull of A−A and ±(-4,-8,8). Integer support inequalities verify A is equilateral and every center with outer radius R and inner radius ρ satisfies ρ≤R/5. In particular an outer radius at most 2/3 does not allow inner radius 1/6. This is a counterexample to that geometric shortcut, not to the five-class conjecture. Verification for the obstruction is exact integer evaluation plus an argument, not Lean.


### Planar section and parallel short-edge bounds at finite ratio (argument)

Write the long distance as 1 and the short distance as r<1/2. Every affine plane contains at most four points of the configuration. To prove this, select five hypothetical coplanar points. If all are in one short class, use the planar equilateral bound. Otherwise every point lies on the boundary of their convex hull, by a support functional for a long pair involving that point. No point is interior to an edge, since the two subsegment lengths would both be r and the edge would have length 2r. The collinear case is already excluded by this same observation. The five points therefore form a strictly convex pentagon. A side whose endpoint classes differ is a long pair, so the two corresponding outward normal cones meet after reversing one. The cones are adjacent arcs; this entails that their two exterior angles sum to at least pi. Two vertex-disjoint sides of different endpoint classes would use four exterior angles totaling at least 2pi, leaving no room for the fifth positive angle. If there are no such disjoint sides, all color-transition sides of the pentagon meet a single vertex; a nonconstant cyclic coloring has at least two transitions, so the sole possibility is a four-point class and a singleton. The planar equilateral-four normal form excludes an equidistant fifth point in the same plane.

Fix a direction v of length r and project all short edges [a,a+v] along v. For two distinct edges, the differences d between matched endpoints and d+v,d-v between unmatched endpoints all have one common norm, either r or 1. (Distinct such short edges cannot overlap at an endpoint because that would force a pair at 2r.) Any norming functional of d annihilates v; hence the quotient preserves the distance between the projected edges. The quotient configuration is planar, so a direction occurs on at most four short edges. In a five-class arrangement it cannot occur in four distinct classes: the four projected representatives would form a long-equilateral square and the quotient norm would be the square norm. A point of the fifth class projects inside this square since its distances to all four projected corners are at most one. But its projected distance from each corner is at least 1-r/2. Indeed, norming functionals of y-a and y-a-v give a nonnegative and a nonpositive value on v. With these values denoted s and -t, the convex combination annihilating v has value 1-st/(s+t) on y-a; here s,t are in [0,r], giving the lower bound, and a zero value is immediate if either sign is zero. This contradicts the nearest-corner covering radius 1/2.

These conclusions remove five-point planar degeneracies and bound the size and class support of parallel short-edge bundles without a limiting argument. They do not require the projected images of arbitrary other points to preserve distance exactly. They do not settle the intermediate-ratio five-class branch. In particular, short size-six alone does not force repeated short directions: take the convex hexagon K with cyclic vertices (0,0),(2,0),(2,1),(0,3),(-1,3),(-1,1); opposite sides are parallel. In the norm with ball K-K, the even and odd triples are equilateral of side one (each chord skipping one vertex lies between opposite parallel support lines). Put the two triples at heights zero and one in the norm max(planar norm, absolute height). Their union is unit-equilateral and all 15 edge directions are distinct: the six horizontal vectors have distinct slopes, and repeated upward cross vectors would imply a shared horizontal edge vector between the triangles. This is a counterexample only to forcing a parallel direction from a single six-point class, not a five-class configuration. The remaining bridge is to force additional direction sharing or constrain the strictly antipodal cross pairs, using interactions between several full-dimensional short classes. No Lean or PR for these local arguments.



### Four short-edge midpoints cannot carry a fifth diameter vertex (argument)

Use Csikos, Kiss, Swanepoel and de Wet, *Large antipodal families*, Theorem 1 (https://personal.lse.ac.uk/SWANEPOE/antipodal-revised.pdf), which classifies four nondegenerate antipodal segments as four parallel cube edges, or two pairs of parallel cube edges. Neither configuration can have an extra point antipodal to all four segment interiors.

For the all-parallel type, project along the common direction. Any support at an interior point of one segment annihilates that direction. The four projections and the extra point would consequently be five distinct planar antipodal points, impossible by Danzer--Grunbaum. For the two-direction type, choose the cube chart in which the lower segments at z=0 run in x at y=0,1, and the upper segments at z=1 run in y at x=0,1. A support between an interior point of a lower and an upper segment annihilates both x and y, so the extra point q has z in [0,1]. Suppose z<1. A support with the lower y=0 midpoint at its minimum and q at its maximum has form u*y+t*z, where u>=0 by comparison with the lower y=1 midpoint. If u=0 it cannot have its maximum at q with nonzero width unless z=1, so u>0. Compare q with the y=1 lower midpoint and the largest-y upper endpoint, then average those inequalities with weights 1-z,z. This gives y(q)>=1-z+z*y_max. From the opposite lower midpoint the reversed argument gives y(q)<=z*y_min. This contradicts z<1. Thus z=1, while the upper segment pair, with coordinates exchanged and z reversed, forces z=0. No x- or y-bound on q has been assumed.

In a five-class two-distance configuration, select any four short edges from four distinct classes and take a point of the fifth class. Their midpoints and that point cannot have all ten mutual distances equal to the original long distance. Indeed, a long norming functional on any midpoint pair (or midpoint and point) supports the entire original set at those locations. Maximality or minimality at a midpoint makes it constant along that entire edge; the four edges become an antipodal family and the fifth point is antipodal to all their interiors. The same obstruction holds if the fifth point is another short-edge midpoint. This produces an exact finite-ratio restriction on *joint* long-support compatibility across five classes, not an estimate on the largest size of an individual class.

The natural lift from endpoints to midpoints cannot be taken for granted, even across a single pair of classes. In the maximum norm on R^3 take edges {(0,0,0),(-r,r,0)} and {(-1,-1+r,0),(-1,-1+r,r)} for any 0<r<1/2. All four cross distances are one, but the midpoint distance is exactly 1-r/2. The example only refutes unconditional retention, not the possibility of choosing compatible edges from large classes. The next needed statement is a forced compatible selection (or a replacement using strict long supports) arising from the simultaneous size-five/six geometry. This conclusion does not give a new cardinality bound or a PR.



### Five-class reduction to three omitted points: the 27-point upper bound (argument, not yet Lean)

Normalize the long distance to one and write r for the short distance, with 0<r<1/2. Suppose five classes have at most six points each, and take a tetrahedron of maximum absolute volume among the four-class transversals. For the cardinality application such a tetrahedron exists: at least one short class spans three dimensions (planar equilateral sets have at most four points). Choose three long-equilateral points of three other classes, then choose a point from that spanning class outside their plane. Let a_i be the four anchors and lambda_i the affine coordinates of a point x from the omitted class. The tetrahedron replacement formula gives |lambda_i|<=1. The five points are long-equilateral, so their affine dependence has no singleton sign side: that would place an antipodal point in the convex hull of the others. With two points on one sign side, each coefficient of the opposite sign side is at most the smaller of the two coefficients, after sign masses are made equal. Indeed, for a specified point in the opposite side, use a unit-width supporting functional taking value one there and zero at either of the two points; apply it to the Radon relation, and then exchange the two points.

Consequently x is either in one of four apex zones (one negative coefficient lambda_i=-t, 1/2<=t<=1, and all three others in [1-t,t]), or in the interior of one of six lines (two coefficients -u,-(1-u), 0<u<1, and the other two equal one). The affine-dependence case with a zero coefficient is the 2-versus-2 case, with both coefficients on each side equal; it is already an apex-zone corner. No fifth point can have all coefficients nonnegative. Two points x,y in different apex zones i,j have norm distance at least 1/2. Use a unit support with f(a_i)=0,f(a_j)=1. Writing t_x,t_y for the two magnitudes, the lower bound on f(x-y) when zero, one, or both of the other two coefficients decrease is respectively lambda_j(x)+t_y, lambda_j(x)+lambda_k(x) for the decreasing index k, or t_x+lambda_i(y). These are at least 1/2, one, and 1/2. Thus the omitted short class meets at most one apex zone.

In a fixed apex zone with all three positive coordinates, put z_j=lambda_j/t for j different from i. The z_j lie in (0,1] and sum to 1+1/t>=2. For each x and each anchor j different from i, take a unit-width support f_j with f_j(a_j)=0,f_j(x)=1. For each other point y in the same apex zone, the inequality f_j(y)<=1 gives
z_j(y)+sum_{k different from i,j}(1-f_j(a_k))*z_k(y) >= 1-f_j(a_i),
and equality holds at x. Denote the off-diagonal entries 1-f_j(a_k) by E_jk and put E_jj=0. Equality at x and f_j(a_i)>=0 give E_jk*z_k(x)<=1-z_j(x), so each column sums to at most (2-sum_{j different from k} z_j(x))/z_k(x)<=1. If (I+E)*delta>=0, summing the rows with delta_j<0 shows that the total negative magnitude is at most the total positive magnitude, by the column bounds. Apply this to delta=z(y)-z(x). Thus sum z(y)>=sum z(x), or t(y)<=t(x). Exchanging positive-coordinate apex points makes their t equal. If one of the three other coordinates is zero, the apex point is a corner at t=1; its presence forces all positive-coordinate points also to have t=1. If there are only corners they are already in that plane. Thus a purely apex omitted class is coplanar, and has at most four points by the planar equilateral bound.

Any four coplanar short-equilateral points form an affine square in the norm of their plane. If such a short square occurs, all points in other short classes lie in one parallel plane. For proof, use a height coordinate zero on the square plane and unit-square coordinates on it. An exterior point at height z has a translated horizontal square of side r in the unit-ball section at z, all four of whose corners have norm one. If a higher absolute height of the same sign is attained in the unit ball, the support of each of the four corners has a nonzero horizontal part (a vertical support would contradict the larger height). In that case its section cannot contain any translate of a horizontal square of side strictly greater than r. Choose the smaller-square corner with signs matching the larger center minus the smaller center; a support at this corner has horizontal components with those signs, so the center displacement and strict expansion give strictly larger supporting value. Height zero is already impossible since the unit-ball section contains the centered square of side two. If there are two exterior heights of the same sign and different magnitudes, interpolate the square of side r at the larger height with the square of side two at zero; at the smaller height this yields a forbidden larger square. If heights have opposite signs, the difference of the corresponding points and its negative are in the unit ball (all pairwise distances are at most one). Interpolating the sign-matched difference with the square at height zero gives a square of side at least one at the smaller absolute height, also forbidden. It follows that all other classes are planar and each has at most four points. In particular a >27 candidate cannot have four points in a purely apex omitted class. The stronger total<=8 follows if one also uses the separate planar two-distance bound above, but is not needed for the main proof.

It remains to mix an apex zone with an interior-line point p=(-u,-(1-u),1,1), written in order i,j,k,l. The supports of p opposite a_k or a_l force the two positive coordinate functions lambda_k and lambda_l themselves to be unit-width supports on the whole set: nonzero coefficients -u,-(1-u) force equality at the two negative anchors. Thus no interior point of a different line can belong to the configuration in this chart. An apex point outside i,j is at distance at least max(u,1-u)>=1/2 from p: use the support zero at its negative anchor and one at i or j, and bound the one remaining negative contribution by its full magnitude; the sum of any two positive apex coordinates is at least one. Hence only one of i,j is the common apex index of this short class; relabel it as i.

For an apex point x with negative index i, use a support f opposite a_j, with f(a_j)=0,f(x)=1. Then f(p)<=1 yields f(a_k)+f(a_l)<=1+u*f(a_i). Therefore
1=f(x)<=t*(f(a_k)+f(a_l)-f(a_i))<=t*(1-(1-u)*f(a_i))<=t<=1.
Equality forces t=1, f(a_i)=0, and at least one of lambda_k(x),lambda_l(x) equal one. Thus apex points lie on two rays starting at p0=(-1,0,1,1) in directions a_j-a_k and a_j-a_l. The ray parameter is between zero and r because lambda_k and lambda_l are unit-width supports and the distance to p is r. Along either ray, two distinct class points can occur only at parameters zero and r, since both ray vectors have norm one. Thus there are at most three apex points, and if there are three they are p0 and the two ray points of parameter r. A support with f(a_j)=1,f(a_i)=0 gives f(x-p)>=1-u for every apex point on either ray. Therefore any line interior point in this mixed class has u>=1-r. Distances along that line equal the differences of u, so there is at most one line interior point (u<1). If there are four points overall, p0 belongs to the class and p=p0+r*(a_i-a_j). For the two ray points, the support f just chosen applied to their differences from p, of norm r, forces f(a_k)=f(a_l)=1. But then f(p)=2-r>1, contrary to the unit-width support. The mixed class has at most three points. A line-only short class has at most two.

Thus the only alternative to an omitted class of at most three points is a pure apex four-point square, which already bounds the other four short classes by four each. In particular every five-class configuration with classes of size at most six has at most 27 points. The combined argument with #852 and the classical ratio-at-most-two volume theorem gives the 27-point numerical upper bound in arbitrary real dimension three (assuming the checked six-class theorem); this does not settle the equality rigidity. For ratio greater than two, a 27-point case would have to have sizes (6,6,6,6,3), with its size-three class omitted by every maximal long tetrahedron. Neither the new five-class theorem nor the sharp all-ratio numerical statement is formally verified yet.



### Strict apex rigidity closes the 27-point equality branch above ratio two (argument)

The apex comparison in the preceding proof is strict if t<1 and the two normalized triples differ. In this range all three apex coordinates are positive, and the off-diagonal support matrix E has every column sum strictly less than one, because sum z=1+1/t>2. For two apex points in one class we already have the same t and hence sum delta=0. If delta is nonzero, summing (I+E)delta>=0 over the negative rows bounds the total negative magnitude by c times the total positive magnitude, where c<1 is the maximum column sum. Equal positive and negative totals make this impossible. Thus a pure apex omitted class with t<1 is a singleton.

Suppose now that there are at least 26 points in five classes with each size at most six. For a maximal transversal tetrahedron, the preceding proof makes its omitted class of size at most three (the four-point square alternative, even using only planar equilateral size at most four for each of the other classes, gives at most twenty points). Every one of the other four class sizes is consequently at least five, since 3+4+3*6=25. If an omitted point has apex parameter t=1, replace its negative-coordinate anchor to obtain another transversal tetrahedron of exactly the same maximum volume. If it is an interior-line point, replace either positive-coordinate anchor; the coefficient one again preserves maximum volume. Either swap makes one of the classes of size at least five the omitted class, contradicting the maximum-chart cap. The only remaining possibility is a pure apex omitted class with t<1, i.e. a singleton. This gives total at most 1+4*6=25, a contradiction. Therefore the finite-ratio five-class bound improves to 25.

Combining this argument with #852's Lean six-class bound gives at most 26 points for any ratio greater than two. For ratio at most two, Swanepoel's Lemma 3 proof (arXiv:0712.0953) yields at most 27, with equality possible only at ratio two; Correia Corollary 3 (https://doi.org/10.5281/zenodo.24998761) supplies the parallelotope rigidity in that range via equality in Brunn--Minkowski and Groemer's finite tiling theorem. The maximum-norm three-by-three-by-three grid attains 27 in each parallelotope norm. This is a hand-proof resolution candidate for both cardinality and equality in the real dimension-three two-distance specialization only. The finite five-class argument is still being formalized; no result beyond that specialization, and no machine-checked final theorem or new PR yet.



### Dimension three, two distances: sharp bound and equality (Lean and literature)

[PR #853](https://github.com/tomato414941/truth-mines/pull/853), Ready, proves in Lean that a finite two-distance set in an arbitrary three-dimensional real normed space has at most 26 points when the ratio is greater than two. Its five-class theorem gives 25 for normalized five-class configurations with each class of size at most six; the six-class theorem formerly in #852 is merged and supplies the bound of 26. The four new modules passed the scoped build, compiled axiom verification with standard axioms only, and the static gate. The final theorem quantifies over actual finite subsets and does not impose a normal-form hypothesis. Independent PR review and upstream merge are pending.

At ratio at most two, Swanepoel's Lemma 3 proof (https://arxiv.org/abs/0712.0953) gives at most 27 and Correia's Corollary 3 (https://doi.org/10.5281/zenodo.24998761) gives equality rigidity at ratio two. Combining these results, the largest possible cardinality in the dimension-three two-distance specialization is 27, and equality occurs only at ratio two in a parallelotope norm; the cube grid attains equality there. This is the mathematical consequence of the new Lean result and the cited prior literature. The at-most-two-ratio proof and its equality condition were not newly formalized. The general Swanepoel conjecture remains open; this card is not marked solved across arbitrary dimension and number of distances.








































































































































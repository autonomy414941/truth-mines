# Gaussian polynomial unlinking (U-conjecture)

Status: open

**Target.** For real polynomials f,g of a standard Gaussian vector,
does independence imply that they depend on disjoint blocks after an
orthogonal change of variables? See [Hong and Hu, §1](https://arxiv.org/abs/2012.14568).
Aim first at all homogeneous polynomials of arbitrary degree in
three dimensions, beyond the known two-dimensional case.

**Prior argument checked.** [Zinger and Linnik, Theorem 2](https://www.mathnet.ru/eng/dan33365)
give orthogonal extreme directions reducing the two homogeneous
statistics to (X,W) and (Y,W) with X,Y,W independent standard
normals. This leaves an actual shared coordinate. [Hargé](https://doi.org/10.1016/j.anihpb.2004.05.005)
uses convexity and Hong–Hu use even quasi-convexity.

**Lean, first turn.** [Ready PR #739](https://github.com/tomato414941/truth-mines/pull/739)
proves the full three-dimensional homogeneous result in
`TruthMines.Unlinking.homogeneous_unlinking`, with actual standard
Gaussian, Mathlib independence and a pointwise orthogonal change of
coordinates. Build, compiled audit, static checks passed. If the binary form f of degree d uses
both variables essentially, the negative moment of order 1/d is
finite by splitting into two bounded affine charts, since each root has multiplicity <d.
Conditional on W=w, change variables X=wt. This expectation is
the integral of |f(t,1)|^(−1/d) against the weight exp(−w²t²/2)
times the normalizing constant, hence strictly decreasing in |w|.
The analogous function for g is also strictly decreasing. Conditional
independence and strict positive covariance contradict independence.

**Lean, first turn.** The extreme-direction reduction now checks
from independence in three dimensions. At a unit peak v of |f|,
U(x)=|f(x)/f(v)|^(2/d) ≤ ‖x‖². The expectation of the tilt
exp((1−1/R²)U/2) is at most R³ by dilation. Weight also by
g⁴/R⁴ and translate x=Rv+y. Independence bounds the integral
by E(g⁴)/R. But at each y the tilted density stays bounded below
as R grows, by quadratic contact on the line v+ty (the polynomial
‖v+ty‖^(2d)−(f(v+ty)/f(v))² has a double zero). A varying
polynomial in R then gives a positive lower bound, contradicting
a.e. subsequential convergence to zero. Continuity extends
invariance to all y. Swapping the roles gives orthogonal peaks.

**Literature caveat.** The [Zinger 2017 abstract](https://doi.org/10.3103/S1066530717020053)
mentions a related theorem about continuous homogeneous statistics
but does not state it. Full scope and all older book cases unverified.
No matching theorem found in accessible sources.

**Remaining problem.** Arbitrary inhomogeneous forms, or the full
homogeneous case beyond three dimensions. In the latter the shared
block can have dimension two or more. At fixed direction of W the
same radial monotonicity works if the moments are integrable. But
the angular dependence can destroy the positive covariance (even
unlinked examples can have an orthogonal split within W). A possible
intermediate target is to exploit additional independent peak
directions if their span removes all but one shared coordinate,
with higher-dimensional integrability now requiring separate care.


## One-sided diagonal and quadratic branches
**Hand proof sketches, not Lean or novelty claims.** If f is an arbitrary quadratic polynomial (linear term and both eigenvalue signs allowed), independence keeps the L2 norm of g fixed under the exponential tilt exp(s f). In standard Gaussian coordinates the variance in an extreme nonzero eigenspace tends to infinity at that extreme eigenvalue's pole. If g has degree m>0 in those coordinates, its highest block-degree coefficients in the tilted standardized coordinates scale by the mth power of that standard deviation; the other coordinate affine maps have finite invertible limits. The exploding mean does not affect this highest block degree. Finite-dimensional equivalence of coefficient and Gaussian L2 norms contradicts a fixed L2 norm. Integrating out this block then gives the same tilt identity for the remaining quadratic, allowing induction for both signs. A remaining linear direction in the kernel gives a Gaussian mean shift, whose highest power similarly rules out dependence. Comparison: Good (1963) treats both statistics quadratic; need check older unlinking literature for only one quadratic.

For homogeneous orthogonally diagonal f=sum a_i X_i^d with d>2, the axes attaining maximal |a_i| are peak directions. The #739 tilt/Fatou peak argument extends to any finite Gaussian dimension by using an even power of g exceeding that dimension, so g ignores one such axis. To cancel the independent summand from the joint characteristic-function identity, its characteristic function is analytic on each real half-line: separately rotate the two half-ray integrals by a sufficiently small signed angle (less than pi/4 and pi/d), using Gaussian decay on the intervening arc for real t and the monomial decay in a complex neighborhood of any nonzero real t. The result is nonzero on a dense set by analyticity and continuity at zero. Cancel there and extend by continuity, then repeat for the remaining diagonal terms. These cases do not settle spectrally indecomposable homogeneous forms whose peak directions fail to span their essential variable space. Next check older sources and seek a way to exclude essential nonpeak directions without assuming an orthogonal decomposition.


**Mixed-degree orthogonally separated first polynomial (hand proof).** The previous homogeneous diagonal branch extends to f=sum P_i(X_i) for arbitrary univariate polynomials P_i. If d=max degree is >2, flip f's sign if needed so its leading form attains its maximal absolute coefficient in the positive direction. For u->infinity choose x_u of minimum norm R in f>=u. A coordinate-axis comparison and uniform lower-degree error show that all limiting directions maximize the leading form positively, hence are coordinate axes for d>2. Select one limiting signed axis i. The boundary is active and its gradient has radial component of order R^(d-1), hence the Lagrange multiplier in x_j=lambda P_j'(x_j) is O(R^(2-d)). For j not i, x_j=o(R), so the derivative bound C(1+|x_j|^(d-1)) and absorption give x_j=O(R^(2-d)). Moving slightly outward along the signed i-axis by distances in [1/R,2/R] gains order R^(d-2), allowing the other coordinates to range over any fixed bounded box. This box has Gaussian mass at least c R^(-1) exp(-R^2/2), while the probability of f>=u is at most the Gaussian radial tail O(R^(n-2) exp(-R^2/2)). If g has positive degree in coordinate i, choose the fixed box where its top coefficient in i is bounded away from zero. A high even conditional moment of g then diverges, contradicting independence. Remove the independent P_i(X_i) summand by characteristic-function cancellation and induct. The half-ray rotation works for general P_i as well: along the real-parameter contour arc the lower-order factor loses only O(angle times radius^(d-1)) in real exponent, dominated by the leading term of chosen sign; Gaussian decay is uniform. The final d<=2 case is the quadratic tilt. For a quadratic after eliminating one block, actual independence of the residual follows by cancellation of the removed Gaussian quadratic block's nonvanishing characteristic function, equivalently analytic continuation of its remaining tilt identity. Full unlinking still requires treating nonseparable forms. Novelty and machine checking not completed.

---

[Argument, indefinite-peak obstruction and next order] Let independent standard Gaussians W,X,Y and f=W^4+W^2(X^2-2Y^2), g=XY. The only maximum absolute directions of f on the unit sphere are +/-W. The transverse limiting conditional law as f tends above a high threshold is Gaussian with variances (2,1/2), so the limiting distribution of g agrees with its original one despite dependence on the transverse variables. Indeed Cov(f,g^2)=-2. This rules out using only equality of the leading conditional law to force unlinking at indefinite peaks. For r=sqrt(u), D=X^2-2Y^2, the threshold for W^2 is S=sqrt(r^2+D^2/4)-D/2. Mills expansion gives the conditional weighting relative to the original law proportional to exp(D/4) times [1+(D/4-D^2/16)/r+o(1/r)]. One can make this uniform on |D|<=r^(1/4); outside, the Mills ratio is bounded by C sqrt(1+|D|) exp(D/4) and the tilted Gaussian gives exponential tails. In that tilted law Cov(g^2,D)=2 and Cov(g^2,D^2)=28, giving next conditional second-moment coefficient -5/4. This motivates using next orders for general indefinite peaks; it establishes neither their general noncancellation nor unrestricted unlinking. No PR.

---

[Argument, indefinite transverse form with one radial coefficient] For m>=2 let f=W^(2m)+W^(2m-2)Q(X), Q a transverse quadratic (linear and constant terms allowed), with largest eigenvalue of its quadratic part <m. For R^2=W^2+|X|^2 the binomial inequality and completion of squares give f<=R^(2m)+C R^(2m-2). Thus f>=u requires R^2>=u^(1/m)-C', whose Gaussian tail is bounded by a polynomial times exp(-u^(1/m)/2). In any fixed transverse box, W^2 in a fixed-width band starting at u^(1/m)+C'' certainly lies in the event, with mass bounded below by a reciprocal polynomial times the same exponential. If g has positive W-degree, choose such a box on which its top coefficient does not vanish; arbitrarily high even conditional moments then contradict independence. Thus g depends on X alone. For any bounded h(g), expand Cov(f^k,h(g)) by independence of W and X. Induction eliminates the terms of Q-degree below k, and its top coefficient E[W^((2m-2)k)]>0. Hence Cov(Q^k,h(g))=0 for all k. The quadratic Q has a moment generating function near zero, so the analogous signed finite measure weighted by h(g)-E h(g) is determined by these moments and vanishes. Thus Q and g are independent. Apply the one-sided quadratic tilt argument to unlink Q from g in the transverse space. This yields perpendicular supporting subspaces for f and g in the stated coupled, possibly indefinite family. General independent polynomials need not have a single radial coefficient, and are not covered. Hand argument only; no novelty or Lean claim and no PR.

---

[Argument, non-isolated peak block] The preceding coupled-family proof also holds for a nonzero-dimensional Gaussian block W of arbitrary dimension, with R=||W||^2 and f=R^m+R^(m-1)Q(X), unchanged eigenvalue hypothesis. The radius bound uses R in place of W^2. If g has positive total W-degree, its highest homogeneous W-component is bounded away from zero on some fixed angular open subset and transverse box. Restricting R to a fixed-width interval above u^(1/m)+C leaves that angular subset with positive fixed probability. The chi-square radial polynomial factor and the ratio to the full-dimensional radial tail are absorbed by sufficiently high even conditional moments. Thus g ignores the whole W block; the moment induction uses E[R^((m-1)k)]>0 and finishes as before. This handles non-isolated spherical sets of peak directions in this radial family, not general peak manifolds or multiple unrelated quadratic coefficients.

---

[Argument, when the radial coefficient has odd symmetry] Suppose the already isolated W block is symmetric under W -> -W, P is even, A is odd and nonzero, and f=P(W)+A(W)Q(X) is independent of g=g(X). Conditional even moments and triangular elimination give independence of |Q| and g, using the moment generating function near zero of the symmetrized quadratic law. For positive semidefinite Q with a positive top eigenvalue, the positive tilt dominates E cosh(tQ) at its pole; nonnegativity in the cosh identity for g^2 bounds its positive-tilt norm and excludes g dependence on the top eigenspace B. Factoring B out now gives M_B(t) Delta(t)+M_B(-t) Delta(-t)=0, where Delta(t)=E[(g^2-Eg^2) exp(t Q_rest)]. The rest is analytic across both top poles. If B has a nonzero linear term, the positive pole has exponential growth and no finite-order zero of Delta can cancel it. If B has zero linear term but odd dimension, the half-integer singular order similarly cannot cancel against the analytic other summand. In either case Delta vanishes identically and the ordinary quadratic tilt argument excludes the remaining shared coordinates. The even-dimensional centered top block has only an integer-order pole and is not resolved by this argument. Excluding dependence on W is a hypothesis here; no general claim or PR.

---

[Argument, completing many odd-coefficient cases] After |Q| independence, the signed measure E[(g^2-Eg^2)1_{Q in dq}] is odd under reflection. If Q is bounded below it is compactly supported. Its entire Laplace transform equals M_Q(t)R(t), where R is rational by the Gaussian tilted polynomial moment formula. A nonzero rational function cannot cancel exponential or half-integer singularities at real poles. When all such singularities are absent, M_Q is exp(c t) times rational; entirety forces the rational product to be polynomial, bounded on the imaginary axis and zero at zero, hence identically zero. Ordinary quadratic tilting then unlinks. For general Q the cosh identity gives M_Q(t)R(t)+M_Q(-t)R(-t)=0, so a nonrational quotient M_Q(t)/M_Q(-t) likewise forces R=0. Odd differences of multiplicities at opposing eigenvalues, unequal opposing linear squared norms, or a nonzero completed-square constant each force nonrationality. In the exactly sign-symmetric case M_Q(t)=M_Q(-t), both nonnegative tilts separately have bounded g L2 norm approaching the top poles. Remove both top opposing eigenspaces; their symmetric contribution factors and induction continues, finishing with any kernel linear Gaussian by the two mean shifts. The unresolved quotient case is an unbounded-both-ways Q with nonconstant rational quotient (even unbalanced multiplicities). These results assume the W block was already excluded. No full formal proof or PR.

---

[Argument, rational nonconstant quotient] Assume M_Q(t)/M_Q(-t) is rational. At the first positive pole, the relative weights of the positive and negative quadratic tilts can differ by only a fixed polynomial order in distance to the pole. The cosh identity applies to g^(2k) for every k. If g has positive block degree d in either maximal absolute eigenspace, its highest coefficients in the tilted standardized coordinates force its even moment to grow at least as the pole distance to power -kd. Taking k large defeats the fixed weight loss and rules out dependence on both maximal opposing blocks, not merely the dominant one. If every opposing multiplicity difference is divisible by four, the removed pair's rational quotient is an even power of (1+2 lambda t)/(1-2 lambda t); the opposing linear norms already match by rationality. These quotients remain positive on the real line beyond their poles. Continuing the factored cosh identities and clearing removable poles then allows the same nonnegative comparison at each remaining eigenvalue, and finally at any Gaussian linear kernel via mean shifts. Thus this subcase of rational nonconstant quotient also unlinks. Sign changes after removing pairs whose multiplicity differences equal two modulo four remain an obstruction; no complete general theorem or PR.

---

[Argument, bounded-indicator treatment of a sign reversal] At a subsequent positive pole, suppose the factored signed ratio of the two *normalized* remaining tilted contributions tends to a finite nonzero limit different from -1. In each sign, if g involves the diverging eigenspace then the top block-degree polynomial after standardization implies |g| tends to infinity in probability; otherwise its laws are tight. Apply the analytically continued relation for bounded indicator 1_{|g|<=L}, first approach the pole and then let L tend to infinity. The limiting centered probability is -1 in an escaping sign and 0 in a tight sign. A nonzero finite ratio rules out just one escaping sign; two escaping signs would require ratio -1. Thus neither sign escapes. In particular if exactly one opposing pair was imbalanced and all remaining pairs are symmetric (and the global quotient is rational), the removed imbalance contributes an absolute ratio different from one at all later finite positive poles, so even an imbalance congruent to two modulo four can be handled. A ratio tending to -1, zero, or infinity at a subsequent pole may still allow cancellation. This concerns the already isolated odd-coefficient branch, not general Gaussian unlinking.

---

[Argument, unconditional source for the odd-multiplier branch] For m>=2, take f=W^(2m)+W^(2m-3)Q(X) with Q any quadratic. With R^2=W^2+|X|^2 and |W| sufficiently large, the gap R^(2m)-W^(2m) >= m W^(2m-2)|X|^2 absorbs the quadratic and linear transverse terms, leaving f<=R^(2m)+C R^(2m-2). For bounded W the same follows after increasing C since the transverse growth is at most quadratic. On a fixed transverse box the positive-W band W^2=u^(1/m)+O(1) of fixed width is contained in f>=u. The prior high-even-moment argument therefore excludes W from g without an extra assumption. The odd multiplier then gives |Q| independence, so the previously handled classes of Q yield full orthogonal unlinking for this coupled odd family. The general two-sided, multiple-imbalance rational quotient remains unresolved; no PR or machine-checked theorem.

---

[Argument, exact pole-order obstruction after sign reversal] At a later positive pole t0 set e=t0-t>0. In each sign, express g in fixed standard Gaussians using the corresponding normalized remaining tilt. Its coefficients are convergent Laurent series in sqrt(e): blowing-up means have order at most e^(-1), standard deviations order e^(-1/2), and all other affine maps have finite analytic limits. If g uses that sign's diverging block, the highest block-degree coefficient survives and forces a strictly positive maximal pole degree p/2; after multiplying by e^(p/2), the limit is a nonzero polynomial. The centered 2k-th moment has pole order kp, with strictly positive rescaled limit. If g ignores the block the moments stay bounded. The ratio of signed normalized tilt weights is rational in t under the standing rational-quotient hypothesis, so its pole or zero has fixed integer order. One positive pole degree cannot balance bounded moments at arbitrarily large k. With two positive pole degrees, cancellation for every k forces the degrees to agree and the ratio to have order zero. Thus a zero or pole of the normalized ratio is not an escape. The earlier bounded-indicator argument leaves only a ratio tending to -1 with both signs escaping at equal degree. In that case their rescaled limit laws must be identical: apply the bounded-test signed identity at each e to h(e^(p/2)g), for any bounded continuous h, and pass to the limit. These conditions are necessary, not sufficient, and the resonant case and general multi-coefficient unlinking remain open. No machine verification or PR.

---

[Argument, explicit realizability of the pole resonance] Take independent standard Gaussian blocks A in dimension 2, B in dimension 4, and scalars X,Y. Let Q=(5/4)||A||^2-2||B||^2+X^2-Y^2 and g=XY. The quotient of the previously eliminated A,B factors is ((1+5t/2)/(1-5t/2))*((1-4t)/(1+4t))^2, which equals -1 at the next positive pole t=1/2. Both normalized remaining tilts have the same full law of g at every |t|<1/2: it is the original law scaled by (1-4t^2)^(-1/2). Hence the pole degree and rescaled limit laws agree exactly as required by the necessary resonance tests. Nevertheless independence fails: the second moment under both remaining tilts equals (1-4t^2)^(-1), and the factor quotient is not identically -1, so the centered signed identity cannot hold on an open interval. More generally, this exact comparison excludes every nonconstant g supported only on the last centered opposing eigenspaces and bihomogeneous of equal degree in the two blocks. This is not a counterexample to unlinking; it shows that the pole-limit tests alone do not rule out the last obstruction. A proof for the general resonant case needs information about the signed identities in a neighborhood, beyond the common leading law. No PR or machine-checked claim.

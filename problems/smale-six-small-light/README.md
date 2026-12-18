# Small-light planar six-body finiteness

Scope: physical fibres at fixed primaries, with three sufficiently small positive additional masses. Full Smale 6 remains open.

Public work: https://github.com/tomato414941/truth-mines/pull/526 (Draft; analytic claims await review). The explicit isosceles primary interval is 1/65536 <= c <= 262144; endpoint tails are non-effective and are not known here to join it.

## Latest check

For n >= 2 collinear primaries, a massless test has exactly n+1 axial sites and one reflected off-axis pair, all with nonsingular restricted Hessian. An elementary proof adjoins the zero-weight test to the weighted inverse-cube Laplacian. In adjacent-gap coordinates the off-diagonals are negative whenever the relevant exterior sum of masses is nonzero. The positive location-gap vector is at eigenvalue Lambda. If the test is interior, Perron theory makes this the simple least eigenvalue on gaps; if the test is exterior its gap row has diagonal W and a strictly negative coupling to primary gaps, giving W > Lambda directly. Thus at every axial test its transverse Hessian Lambda-W is negative and its horizontal derivative Lambda+2W is positive. Off-axis, use coordinates (x,v) with v=x^2+y^2: the restricted potential becomes a linear term plus a positive sum of strictly convex inverse-square-root functions of affine squared distances. The Hessian is positive definite in these coordinates; strict convexity on v>x^2 gives uniqueness in each half-plane. Coercivity and the negative axial transverse curvature give existence. This check supports removing some redundant certificate branches, but not removing the off-axis Hessian simplicity test.

This was not submitted as a new theorem: Palmore's related continuation count is n!(n+3)/2, https://doi.org/10.1007/BF01230656 . The exact literature overlap still needs full-text review. Next target: distinguish repeated from merely nondegenerate eigenvalues at the off-axis test site for unequal-endpoint Euler shapes, or close an effective isosceles tail without relying on numerical thresholds.

## Positive-weight anisotropic triple

Draft PR 526 now has an independent rational replacement for the monodromy step. For two distinct positive stiffness eigenvalues and three fixed positive weights, the trace/determinant conic has Laurent coordinates s_e and commutator coefficients g_e. Put A_e=g_e^3/s_e^2. The necessary equation (sum A_e)^3-27 times the product A_e=0 is nonzero by a pole at an edge-coordinate zero; its total pole order is at most 42. This bounds the labeled physical limiting triples by 168 noncollinear, 180 with collinear. It proves complex isolation for the relevant branch but does not bound the full six-body fibre. Replayed the symbolic identity and submission gate. The prior-art scan was partial; no sharpness or priority claim. Next: extend this exact simplification to the zero-weight charts or pursue the remaining effective primary tails.

## Sharp two-positive/one-test boundary count

Draft PR 526 now sharpens the positive-definite anisotropic zero-weight boundary chart. Normalize binary separation and axial stiffness to one. At a nonaxial test point the inverse-cube distances are affine in x; the distance-difference equation has a third derivative of strict sign, so there are at most three nonaxial abscissae, hence at most nine physical test positions with the axial three. Equal binary and transverse stiffness two attain nine, certified by rational comparisons. The balanced pair counts are five, nine, seven with thresholds at its exterior-axis inverse-cube sum and at eight. Local complex isolation holds even when an axial Hessian is singular. This is not a bound for finite positive six-body masses. Exact witness replay and static gate passed, prior-art scan complete with no upstream match; no priority claim. Remaining routes: effective isosceles tails, unrelated unequal primaries, or review of the aggregate six-body charts.

## Exact unequal-weight test thresholds

Draft PR 526 now gives the full physical count for the anisotropic two-positive/one-test boundary, for all positive source weight and stiffness ratios. The three axis inverse-cube sums W_L,W_M,W_R determine the exact count 3+2[eta>W_L]+2[eta<W_M]+2[eta>W_R]. Both exterior sums are strictly between one and four; the middle sum is greater than four and at most eight. Thus stiffness ratio four has nine test positions for every positive binary mass ratio. All off-axis sites have nonsingular Hessian, and the exterior threshold is higher on the lighter-source side. Exact rational replay and static gate passed; prior-art report returned two unrelated numbered-reference matches. No result about the number of full six-body configurations or new overall mass coverage is claimed.

## All positive Euler primary triples

Draft PR 526 now proves that every restricted equilibrium of any three positive Euler primaries has a regular Hessian with distinct eigenvalues. Off-axis, the scalar hypothesis fixes the first two inverse-fifth weighted moments; the exact horizontal equation equates two different weighted barycenters. In one range a covariance sign contradicts that equation, and in the other the Euler gap multiplier is strictly too small. Two integer polynomial coefficient replays cover all admissible parameters, including seams. On-axis, the mass-zero gap matrix comparison gives the strict transverse sign. Exact replay and static gate passed; live prior-art hits were unrelated and no priority claim is made. This isolates the Euler heavy limit within the small-light candidate, not the full six-body problem. Equilateral heavy limits remain a separate branch.

## Global scalar-Hessian classification for the equilateral heavy limit

Draft PR 526 proves that a scalar restricted equilibrium of positive equilateral primaries has two equal distances and thus two equal primary masses. The all-distinct case reduces to an octic; exact discriminant and unsquared force signs reject every physical candidate. The complete axis replay leaves precisely the three previously treated ratios. The Euler result and the scalar addenda therefore require no extra repeated-eigenvalue exclusion away from the equilateral determinant-zero locus. That locus still requires singular charts. Both exact replays and the static gate passed; complete live screen gave no upstream match. No claim of full six-body finiteness.

## Actual nonsymmetric fold arc

Draft PR 526 extends the certified symmetric primary fold along a real-analytic arc of distinct positive masses. A curved stiff critical graph is allowed: a mass-weighted quadratic estimate absorbs the relative stiff displacement even at vanishing pair fractions, and monomial stiff test scales keep the far soft-pair equations analytic. The soft outer triple argument uses weighted pair means and the positive coalesced response. Both exact algebraic replays and the static gate passed; the full analytic draft still needs review. The result is pointwise on an arc germ, not the full determinant-zero locus or the all-positive-mass six-body problem. A next route is to replace the soft-pair response sign conditions by strict log-gap convexity after solving the force difference for the unweighted midpoint; this route is not yet proved.

## Ordinary folds without response conditions

Draft PR 526 now removes both first-order mass-response hypotheses at a unique ordinary restricted fold whose other sites are regular simple. The soft pair with a separated singleton is isolated by strict convexity in log gap after subtracting its two force equations. When all lights approach the fold, a short outlying pair is allowed and resolved in two scales instead of excluded by positivity. The inner dominant-pair case also needs no sign. Exact algebra and scale replays and static gate passed, but the analytic preprint remains Draft. This is a criterion for each fixed qualifying primary triple, not a new restricted cusp classification or an all-positive-six-mass result. The next step is to match all remaining cubic restricted cases to the certified symmetric pitchfork or construct a sign-independent cubic chart.

## Pointwise small-light candidate for every fixed primary triple

Draft PR 526 now assembles the candidate for any fixed positive three primary masses and every sufficiently small positive triple of light masses, without restrictions on their ratios. The remaining order-three restricted site has been localized by exact two-variable dyadic intervals, using the published global restricted derivative and connectedness classification. The unique retained zero is the already treated symmetric pitchfork; a singular site at any other primary triple is an ordinary fold. The exact replay used 38,872 terminal boxes and a strict injectivity bound, and the static gate passed. The full analytic small-light proof still needs independent review. There is no effective uniform threshold, no result for arbitrary positive six-body mass vectors, and no priority claim over the historical many-small-mass literature.

## A comparable soft triple with moving primaries

Draft PR 526 now handles an actual moving-primary branch near a simple restricted fold. If the soft unfolding is at most the square root of the total trailing mass and all three lights have comparable soft outer distances, the scale is the fourth root of total light mass even at zero limiting fractions. The ordered quadratic central fibre is isolated by rational gap elimination; its squared term has a strict pole-order separation. A rationally verified nondegenerate model at positive equal light fractions gives an actual lifted branch for varying primaries. Exact symbolic replay and static gate passed. The existing fixed-primary candidate remains Draft and the moving result is only one window and chart: nested distances and outside-window rates are open. Next: use the quadratic model to resolve nested moving-fold limits, or independently audit the earlier scalar and cusp charts.

## A uniform one-sided window near an ordinary fold

Draft PR 526 now treats all three-light allocations near a fixed ordinary restricted fold with otherwise regular simple sites, uniformly for primary masses with unfolding g bounded below by minus a fixed constant times the square root of total light mass. In nested soft outer clusters the group scale remains the fourth root of total light mass. The only vanishing inner soft derivative gives a secondary ordinary fold with curvature four times the primary quadratic coefficient; strict log-gap convexity then isolates the pair. A projected mean bound excludes all fold clusters at large positive unfolding. Exact algebra replays and static gate passed; analytic proof remains Draft. The deep negative regime, where the two new restricted sites separate much farther than the fourth-root light scale, is the next unresolved moving-primary regime. The live screen was incomplete at the code-search venue; published primary sources were compared.

## Uniform neighbourhood of an ordinary fold

Draft PR 526 now treats the deep-negative unfolding left by the one-sided window. The lights split into at most two restricted branches; the positive branch has a regular one-dimensional linear soft limit at its new mass scale, and the negative branch has only stiff relative charts. The nested effective soft derivative cannot vanish on the positive branch. Combined with the earlier window, this supplies a common small-light threshold for a whole neighbourhood of a primary triple with one ordinary restricted fold and otherwise regular simple sites, without a light-ratio restriction. Both exact scale and normal-matrix replays and the static gate passed. The analytic proof remains Draft; the live prior-art screen was incomplete because of GitHub search limits. Moving cusp and moving scalar-Hessian cases are separate, and no all-positive-six-mass claim is made.

## Moving scalar primaries: harmonic charts

Draft PR 526 extends the angular isolation charts to primaries approaching any scalar-Hessian ratio at unrestricted rates. Parity, the angular quadrupole and the edge moment derivatives handle pairs and triples away from the weight vertices; the coorbital pole and gap arguments plus the radial charts handle separated and radial vertex limits. A simple leading tangential torque root also remains regular. The remaining vertex case is mixed leading anisotropy plus cubic torque with a multiple tangential zero. An exact equal-primary combination exhibits a triple zero, so it cannot simply be assigned to the fixed-scalar simple-root proof. Two exact harmonic replays and the static gate passed; the live screen was incomplete at GitHub search venues. No full moving-scalar uniformity, moving cusp result, all-positive-six-mass finiteness, or infinite-fibre example is claimed.

## Uniform neighbourhoods of the scalar restricted sites

Draft PR 526 closes the last tangential multiple-root chart. Mixed angular torque has zeros of order at most three, by exact unequal-primary coefficient bounds and the curvature identity for the second harmonic. Double roots use log-gap coercivity. Triple roots use a mass-based cubic scale and a degree-fifteen eliminant at nonzero gap; further subcollisions have only simple or double roots by the maximal normalization. Together the charts give a common small-light threshold near each of the three scalar primary ratios, without relative light-mass hypotheses. Exact replays and the static gate passed, and the live prior-art screen completed. The analytic proof remains Draft. Uniformity is now a candidate on compact positive primary sets excluding the moving restricted cusp; the moving cusp itself and unrestricted positive six-body masses remain open.

## Restricted-site classification repair and next audit

Draft PR 526 replaces the inconsistent published FTZ middle-region record with a reproducible ordered-arc proof. Using the Barros–Leandro position-space connected curve result, an independent dyadic run (54,567 terminal boxes, maximum depth 40) proves the radial crossing sign and mass-order inequalities; strict monotonicity then gives at most one singular site for each labelled primary mass ratio. Only the previously certified cubic cusp remains, with all other singular sites ordinary folds. All moving-cusp allocations have draft continuation proofs; the new certificate and the joint analytic charts still need independent audit and are not Lean-verified. Next action: replay the certificate independently and audit the scaled error absorption and fixed-mass annulus on the last nested charts; do not promote the PR until those checks are complete.

Author audit of the late moving-cusp charts checked the normalized projection defect, collapsing outer Taylor factors, and the fixed-mass annulus with vanishing fractions. The exact algebra fixtures now run together in the draft; they pass, but are not an independent review or a proof of analytic error estimates. The next step is independent review of these charts and the ordered-arc replacement; keep the candidate in Draft.

## Boundary regimes for the six-body problem

The fork backup at 3463b5b52 closes the distinct-site mixed-phase
quotient coverage in the one-primary five-site angular problem.
The new ordinary and reciprocal panels completed 171,095 and
14,731 tests; a rational cover checker confirms 21 central
panels and 105 elementary cells. Separate exact Taylor/Cauchy
certificates close the negative corner and reciprocal degree-drop
windows without floating-point subdivision. In the reciprocal
chart the real energy factors by u^3-conj(u)^3 with nonzero
cofactor; an energy zero there forces d real.

The certificate is author-replayed; independent audit of the
physical-fibre reduction, signed pole classifications and
boundary transfer remains. Its scope is not arbitrary positive
six-body finiteness, and the positive interior remains open.
Next audit those reductions and the archived component replays
before deciding whether a boundary-level claim meets the Ready
bar. Existing Draft #526 was not updated.

Backup 2e12b0021 records the author argument transferring complex angular isolation to distinct-site physical fibres. Exact relative torques have the required factor of total satellite mass, the radial block is invertible, and complex isolation persists without an angular Hessian assumption. Combined with the older coalescence and support charts, this would give a uniform one-primary mass threshold by compactness. The older charts and physical pole reductions still require independent audit; no result for the positive mass interior or Ready PR is claimed.


Vertex-tree audit (argument): for any node of mass M and diameter D, let F be the exterior residual field and L bound its secants on the node. The mass-weighted covariance identity equates the internal virial sum of m_i m_j/r_ij to (1/M) times the sum of m_i m_j times the position-force secant dot products. Hence M <= L D^3, with no lower bound on the individual fractions: the same positive sum of pair mass products cancels. For a collision child in a radial parent whose normalized diameter-scale positions are separated outside the child, the exterior secant is bounded by an O(1) field plus parent mass over parent length cubed. The shrinking relative diameter then forces the child fraction to vanish. This argument does not force vanishing fractions below a tangential parent, where a positive-fraction radial child can occur. Still to verify: uniform holomorphic scale-tree assembly, especially those transitions, and independence of its limiting triangular blocks.


Vertex relative-row audit (argument; backup acda8dc9d): subtracting a node-centre evaluation from a separated ancestor interaction factors the child/ancestor length ratio before row normalization. Mean cancellation and this factor give bounded analytic coefficients and the triangular direction of the limiting blocks, including tangential-to-radial transitions with a positive child mass fraction. This argument is conditional on the scale tree and regular coarse shapes. Next verify their exhaustiveness and the inherited angular stiffness for arbitrary physical sequences. Independent audit and a machine-checked boundary theorem remain outstanding.


Scale selection audit (argument; backup 087c6a4e2): after initial compactness, the one-source angular slopes are 9/4 and -7/8. Coarse radial mean rows distinguish radial from oversized soft diameters; for an oversized soft node the torque bounds force its scale to be (m/S)^(1/3). Comparing both extreme angular rows gives positive stiffness even when their fractions vanish. A separated tangential sibling adds a nonnegative 2 b/gap^3 to the child stiffness, so recursive soft descendants do not introduce a zero angular derivative. This supplies an author audit of the vertex scale choice, not an independent audit or a whole boundary theorem. The next scope-critical inputs are compactness and the other normalized-weight faces.


Compactness dependency checked (argument; backup f079e03a6): by projected gap means, the diameter is bounded by (n-1)(M/lambda)^(1/3); the weighted virial bound applied to a separated radial cluster gives a positive distance from any mass bounded below, uniformly in the small mass ratios. The initial sites are therefore on the unit circle by weighted force cancellation. This also matches Moczurad–Zgliczynski, arXiv:2109.09110, Theorems 6 and 8 and Lemma 10; no novelty claim. Remaining one-primary audit targets are the lower-support face hierarchies and the signed angular pole reductions. Unrestricted six-body finiteness remains open.


Proper-face audit (argument; backup bbea99b4e): support-two soft groups use the vertex scale selection since the one-/two-source test roots are simple; attached clusters need only recursive radial nodes. For the support-three separate weak pair at a multiple angular test root, the proper finite projection in gap and normalized mutual coefficient has a persistent nonzero-gap witness, including at either zero pair-fraction endpoint. Thus the physical annulus has a discrete set of gap values locally. This is an author check, not an independent certificate or a finiteness result for the positive interior. Next combine the proper-face charts with an independent audit of the signed coorbital pole reduction.


Signed-pole equation audit (argument and exact symbolic check; backup 3b8c0cf31): the stationary row is the restriction of an alternating form to the two-dimensional reciprocal moment plane, yielding the signed sum of the three rational edge terms. Every stationary sign pattern can be gauged to all plus, with the real energy then in alternating edge order. Rank-one reciprocal data cannot satisfy stationarity, and the two-label phase amplitude test retains all relative signs after the gauge. Real energy follows from the physical point on the signed curve, not a bound on arbitrary signed fibres. The stronger real-trace coefficient and equal-triplet cases still need independent audit; no positive-interior result or Ready PR.


Real-trace audit (argument and replay; backup c2063f85a): the mixed divided coefficient was rederived, including its strict scale sign and the x=1 exception. The two numerical checkers that had omitted one global triplet orientation were corrected to loop independently over triplet and opposite-pair signs; the corrected real trace passed 510 tube tests and four transfers, and the secondary box also passed at its original radius. A unit-circle chord argument reduces a vanishing shape derivative to the equal-triplet case. The equality branches themselves and whole boundary assembly still need independent verification. Draft #526 was not updated; no Ready claim.


Equality branches (argument and exact replay, backup d90e65d48): the equal-pair endpoint x=1 is handled before division, reducing to the regular equal triplet. The two-equal critical-value discriminant replay again isolates the two nontrivial positive parameters, both with a strictly negative repeated-square disk. The equal-triplet discriminant replay confirms 99 negative transformed coefficients in each of four sign cases. Remaining equality audit inputs are the conjugation-equivariant reduction and the derivation of the regular-triplet cubic from a physical pole. No whole boundary Ready claim; Draft #526 unchanged.


Equality-reduction audit (argument and exact expansion; backup 6c02c94a5): in the conjugation chart the two relative-phase mixed cases are excluded by their real/imaginary axes; the common-phase quadratic coefficient has nonzero imaginary part. The regular equal-triplet cubic and cross terms agree with an independent symbolic expansion, and stationarity bounds T/s before the discriminant is applied. Together with the corrected replays and physical transfer notes, the one-primary chain is assembled at the author-review level. Independent end-to-end checking and an acceptable machine certificate remain; no Ready or interior finiteness claim.


Boundary assembly and prior-art audit (backup fa01ce021): the precise candidate gives one uniform epsilon for sum of five satellite masses < epsilon times the primary, with no ratio, symmetry or convexity constraint. The ray (1,t,t,t,2t,3t) meets both stated exclusions in Tomar's generic theorem. Liu–Liu's hyperplane-generic result, Deng–Hampton–Wang's symmetric/convex comparison, and Xiao's convex 1+4 result do not supply this quantifier. The new assembly fixes the order of independent physical, analytic and certificate checks. The best next step is an independent end-to-end audit, not another local extension. No Ready claim or positive-interior result.


Certificate arithmetic audit (backup b704738e2): the ordinary quotient's real and complex interval primitives passed 1,027,628 deterministic endpoint comparisons against binary64 values decoded into exact BigInt rationals. The reproducible differential test is an author implementation check, not an exhaustive enclosure proof, root-leaf replay, or independent review. The central remaining task is independent validation of the Rouché certificates and the physical argument, not additional sampling. No Ready claim.


Exact root-witness cross-check (author verification; backup 0ff29e75e): on the full positive collar replay, dyadic polynomial translation certified strict Rouché domination for 7,797 quotient and 13,938 reconstruction tubes. Exact affine rectangles established 22,413 pairwise disjointness tests; there were no failures. This certifies the root-count arithmetic at the checked stages rather than sampling arithmetic primitives, but the positive-moment, phase and energy tests still use the original interval checks. Other panels and the physical reductions require their own verification and independent audit. Draft #526 unchanged.


Exact physical filters (author cross-check; backup 651d29d9c): the positive collar replay now checks its nontransfer physical decisions separately in exact dyadic arithmetic, in addition to its root tubes. 3,721 ordinary filter calls (including cleared real-energy polynomials), 206 small-k threshold checks and three real-axis-anchored derivative checks all passed. The 14 earlier local transfers, real-trace exclusion and global ratio cutoff are separate prerequisites. This is not a full-domain independent review or Ready certificate; next extend exact checks to the other panels and audit the physical reduction. Draft #526 unchanged.

Exact continuation replay (author computation): the central join, including the five coarse energy proposals replaced by ten exact child exclusions, is reproduced by the checker at backup 11f0465af. On the central-left rectangle the same exact acceptance rule passed 283,719 quotient, 724,947 reconstruction, 1,069,089 separation, and 195,319 ordinary predicate checks with no failures. Its 33 transfers rely on the prior local chart near -1. Negative-join replay and end-to-end review of the physical reduction remain separate. Draft #526 unchanged; neither independent review nor a Ready claim.

Negative-join arithmetic (author replay of backup 11f0465af): all seven designated rectangles passed the exact checker on ordinary leaves. Counts across the seven runs: 171,095 visited rectangles, 477,156 quotient and 1,431,399 reconstruction root checks, 1,915,827 separation comparisons and 404,843 ordinary physical checks with no rejections. Two boxes transfer to the earlier branch chart; the arithmetic replay does not certify that chart or the excluded neighborhoods handled in the reciprocal and local arguments. Next audit the transfer and coverage plan before independent review of the physical reduction. Draft #526 unchanged.

Status: open

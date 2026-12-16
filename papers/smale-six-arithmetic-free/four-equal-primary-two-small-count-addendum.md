# Four equal primaries and two arbitrarily small masses

**Separate Draft counting candidate.** There is an \(\varepsilon>0\) such that the planar Newtonian problem with labelled masses \((1,1,1,1,\mu,\nu)\), \(0<\mu,\nu,\ \mu+\nu<\varepsilon\), has exactly **4968** central configurations modulo translation, orientation-preserving rotation, and positive dilation. Reflections and relabellings are not additional identifications. The smallness threshold is not computed and there is no lower bound on either light mass fraction. This is a different limiting chamber from the \(3+3\) theorem candidate in this Draft. The interval and symbolic inputs are reproducible; the analytic count still needs independent review, and this is not a Lean proof or a claim for all positive six-mass vectors.

The primary classification is [Albouy's four-equal-mass classification](https://perso.imcce.fr/alain-albouy/Albouy_Zygeng_ams4.pdf): square, centred equilateral triangle, concave kite, and collinear. The labelled direct-similarity multiplicities are \(4!/4, 4!/3, 4!, 4!/2\), respectively. [Moczurad–Zgliczyński](https://arxiv.org/abs/2109.09110), Theorems 6 and 8 and Lemmas 9–10, supply compactness and the collision-free restricted-limit framework with \(N=4,\ k=2\). Their continuation theorem uses fixed positive normalized fractions and a nondegenerate limiting cluster; it does not directly handle the scalar restricted site and arbitrary mass-ratio limits treated here. The accessible record of [Xia (1991)](https://doi.org/10.1016/0022-0396(91)90137-X) is not used as the exact theorem or as grounds for a priority claim.

## Exact primary and restricted input

Use the four masses equal to one. Normalize the primary radii to one for the square and the centred triangle, take the kite base as \((\pm1,0)\), and use inner positions \(\pm1\) for the collinear shape. For the kite, the apex \(A\) and inner height \(B\) satisfy the axial-force equations with
\[
 C_y=(A+B)/4,\qquad
 \lambda=\frac14+(1+A^2)^{-3/2}+(1+B^2)^{-3/2}.
\]
Their force equations use \(+(A-B)^{-2}\) at the apex and \(-(A-B)^{-2}\) at the inner point. The primary interval replay proves existence in its listed rectangle and the shape classification identifies this concave kite uniquely. The reverse base force follows by symmetry and the force sum. The replay also brackets the collinear outer radius by the two independent axial equations. The square and triangle normalizations give \(\lambda=1/\sqrt2+1/4\) and \(\lambda=1+1/\sqrt3\), respectively. For each shape the replay certifies a nonzero seven-by-seven minor of the eight-by-eight primary force derivative at fixed \(\lambda\). Rotation gives its only kernel, so the primary slice is regular.

For a massless test at \(x\), the external field is the gradient of
\[
 V(x)=\tfrac\lambda2 |x-C|^2 + \sum_{j=1}^{4}|x-P_j|^{-1}.
\]
The range and separation bounds in the replay imply all zeros satisfy \(|x|<8\) and are at least \(1/8\) from every primary. For \(|x|\ge8\) the linear force is at least \(\lambda(|x|-1)\), while the total inverse-square force is at most \(4/(|x|-4)^2\). Within \(1/8\) of one primary its force is at least \(64\), while the other primaries are at distance at least \(.9-.125\) and the linear force is at most \(2(4+1+.125)\). Thus interval clipping at distance \(1/8\) does not remove any zero. Exact bisection rejects the rest of the domain outside mutually disjoint root boxes; self-map and contraction checks certify one zero per box. The Hessian determinant never vanishes in those boxes. The discriminant is nonzero except at the square centre, known exactly by symmetry. An arbitrary exploratory decimal seed is not an existence or an exclusion assumption.

| Primary shape | Labelled primary count | Restricted points \(N\) | Sum of positive eigenvalue multiplicities \(I_+\) | Terminal boxes |
|---|---:|---:|---:|---:|
| Square | 6 | 13 | 18 | 4640 |
| Centred equilateral triangle | 8 | 9 | 12 | 2778 |
| Concave kite | 24 | 9 | 12 | 2800 |
| Collinear | 12 | 7 | 9 | 1736 |

The positive multiplicities are exact: the determinant sign at each site and the positive trace give the inertia. The square-centre scalar counts as two positive eigenvalues in the table. Run `verify-four-primary-sites.py` with the sibling dyadic library-bearing verifier. It checks the primary and test enclosures, the inertia, and the stated arithmetic.

## Exhaustive continuation, including vanishing fractions

Normalize to the chosen primary \(\lambda\) near each limiting primary shape and remove the rotational variable by a primary slice. With the heavy equations and one dependent rotational row suppressed, the reduced equations are equivalent to the full ones: the full weighted torque identity holds at every configuration, and the suppressed row is multiplied by a nonzero primary rotation coordinate on this chart. Translational normalization follows from the force sum. The exact primary rank check permits solving the heavy variables analytically, with displacement \(O(S)\), \(S=\mu+\nu\), holding the light positions as parameters. The resulting test field, for each fixed physical pair of positions, differs from its limiting field by \(O(S)\) in spatial derivatives on the relevant compact local neighbourhood. Thus an exterior-force difference has this error times the observed gap, with the same primary variables used in both evaluations.

If the light positions tend to different restricted sites, the two restricted Hessians and the primary block are invertible, giving one local continuation per ordered pair of distinct sites. No rescaling by a light fraction is used.

If both light bodies tend to the same site, let \(\delta=S^{1/3}\), \(a=\mu/S,\ b=\nu/S\), and write their positions as \(c-b\delta Y,\ c+a\delta Y\) with weighted centre \(c\). The difference equation shows \(|Y|\) bounded above and away from zero: along a subsequence the exact inverse-cube coefficient \(S/r^3\) is bounded by the exterior Lipschitz norm; any limit is a nonnegative eigenvalue of the invertible restricted Hessian in the limiting gap direction. Thus all such limits are positive. Divide the relative equation by \(\delta\); use the weighted centre equation without division. The centre has invertible limiting derivative equal to the restricted Hessian. At a site with simple eigenvalues, the central relative equation is \(HY=Y/|Y|^3\); each positive eigenvalue \(l\) has two unit directions, giving \(Y=\pm l^{-1/3}e_l\). Its Jacobian is invertible: the radial eigenvalue is \(3l\), and the perpendicular one is the other stiffness minus \(l\). These implicit continuations apply also at either endpoint of the normalized weights, since no equation here divides by \(a\) or \(b\).

At the square centre \(H=hI\), \(h=\lambda+2>0\), the quadratic potential is isotropic, and there is no cubic term by central reflection. The degree-four potential of the four primary terms has polar expression
\[
 r^4\left(\frac9{16}+\frac{35}{16}\cos4\theta\right).
\]
For example, the quartic contribution of a unit primary \(P\) is \(3r^4/8-(15/4)(P\cdot x)^2r^2+(35/8)(P\cdot x)^4\); summing over the square gives the displayed coefficients. The solved pair centre is \(O(\delta^3)\): the weighted linear displacement cancels, the first nonlinear force is cubic, and the heavy correction is \(O(S)=O(\delta^3)\). Consequently the divided relative equation has angular term, to order \(\delta^2\), equal to the tangential projection of the quartic-potential gradient at \(Y\) times \(a^3+b^3\). Corrections from the displaced primary field in the divided relative equation are \(O(\delta^3)\) by the common-field difference estimate. Radial elimination is regular at \(|Y|=h^{-1/3}\), with derivative \(3h\). The tangential equation divided by \(\delta^2\) is analytic and has central form
\[
 -4\frac{35}{16}(a^3+b^3)h^{-1}\sin 4\theta.
\]
All eight roots are simple uniformly since \(a^3+b^3\ge1/4\) on the whole closed fraction interval. This replaces the four contributions one would obtain by merely counting the two positive eigenvalues of the scalar Hessian.

Every chart has a unique physical branch per limiting solution for sufficiently small positive \(S\) and its nearby normalized fraction. The unscaled divided equations agree with the original positive-mass equations; including endpoint fractions serves only to obtain uniformity. Finitely many implicit charts and compactness of the fraction interval give existence and distinctness of the entire list for one common sufficiently small \(S\). Conversely a sequence of additional branches would have a subsequence with a limiting primary shape, assignment of restricted sites, and limiting fraction, and then one of the regular, anisotropic-collision or scalar-centre charts would give local uniqueness and contradict the alleged extra solution.

Thus the counts per labelled primary shape are \(N(N-1)+2I_+\), with four extra at the square. The sum is
\[
 6(196)+8(96)+24(96)+12(60)=4968.
\]
This argument counts labelled direct-similarity classes, not quotients by reflections or permutations among the four equal primary masses or between the two light masses.

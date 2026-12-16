# The three opposite-pair contrasts and nearby counts

**Draft refinement.** In the moving four-primary neighbourhood with two sufficiently small positive light masses, the general count lower bound improves from 4932 to **4936**, with the sharp upper bound 4968 unchanged. This lower bound is not asserted to be sharp. In the regime where the primary deviations are smaller than the cube root of total light mass, three explicit mass contrasts give the count away from their transition surfaces. In particular **4952** and **4944** are realized on explicit paths with no light-ratio restriction, in addition to the earlier 4968 and 4960.

## Three linear coefficients, not three independent locations per square

Normalize the primary mass sum to four and put \(\sigma_i=m_i-1\). The three partitions into opposite pairs on a labelled square are represented by
\[
 p_{12}=(\sigma_1+\sigma_2-\sigma_3-\sigma_4)/4,\quad
 p_{13}=(\sigma_1+\sigma_3-\sigma_2-\sigma_4)/4,\quad
 p_{14}=(\sigma_1+\sigma_4-\sigma_2-\sigma_3)/4 .
\]
Each occurs in exactly two of the six labelled squares. These contrasts are linearly independent on the sum-zero mass space, not constrained to sum to zero. In axes with the first pair horizontal, the first variation of the trace-free restricted Hessian is \(12\sqrt2\,p_{ij}\operatorname{diag}(1,-1)\). To see this, decompose the mass deviation into its even and odd parts under exchange of opposite vertices. The trace-free Hessian transforms under the half-turn by conjugation with \(-I\), hence its derivative vanishes in every odd direction. The even part on the sum-zero space is precisely the alternating pair contrast, whose derivative was evaluated by the rhombus calculation. The remainder is \(O(\|\sigma\|^2)\) on the reference square chart.

## Lower bound without symmetry or rate restrictions

In any sequence with \(\|\sigma\|/\delta^2\) bounded, \(\delta=S^{1/3}\), the normalized leading angular polynomial at each square has only its second and fourth harmonics, because the odd contribution is \(O(\delta\|\sigma\|)=o(\delta^2)\). It is nonzero and has zero mean and period \(\pi\). It therefore takes both signs in each period, giving at least four distinct exact angular roots by robust sign witnesses. If \(\|\sigma\|/\delta^2\to\infty\), take a limit of \(\sigma/\|\sigma\|\). At least one opposite-pair contrast of this unit vector is nonzero. In its two square labellings the leading second harmonic dominates \(O(\|\sigma\|^2+\delta\|\sigma\|+\delta^2)\), and gives exactly four roots. The four other labelled squares each give at least two roots by the preceding general bound. Along with the regular background count of 4920, this proves the uniform lower bound \(4920+2\cdot4+4\cdot2=4936\). A failure of uniformity would yield a sequence and one of these two subsequences.

## Count layers in the small primary-deviation regime

Assume \(\|\sigma\|=o(\delta)\) and let \(a=\mu/S,\ b=1-a\). Put
\[
 T(a)=\frac{35}{24\sqrt2}h_0^{-2/3}(a^3+b^3).
\]
Suppose each of \(|p_{12}|/\delta^2,|p_{13}|/\delta^2,|p_{14}|/\delta^2\) stays a fixed positive distance from \(T(a)\), allowing a ratio to tend to infinity. In the two labelled squares associated with a given partition, the leading angular force is
\[
 -12\sqrt2\,r_0 p_{ij}\sin 2\theta
 -\frac{35}{4}\delta^2r_0^3(a^3+b^3)\sin4\theta,\qquad r_0=h_0^{-1/3}.
\]
The remainder is \(o(|p_{ij}|+\delta^2)\) in \(C^1\): both the second-order anisotropy and the odd contribution are \(o(\delta^2)\), and the earlier analytic radial reduction gives the same uniform higher-order estimates for all mass fractions. If the ratio is below \(T(a)\), the limiting polynomial has eight simple roots; if above, it has four. The claim follows by factoring out \(\sin2\theta\) in the leading polynomial, and persists under the \(C^1\) small perturbation, including in a sequence where the contrast ratio tends to infinity. This argument does not assume exact reflection symmetry of the perturbed primaries. It does not classify the thin regions approaching a threshold without the fixed gap in the hypothesis.

Consequently the count here is \(4968-8k\), where \(k\) is the number of ratios above threshold. In particular, set \(\sigma=\sqrt S\,v\) for fixed sum-zero \(v\); each nonzero contrast then lies above threshold, and each zero contrast below it, uniformly in \(a\). The directions
\[
 (1,1,-1,-1),\qquad (3,1,-1,-3),\qquad (4,1,-2,-3)
\]
have one, two, and three nonzero contrasts, respectively, and give 4960, 4952, and 4944 distinct labelled direct-similarity classes. The four-equal direction gives 4968. These are realized values, not an exhaustive list of counts in the general moving chamber. The analytic argument remains Draft and is not Lean-verified.

# Complete mutually unbiased bases outside prime powers

Status: open

Can there be d+1 pairwise mutually unbiased orthonormal bases in complex dimension d when d is not a prime power? Concentrate first on the smallest open case d=10. A universal restriction that changes the known maximum, or a new construction outside the standard dimensions, would bear on the central question.

* Literature. [OpenAI, Family 266](https://github.com/openai/math/blob/main/CONTENTS.md#family-266) treats dimension six. [Yang et al.](https://arxiv.org/abs/2611.21188) exclude a Fourier pair or a product triple in a complete set in dimension ten. Their [dimension-seven paper](https://arxiv.org/abs/2612.23626) uses the valuations of cross-ratios. Product, Fourier and integrality assumptions on an arbitrary candidate are unavailable.
* Plan (argument to test). Treat the tensor of transition amplitudes at all pairs of bases together, and exploit the prime-power rank losses of complementary projections at primes dividing d. Seek a restriction from the full second-moment identity that couples the local degenerations across all d+1 bases. Compare the joint cost with the known complex norm as in arithmetic tensor geometry.

## Exploring a joint moment obstruction

* Literature. [Yang et al., Remark 5](https://arxiv.org/abs/2611.21188) report feasibility of a second-moment relaxation of the Fourier pair at d=10. Their [six-dimensional certificate](https://arxiv.org/abs/2611.19809) removes the Fourier vanishing assumption from the mixed-moment argument of [OpenAI](https://github.com/openai/math/blob/main/CONTENTS.md#family-266).
* Argument to test. Rather than assuming good reduction at a prime over 2 or 5, first exploit permutation symmetry and the Hilbert Gram forms of mixed characters with a shared column. Use exact tensor coefficients from products of minors to handle the large row action. For formal triples, balance the exponent rows, quotient by coordinate permutations, impose orthogonality and the design equations, then test positivity. Benchmark the resulting constraints at d=6 and in dimensions with known complete systems. Prioritize a separating functional at d=10.

## Dimension-ten numerical tests

* Computation. For a random reference basis, write g_s(v) for the mean phase character of a column of Hadamard transition s at balanced integral charge v. Form real moments of three g's at charges summing to zero, with labels all equal, two equal or all distinct. Use the orthogonality shifts, second-design singleton reductions, and transpose symmetry for single-label injective moments with at most three rows and columns. Up to total order 12 (order is sum of positive entries), numerical elimination produced 6,313 free coordinates after fixing the constant.
* Computation. Split Hilbert Gram forms by simultaneous row action using products of determinants and their polarizations. At character order three, the original mixed tests separate in d=6 with relations through order seven. Prime examples at d=5,7 pass the relevant lower-order checks. In d=10 a floating-point solution survives the mixed tests, the conditional variances within a basis, the contrasts of different basis labels, the pair harmonic bounds, and injectively sampled three-column Gram tests through total order four. See log for limits and residuals. The relaxed moments do not establish existence. Test stronger inequalities involving the sixth powers and higher three-column moments.

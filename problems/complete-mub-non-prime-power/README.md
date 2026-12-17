# Complete mutually unbiased bases outside prime powers

Status: parked

Can there be d+1 pairwise mutually unbiased orthonormal bases in complex dimension d when d is not a prime power? Concentrate first on the smallest open case d=10. A universal restriction that changes the known maximum, or a new construction outside the standard dimensions, would bear on the central question.

* Literature. [OpenAI, Family 266](https://github.com/openai/math/blob/main/CONTENTS.md#family-266) treats dimension six. [Yang et al.](https://arxiv.org/abs/2611.21188) exclude a Fourier pair or a product triple in a complete set in dimension ten. Their [dimension-seven paper](https://arxiv.org/abs/2612.23626) uses the valuations of cross-ratios. Product, Fourier and integrality assumptions on an arbitrary candidate are unavailable.
* Plan (argument to test). Treat the tensor of transition amplitudes at all pairs of bases together, and exploit the prime-power rank losses of complementary projections at primes dividing d. Seek a restriction from the full second-moment identity that couples the local degenerations across all d+1 bases. Compare the joint cost with the known complex norm as in arithmetic tensor geometry.

## Exploring a joint moment obstruction

* Literature. [Yang et al., Remark 5](https://arxiv.org/abs/2611.21188) report feasibility of a second-moment relaxation of the Fourier pair at d=10. Their [six-dimensional certificate](https://arxiv.org/abs/2611.19809) removes the Fourier vanishing assumption from the mixed-moment argument of [OpenAI](https://github.com/openai/math/blob/main/CONTENTS.md#family-266).
* Argument to test. Rather than assuming good reduction at a prime over 2 or 5, first exploit permutation symmetry and the Hilbert Gram forms of mixed characters with a shared column. Use exact tensor coefficients from products of minors to handle the large row action. For formal triples, balance the exponent rows, quotient by coordinate permutations, impose orthogonality and the design equations, then test positivity. Benchmark the resulting constraints at d=6 and in dimensions with known complete systems. Prioritize a separating functional at d=10.

## Dimension-ten numerical tests

* Computation. For a random reference basis, write g_s(v) for the mean phase character of a column of Hadamard transition s at balanced integral charge v. Form real moments of three g's at charges summing to zero, with labels all equal, two equal or all distinct. Use the orthogonality shifts, second-design singleton reductions, and transpose symmetry for single-label injective moments with at most three rows and columns. Up to total order 12 (order is sum of positive entries), numerical elimination produced 6,313 free coordinates after fixing the constant.
* Computation. Split Hilbert Gram forms by simultaneous row action using products of determinants and their polarizations. At character order three, the original mixed tests separate in d=6 with relations through order seven. Prime examples at d=5,7 pass the relevant lower-order checks. In d=10 a floating-point solution survives the mixed tests, the conditional variances within a basis, the contrasts of different basis labels, the pair harmonic bounds, and injectively sampled three-column Gram tests through total order four. See log for limits and residuals. The relaxed moments do not establish existence. Test stronger inequalities involving the sixth powers and higher three-column moments.
* Computation. The stronger order-five joint test also has a numerical solution. The 108 blocks have 247,890 upper triangular entries. In the combined relaxation the replayed linear residual was below 1e−12 and the least eigenvalue above −3e−12 in the original tableau blocks. All the stored triples pass the pair-moment Cauchy–Schwarz bounds. These are strong indications of a barrier, not exact certificates. The method that worked in dimension six appears unlikely to decide dimension ten at this truncation.
* Next. A genuinely different constraint is needed. The current model lacks four-column correlations, higher single-transition injective transpose/row-count constraints, and any coupling between the reductions at the two prime factors of ten. Do not infer nonexistence of a separating certificate in those stronger models.

## Arithmetic direction

* Source recheck. I inspected [Yang et al., Remark 5](https://arxiv.org/pdf/2611.21188#page=10) directly. It reports numerical feasibility of the second-design constraints over 3040 rays for the Fourier pair. Their [dimension-seven argument, Sections 2–4](https://arxiv.org/pdf/2612.23626) really does allow non-unit cross-ratios, separating them before taking residues. This makes an assumption of good reduction especially risky.
* Strategy (argument to test). Higher-order numerical searches appear costly after the preceding order-five tests. The chance to couple all transitions via a single lattice is the reason to revisit this problem instead of a new moment truncation. Study the order generated by the rank-one idempotents and its trace-dual using the Alpöge–Anonymous–Claude local frame estimates and scalar descent. Look for an intrinsic valuation obstruction to having several distinct prime factors, including at the bad primes. No integrality assumption on an unknown family.

## Local result and change of approach

By argument I find a contradiction for d=2m with m odd >1 if, at a place above 2, all normalized off-block overlaps can be rephased to 1 mod the fourth root of d. I kept the common lattice, binary reduction and comparison at the next order in the log. This is a genuine extra restriction I cannot infer for arbitrary bases. The following global obstruction avoids assumptions on the depths of the phases.

## Initial Galois and Hilbert-space route (argument)

Suppose 2 divides d exactly once and an odd prime p≥5 divides d to odd order. Consider d full mutually unbiased bases and one ray A unbiased to all, with every pair of marked rays having normalized overlaps b=√d times the inner product either zero or a root of unity after phasing. Equivalently all cyclic products along nonzero edges have finite order. There is no bound on the common order. This would include any complete set with only torsion geometric phases, in particular in dimension ten.

1. Put b=0 throughout each diagonal block. Choose N divisible by 8d and all orders, and let χ denote the action of cyclotomic automorphisms on √d. For any unit u mod N the matrix I+χ(u) b^(u)/√d is positive semidefinite (powers entrywise). Realize all rays in one of the full bases and take Galois conjugates. For every even r with p not dividing r, one can write r=u+v mod N in two ways with u,v units and opposite signs χ(u)χ(v). Keep all prime powers other than p fixed. At p, the quadratic character of u(r−u) takes both signs for p≥5, while the other factors agree.
2. Schur products give I±b^(r)/d positive semidefinite. Thus d²I−(b^(r))² is positive semidefinite, now with ordinary matrix square. Its diagonal at A is zero since that row sees all d² other rays. Its entire A-row vanishes.
3. For any second ray C, let γ_B=b(A,B)b(B,C)b(C,A) at common neighbors. Thus sum γ_B^r=0 for all such r. Fourier inversion implies the multiset of γ_B² is invariant under multiplication by pth roots. Lift every such orbit to one p-cycle of roots with arbitrary signs. Each cycle sum is twice an algebraic integer because p is odd. But by summing the basis expansions, sum γ_B=(d−1)√d, which is not twice an algebraic integer. This rules out the constellation.

The fourth roots of d argument alone would not have imposed this obstruction. The Galois calculation uses the volume rigidity of a saturated row in a Hilbert-space contraction and a prime filter on transition tensors. No exclusion for unrestricted phases follows yet.

## Shorter proof without Fourier inversion (argument)

The checked proof uses the sign switch for both r=2 and r=4. If z are the triangle phases, S_j the sums of jth powers, S₂=S₄=0 imply that S₁⁴ is eight times an algebraic integer. Indeed S₁²=2 times the sum over unordered pairs z_i z_j. The sum of squares of those pair terms vanishes since 2 times that sum is S₂²−S₄. Square once again. This is the first two levels of a Witt-type divisibility argument. It conflicts with S₁⁴=(d−1)⁴d².

For r=2 and r=4 one can choose two decompositions without explicit Gauss sums. Work in a cyclotomic field containing all phases and the 24th roots. Unless d is 1,2,3 or 6 times a square there is a field automorphism fixing the 24th roots and negating √d. Let its exponent be a=1 mod 24. Choose a unit k so that (k+1)/r and (ak+1)/r are both units, taking k=r−1 mod 2r and k=1 mod 3 and avoiding 0,−1,−1/a at primes ≥5. Solve u=kv and u+v=r mod N. Repeat with ak in place of k. The signs in the two products are opposite since v² acts trivially on √d.

## First checked version

Lean now proves the following. Suppose d is 2 modulo 4 and d, 2d, 3d and 6d are all nonsquares. In any complete set, through **each** ray x there is a triple from three different bases for which d^(3/2) ⟨x,y⟩⟨y,z⟩⟨z,x⟩ has infinite order. This includes d = 10. Only the d full bases outside x and that one unbiased ray are needed. The ambient complex inner product space, the orthonormal bases and x are arbitrary. No algebraicity of the vectors is assumed.

Lean check. All eleven modules built, including marked_ray_infinite_phase and complete_mub_infinite_phase. The proof uses an exact centered Gram identity in place of the first Schur bound and the first three ghost coordinates of a Teichmüller sum in place of Fourier inversion. See the log. This is a restriction on geometric phases in the original problem, not an exclusion of complete bases with arbitrary phases. Assessing prior art and extensions.

## Stronger result (Lean)

[PR 741](https://github.com/tomato414941/truth-mines/pull/741), Ready for independent review. All 13 modules built, compiled axiom audit and static checks passed. The two final declarations marked_ray_irrational_phase and complete_mub_irrational_phase quantify over all complex orthonormal bases and all roots of unity and Gaussian rationals. The earlier torsion-only version was extended in place.

Allow each normalized triangle phase to be a root of unity times an arbitrary point with rational coordinates on the unit circle, possibly different for every triangle. For the r=2 twist both exponents are 1 mod 4, so the Gaussian rational factors survive squared. For r=4 they act oppositely on i, so those factors cancel. Thus the fourth power sum of just the roots vanishes. Clear a common odd denominator n for the rational points (primitive Pythagorean triples have odd hypotenuse). The fourth power of every resulting Gaussian integer equals 1 mod 4. In the Witt calculation the fourth ghost may be any multiple of four. The first is multiplied by odd n, which keeps the contradiction.

The stronger statement excludes all globally phased Butson systems with root-of-unity normalized transitions, allowing independent rational circle factors. It does not suffice to know that the coordinates relative to a single basis are Butson. Compare [McNulty and Weigert, Problem 1.1 and §§7,9](https://doi.org/10.22331/q-2026-04-01-2051) with [Kharaghani et al., §2](https://hrcak.srce.hr/file/450588). Arbitrary phases remain open. The obstacle to dropping the hypothesis is that arbitrary algebraic phases need not stay on the unit circle under conjugation, and even in an abelian field their conjugates need not factor with opposite products on the scale. The full existence question is parked.

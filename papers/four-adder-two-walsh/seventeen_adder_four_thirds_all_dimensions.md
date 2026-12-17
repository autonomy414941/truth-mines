# Seventeen iid summands: order four thirds, all dimensions

For seventeen iid samples from any common probability law on the binary n-cube, their coordinatewise integer sum has order-4/3 Rényi entropy at most the fair cube's value, for every dimension n. A non-explicit open interval of orders containing 4/3 also works. This treats a fixed arity of [Gu, Conjecture 5.4](https://arxiv.org/abs/1809.07364); it is not a general-order or general-arity result. Independent review remains pending.

## Exact mean contact

Use the eight moments and positive Radau construction of the sixteen-adder note, now with h=17. The two symmetric off-axis rings have (total mass, squared radius, cosine of twice the offset from the imaginary axis)

- (144128219/10^16, 1066469579/10^9, 886040360/10^9);
- (1804331/10^16, 1998353179/10^9, 952774015/10^9).

Subtract both ring contributions from the signed even moments m_0,...,m_8. Gaussian quadrature for the residual size-biased moments, followed by division of the masses by each positive squared node and a residual atom at zero, matches all eight required moments. The seventeen real coordinates split into reflection blocks of size nine and eight, with the first even coordinate the contact direction after centering/normalizing exactly as in the sixteen-adder note.

## Weak-direction lift

Within the eight centered even coordinates apply a rational Householder reflection; call its eighth direction weak and the remaining fifteen transverse directions strong. Let the normalized dual row be x+A(a)+B(b), with A and B centered under the binomial escort. Write a and b for the Euclidean lengths when used in inequalities. The verifier checks ||B||_4≤β b, ||B||_2≤σ b, |E AB|≤τ ab, with β=0.0015, σ=0.000142, and τ² bounded by the squared Frobenius norm of the exact covariance cross block.

Put M=x²+a². The reduced Gram certificate proves
M²−E(x+A)^4 ≥ δa⁴+ε x²a²,
where δ=6e−6 and ε=1e−12. It matches 1,948 groups in positive definite reflection blocks 71 and 64 (135 exact Bareiss pivots). Coefficient matching and outward interval enclosure are exact. At x=0 this gives ||A||_4≤a, and in general ||x+A||_4²≤M.

Expanding the linear term in B gives 12x² E AB+12x E A²B+4E A³B since E B=0. For η₀=1/5, the first term is at most η₀ M b²+(36τ²/η₀)x² a². Hölder and the Euclidean Cauchy inequality bound the other two together by a²b(12σ|x|+4βa)≤a²b√M√(144σ²+16β²). For η=7/4, this is at most η M b²+((144σ²+16β²)/(4η))a⁴. The quadratic, cubic, and quartic terms in B sum in absolute value to at most (6β²+2β³)M b²+(β⁴+2β³)b⁴. The verifier checks that the costs in a⁴ and x²a² are strictly smaller than δ and ε respectively, and that the costs in M b² and b⁴ are strictly smaller than 2 and 1. Therefore E(x+A+B)^4≤(x²+a²+b²)^2 over all directions, with strict transverse domination. These checks use exact integer intervals; the numerical Gram seed and its search are not trusted.

The full inequality has a positive transverse Hessian at the contact direction and a strict gap off it. Both persist on a neighborhood of order 4/3 by continuity, with the adjusted escort moments. Tensorization of the normalized evaluation and Jensen for the evaluated convolution are the same as in the sixteen-adder proof. They give the desired entropy bound for arbitrary iid input laws and dimensions.

Reproduce with `node verify_seventeen_adder_four_thirds.js`. Independent mathematical and code review is pending.

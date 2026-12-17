# Eventual strict comparison for each fixed cube input

Fix dimension d, a nonuniform law mu, and 0<alpha<2. With h iid summands, the uniform cube has strictly more Renyi entropy for all sufficiently large h. No uniformity in mu, d, or alpha is claimed.

For a lattice distribution of rank r and maximal difference lattice L, the finite-support lattice local limit theorem and summation give
H_alpha(S_h)=(r/2)log_2(h)+H_alpha(Gaussian Cov_r)-log_2(covol L)+o(1).
To justify summation for alpha<1, split h into two roughly equal blocks. At least one block deviation is at least half the total deviation. Bound the other block pmf by O(h^-r/2) (the uniform local limit bound) and the large-deviation block's total mass by Hoeffding. This gives the required Gaussian-integrable bound at the local CLT scale. Lower rank loses in the log h term. Full rank gives det Cov<=4^-d by Hadamard and covol L>=1 for a sublattice of Z^d. Strict inequality in either suffices. In particular proper affine binary subspaces either have lower real rank or lattice index at least 2^(d-k), where k is binary dimension. Thus only fair, pairwise independent primitive laws remain.

In that case standardize each summand to Y=2X-1, Cov(Y)=I. Both standardized sums have the same mesh 2/sqrt(h) and shift. Let r>=3 be the first nonzero Walsh dependence degree and c_S=E prod_{i in S}Y_i for |S|=r. In the local Edgeworth expansion relative to the standard Gaussian, the first mixed term is h^(-(r-2)/2) sum c_S prod_{i in S} x_i. Mixed cumulants of degree r have distinct coordinates. Any nonzero all-even-index mixed cumulant requires total degree at least 2r: write the cumulant as a sum over moment partitions, subtract the independent-case expression, and note that one dependence-sensitive block has at least r odd coordinates. Since overall parity is zero, at least one other sensitive block is required, using at least r more indices. Every nonsensitive nonzero block has even index in each coordinate.

Consequently, in the integrated alpha power, a single mixed term cannot contribute through order h^(2-r). Two mixed terms contribute first at precisely that order, and the escort Gaussian parity kills unequal r-coordinate sets, in both the density's quadratic characteristic-function expansion and in the alpha-power Taylor expansion. Higher mixed multiplicity contributes at a strictly lower order. Relative to the common leading power sum the difference (mu minus fair) is
 [alpha/2 * ((1/alpha-1)^r + (alpha-1)/alpha^r)] * sum c_S^2 * h^(2-r) + o(h^(2-r)).
The first summand comes from the integral of a product of r probabilists' H_2 polynomials under N(0,I/alpha); the second from the corresponding product of H_1 squared. Hence fair-minus-mu entropy equals
[1-(1-alpha)^(r-1)]/(2*alpha^(r-1)*ln 2) * sum c_S^2 * h^(2-r) + o(h^(2-r)),
positive for 0<alpha<2, alpha!=1. Shannon is already known; strictness there follows from column subadditivity and uniqueness of the positive generating polynomial hth root.

For precise Edgeworth summation, restrict standardized points to radius sqrt(C log h) and choose C large enough that the preceding split-convolution bound contributes o(h^(2-r)) to the normalized power sums outside. Expand on the primitive lattice to arbitrary fixed high order by the Fourier inversion/local analytic characteristic function; the remainder outside a neighborhood of the origin in the fundamental dual period is exponentially small by primitivity. Choose the expansion order after C, so its uniform additive remainder divided by the Gaussian's polynomial lower bound on the restricted ball is still o(h^(2-r)). Gaussian-polynomial integrals may replace their grid sums by Poisson summation, uniformly in the grid shift. Higher-order retained coefficients are fixed polynomials and on the ball are bounded by powers of log h. This justifies finite Taylor expansions even for alpha<1.

Sanity check only: for mu=2^-3(1+0.4*full parity) in dimension 3, evaluated by direct convolution to h=55, the normalized gaps h*(H_fair-H_mu) were 0.3356258934, 0.0395420963, 0.0067259208 for alpha .5,1.5,1.9, against leading constants 0.3462468098, 0.0384718678, 0.0060745054. This is not independent verification.

## Uniform comparison for full-support balanced pairwise independent families

For fixed d, alpha and eta>0, one can take a common large h for the
fair, pairwise independent laws with all atom masses >=eta, including
sequences of such laws tending arbitrarily fast to the uniform law.
Set b_S=h^(1-|S|/2)c_S and beta^2=sum b_S^2, so beta=O_d(h^-1/2).
Interpolate mu_t=(1-t)uniform+t mu. The characteristic function of
Y=2X-1 factors as prod cos(theta_i) times
[1+t sum_S c_S i^|S| prod_{i in S} tan(theta_i)], for |S|>=3.
At Fourier inversion scale theta=z/sqrt(h), the hth power's first
and second t derivatives therefore have leading Gaussian terms with
multipliers sum b_S i^|S| prod z_S and its square, respectively. Their
local inversions, divided by the mesh factor and the Gaussian density,
are L=sum b_S H_{1_S} and M=sum b_S b_T H_{1_S+1_T}.
Uniformly on the standardized ball sqrt(C log h) the errors are
O(beta^j h^-1/2 (1+log h)^K) for derivative j=1,2; for j=0 the same
form with beta^0, relative to its Gaussian. Indeed the exact derivative
is (h)_j(phi_mu-phi_uniform)^j phi_t^(h-j). In the local Taylor
expansion each normalized difference retains one factor beta, and
the uniform eta gives a spectral gap on compact sets away from
the origin of a primitive dual fundamental cell. The high-order
Gaussian-polynomial expansion and the polynomial lower bound on the
Gaussian on the stated ball give the relative errors, as above.

Outside the ball, the likelihood-ratio score bound from eta gives
|d_t^j p_h(s)| <= C_eta h^j ||c||^j p_h(s) for j=1,2. Thus after
power differentiation and the split-convolution / Hoeffding estimate
the normalized outer second derivative is o(beta^2), choosing C large
enough and using beta^2>=h^(2-d)||c||^2. The first derivative at t=0
vanishes exactly by coordinate reflection. The second derivative has
Gaussian escort integral alpha times ((alpha-1)L^2+M), modulo
o(beta^2) uniformly in t. Integration in t therefore gives the
fair-minus-input entropy gap
 sum_{S} b_S^2 [1-(1-alpha)^(|S|-1)]/(2 alpha^(|S|-1) ln 2)
 + o(beta^2).
The positive coefficient is bounded below for fixed d and alpha.
This is not a uniform statement for atom masses tending to zero.

The target is Gu [Conjecture 5.4](https://arxiv.org/abs/1809.07364).
The Shannon and collision-order endpoints mentioned there are not new.
Compare [Bobkov, Chistyakov and Götze](https://arxiv.org/abs/1104.3994)
for cumulant expansions of relative entropy to a normal law in the
continuous entropic CLT; the comparison here is between two discrete
cube convolutions on the corresponding lattices and at non-Shannon
Renyi orders. Only fixed-input eventual comparison and the stated
restricted uniform version are claimed. Independent proof review is
pending.

# Fixed-dimension eventual fairness uniform over all cube laws

Fix d and 0<alpha<2, alpha != 1. There exists h0(d,alpha) such that
the uniform cube maximizes the Renyi entropy of the iid h-sum for
all h>=h0, uniformly over the input distribution. Shannon and
collision-order endpoints are already known. This does not assert
a threshold uniform in dimension or a finite small-h bound.

Use the periodic-coset smoothing lemma in the companion note.
For sequences whose covariance tends to a positive definite matrix
with nonmaximal determinant, its leading central Gaussian power
gives a strict entropy deficit. If some limiting direction has
variance zero, select a nonzero integer linear coordinate annihilating
the real span of the limiting support differences (integer vertices
make the span rational). Complete it to d independent integer
linear coordinates. In each direction scale by 1+sqrt(h variance).
Bernstein gives an exponential shell bound in the maximum of these
scaled distances. The number of grid points in shell t is at most
C(1+t)^d times the product of the scales. Jensen per shell yields
H_alpha <= log_2(product of scales)+O(1) for 0<alpha<1, and the
other orders follow by Shannon or monotonicity at any such smaller
order, whose bound has the same log term. One scale=o(sqrt(h)),
so this regime is also excluded. Compactness leaves only covariance
approaching the fair covariance.

Use Rademacher coordinates. Write low Walsh coefficients ell for
degrees 1 and 2 and high coefficients c_S for |S|>=3. Small ell
is precisely the regime approaching maximal covariance, since
Cov_ii=1-m_i^2 and off-diagonal Cov_ij=c_ij-m_i m_j. A determinant
Taylor expansion gives -log det Cov>=c||ell||^2 locally. Put
beta^2=sum_{|S|>=3} h^(2-|S|) c_S^2. Start at mu_lo with only the low
coefficients, which is strictly positive for small ell, and interpolate
linearly in the high coefficients to the actual law. Along the path
mean and covariance are unchanged.

Use standardized centered Fourier interpolation with an even central
cutoff and integrate powers on the common symmetric moderate ball
with a radial smooth cutoff. The Gaussian-leading power at mu_lo
has the strict determinant gap. Its smooth central correction has
uniform C^2 bounds O(h^-1/2 polylog(h)) as a function of ell after
the Gaussian term is removed. The derivative of the correction is
zero at ell=0 by flipping any coordinate, as is the derivative of
the signed power itself. Thus the low onset has positive signed
gap >=c||ell||^2.

For the first high derivative evaluated at mu_lo, Fourier inversion
gives derivatives of the covariance Gaussian indexed by the distinct
coordinates of S, weighted by b_S=h^(1-|S|/2)c_S. The escort average
of the corresponding Hermite polynomial is the Wick average with
covariance (alpha^-1-1) Cov^-1 (equivalently use the generating
function of derivatives). It vanishes for odd |S|; for even |S|>=4
it requires at least two off-diagonal contractions and is O(||ell||^2).
The local remainder in this first derivative, and its first derivative
in ell, are bounded by O(h^-1/2 polylog(h) beta). At ell=0 the remainder
itself vanishes exactly by coordinate reflection (and the radial
cutoffs). The total first high contribution is therefore
O(||ell||^2 beta)+o(||ell|| beta).

The high second derivative has the same covariance Gaussian
calculation as the balanced proof, plus O(||ell|| beta^2)+o(beta^2),
uniformly along the interpolation path. At Cov=I its signed leading
quadratic is strictly positive since
1-(1-alpha)^(|S|-1)>0. Combining the low and high expansions and
absorbing cross products gives a central signed power deficit
>=c(||ell||^2+beta^2). Here local Fourier estimates with parameter
derivatives follow by differentiating the characteristic power
(h)_j(phi_mu-phi_lo)^j phi_t^(h-j) in the high parameter; each such
factor retains beta at the 1/sqrt(h) scale. Smooth low derivatives
introduce at most fixed polynomials in the frequency/space variables
after centering. One can expand to arbitrarily high fixed order
before dividing by the Gaussian on the moderate ball.

Away from the uniform law, ||ell||^2+beta^2 >= c h^(2-d) for d>=3,
so the periodic-smoothing O(h^-M) error is negligible for M>d.
Near uniform, atom masses are bounded below and there is no periodic
loss. The actual normalized lattice power minus its central integral
has C^2 bounds O(h^-M) uniformly locally for arbitrary M, from the
aperiodic frequency estimate, score estimates on tails, and Poisson
quadrature with the centered mesh shift. A finite number of derivatives
of the shift/cutoffs costs polynomial powers of h, absorbed by choosing
the local order and tail radius sufficiently large. The error's change
from the fair law is O(h^-M ||mu-uniform||^2) since its first derivative
vanishes by bit-flip symmetry. This is absorbed by
c(||ell||^2+beta^2), which is at least
c min(1,h^(2-d))||mu-uniform||^2.

## Scope and review targets

This is an eventual-in-h case of Gu
[Conjecture 5.4](https://arxiv.org/abs/1809.07364), with quantifiers
`for each fixed d and alpha, there exists h_0(d,alpha), for all h>=h_0
and all input laws`. It is stronger than a threshold that is permitted
to depend on the input, and does not establish any bound for all h>=2.
The supporting localization is
[periodic coset smoothing](periodic_coset_smoothing.md); the preceding
[fixed-input expansion](eventual_fairness_fixed_cube_input.md) gives
the Gaussian and Walsh coefficients used in the comparison.

The proof has not been machine-checked or independently reviewed.
The principal review targets are uniform differentiated local
expansions (especially arbitrarily close to the fair law), relative
rather than absolute errors on rare lattice cosets, and the use of
centered mesh shifts in the differentiated Poisson quadrature.
For a separate numerical sanity check, for the four-bit full-parity
perturbation of amplitude 0.4 and h=32, direct floating-point
convolution gave h^2 times the gaps 0.71813652, 0.04000018, 0.03048386
at orders .5, 1.5, 1.9. Predicted fixed-input leading constants are
0.80790922, 0.03847187, 0.02909368; this is only a spot check.

# Periodic coset smoothing for large-adder comparison

Fix dimension d, a positive lower bound for covariance eigenvalues,
positive alpha different from one and an arbitrary error exponent M.
For all laws on the binary cube satisfying the covariance bound, the
normalized signed alpha power of the integer sum is bounded below by
the signed alpha power of its zero-frequency continuous interpolation,
integrated on a ball of radius sqrt(C log h), minus O(h^-M). Here the
sign is sign(alpha-1) and the standardization divides centered sums
by sqrt(h). The cutoff equals one in a fixed small neighborhood of the
origin in the dual coordinates of Z^d, and is zero outside a slightly
larger such neighborhood. It can be shared uniformly over the laws.

Fix K, chosen large after all required local expansion orders. Inner
atoms have probability at least K log h/h. They generate a full-rank
difference lattice L since their covariance approaches that of the whole
law uniformly. Only finitely many such lattices occur in fixed dimension.
The number J of outer draws has mean O(K log h); by binomial Chernoff,
J>C_K log h has probability O(h^-A) for any prescribed A, choosing C_K.
Dropping these paths affects the normalized discrete power by O(h^-M):
for alpha<1 use |x^alpha-y^alpha|<=|x-y|^alpha and the polynomial
bound on output support; for alpha>1 use the bounded derivative.

Fix an outer realization with J<=C_K log h. The remaining inner
draws are iid under the renormalized inner law. Their sum shifted by
the outer realization lies in one coset of L. The centered mean at
the common standardized scale differs by O(log h/sqrt h) from zero
and covariance from the whole covariance by O(log h/h).
On a fundamental dual cell for L, away from the common origin
neighborhood the inner characteristic function has absolute value
<=1-c K log h/h: compare a largest-mass atom with an inner generator,
with a definite phase gap on this compact set, uniformly over the
finitely many inner supports. Thus omitting noncentral frequencies
costs any prescribed polynomial accuracy, after choosing K. The same
estimate holds on the smooth cutoff transition. Near the origin the
usual local Fourier expansion and its fixed-order derivatives hold
uniformly: covariance bounded below, all moments uniformly bounded,
number of inner draws h-O(log h).

Define f_g as the mixture of the smooth zero-frequency continuous
interpolations of these shifted inner sums for outer realizations
in coset g, weighted by their original probabilities. If pi_g>0 is
the retained probability of that coset, f_g/pi_g is uniformly
comparable to the common centered Gaussian on the ball (and a small
buffer), and each fixed derivative there is bounded by that Gaussian
times a power of log h. Indeed take the local expansion to high order
so its uniform additive remainder is smaller than the polynomial
lower bound of the Gaussian on the ball; offsets O(log h/sqrt h)
preserve relative Gaussian comparison. These bounds apply first to
every conditional component, then to the normalized mixture; they
do not deteriorate for rare cosets. At each lattice grid point in g
on the ball, the actual retained pmf equals
covol(L)*h^(-d/2)*[f_g(z)+pi_g O(h^-A)], for arbitrary A.
Taking alpha powers is justified by the Gaussian lower bound times
pi_g; choose A after the ball radius. Outside the ball the retained
power-sum tails are superpolynomial to any required fixed order by
the split-block Gaussian tail bound, uniformly for outer realizations.

Riemann summation of f_g^alpha on its shifted grid has error
pi_g^alpha O(h^-M) after normalizing mesh volume. To see this, use a
smooth cutoff equal to one on a slightly smaller ball and zero beyond
the buffer, which only discards polynomially negligible tails. All
fixed derivatives of (f_g/pi_g)^alpha on the support are bounded by
a Gaussian power times powers of log h, using the relative derivative
controls above. Smooth Poisson summation with enough derivatives gives
the stated error uniformly in the grid shift and lattice. There are
covol(L) cosets. Jensen now compares the discrete power, which equals
covol(L)^(alpha-1) sum_g integral f_g^alpha plus negligible errors,
to the integral of (sum_g f_g)^alpha in the desired direction. The
outer-truncated zero-frequency interpolation sum_g f_g agrees with
the unconditional zero-frequency interpolation up to a negligible
error by linearity and the outer Chernoff bound.

Apply to fair, pairwise independent inputs: covariance is exactly
1/4 I, and the earlier zero-frequency Walsh expansion gives a gap
bounded below by c h^(2-d) away from uniform. Take M>d. Near uniform
the common atom lower bound and relative expansion already apply.
Thus the eventual strict inequality is uniform over all balanced
pairwise independent laws in fixed dimension and alpha, including
atom masses moving to zero. This proof does not assert uniformity
over arbitrary covariance approaches to 1/4 I, nor finite-h generality.

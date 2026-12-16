# Closing Hod's spectral entropy perturbation gap

For a Boolean sign g on the uniform cube let H(g) be the base-two entropy
of its squared Walsh coefficients. [Hod, Lemma 5.2 and Section 6,
problem 3](https://arxiv.org/pdf/1711.00762#page=20) gave an upper bound
12 n / sqrt(N) for flipping one entry of a function on N=2^n inputs,
and asked whether the logarithmic gap from the Niho lower bound could
be closed. For an affine flat A of mass alpha,
let g' = g(1-2 1_A). We prove |H(g')-H(g)| <= 24 sqrt(alpha), uniformly
over the rank and ambient dimension. At a single point this improves
Hod's bound to 24 / sqrt(N), matching the known order. We also give
point flips achieving (log2 9 + o(1)) sqrt(alpha) on a subsequence,
compared with the asymptotic coefficient 8/3 in Hod's Niho example. This yields the sharp order of private width
for an entropy-increment proof of an iterative gated-phase rule against
arbitrary existing cores. It does not prove general FEI, nor a lower
bound on the width needed by an amortized argument.

## Upper bound

Translation reduces to a linear flat. Multiplication by its indicator
projects onto the constant vector within each Fourier coset of its normal
space. The flip is reflection about the orthogonal complement of that
vector. Omit zero-mass cosets. For a coset C of spectral mass W>0,
rescale its aligned amplitudes by sqrt(|C|/W), yielding amplitudes t
with uniform second moment 1. Write m for their mean. Reflection sends
t to t-2m and preserves W. In the conditional entropy, the logarithm of
coset size cancels. For real t the absolute derivative of t^2 log2(t^2)
(extended at zero) is at most 6(1+t^2): split at absolute value 1 and use
sup of z log(1/z) on [0,1] and of log(z)/z on [1,infinity), both 1/e.
The interpolation between the two amplitude vectors has second moment
at most 1. Integrating gives a conditional entropy change at most
24|m|. Parseval gives sum W m^2 = alpha, the squared norm of g 1_A.
Cauchy-Schwarz over cosets proves the claim.

## Matching point flip

Let m be even, M=2^m, and use pairs (u,v) of m-bit vectors. Regard v as
a vector over F4, and assign distinct m-bit values pi(v) to its zero
singleton and each three-element orbit of multiplication by a generator
of F4*. Let g(u,v)=(-1)^(u dot pi(v)). Walsh summation in u leaves each
fiber separately. The singleton produces M coefficients +1/M. Each
triple produces M/4 coefficients +3/M and 3M/4 coefficients -1/M: its
nonzero points are a,b,a+b, and the two corresponding dot products of a
uniform frequency are independent. Other coefficients are zero.

Flipping the origin subtracts 2 alpha from every coefficient, where
alpha=M^-2. If a denotes the original coefficient, then
sum a=1 and sum a log2(a^2)=-2 log2 M+(M-1)log2(9)/4.
Taylor expanding -a^2 log2(a^2) on the nonzero coefficients now gives
H(g')-H(g)=sqrt(alpha) log2(9)+O(alpha log(1/alpha)).
Indeed the nonzero coefficients have magnitude at least 1/M, the
second derivative is O(log M) on their interpolation (M>=4), and the new
formerly zero atoms together contribute O(alpha log M). This coefficient
is established for input dimensions divisible by four. In any remaining
dimension, add j=1,2,3 irrelevant bits and flip only the full origin. The
old nonzero Walsh coefficients are unchanged and the shift on every label
is now 2 alpha / 2^j. The same expansion yields leading coefficient
2^(-j/2) log2(9) relative to the square root of the new point mass. This
proves the same order in all dimensions, without claiming the same coefficient.

## Consequence for iterated gates

Attach F(x,y)=g(y)(1-2 1_B(x)1_A(y)), with a fresh k-bit point B,
beta=2^-k, and A a flat as above. The new influence is J=2k alpha beta;
the total old loss is at most 2t alpha beta, with t the number of
nonzero columns in a matrix of equations for A. If t<=(1-epsilon)k,
the net gain is at least epsilon J.

Partial Parseval gives the old Fourier law (1-beta)p+beta q, where
p and q are the laws of g and g'. Its entropy increase is at most
24 beta sqrt(alpha) plus the weighted Jensen-Shannon divergence.
That divergence is at most 8 beta(k+1) times the squared Hellinger
distance sum(sqrt(p)-sqrt(q))^2. To see this, for r=q/p its natural-log
generator is beta r ln r - (1-beta+beta r)ln(1-beta+beta r). On [1/4,4]
its second derivative is at most 4 beta times that of (sqrt(r)-1)^2;
both have value and slope zero at 1. For r below 1/4 the generator is at
most 2 beta and (sqrt(r)-1)^2 at least 1/4. For r above 4 compare to
beta r ln(1/beta) and use (sqrt(r)-1)^2>=r/4. Endpoints follow by
continuity. The Hellinger distance squared is at most 4 alpha since
the unsigned amplitude overlap dominates the signed overlap 1-2 alpha.
Thus this part is at most 32J. The new Fourier marginal has nonempty
mass gamma=4 alpha beta(1-beta), uniform on its nonempty labels;
its entropy is at most gamma(k+log2(e/gamma)). If d is the codimension
and k>=12/sqrt(alpha), then d<=k and this entropy is under 9J, while
24 beta sqrt(alpha)<=J. Subadditivity proves H(F)-H(g)<=42J.
Starting from a constant, these bounds telescope to H<=42 I/epsilon
without any fixed rank or ambient dimension bound.

Conversely, in the point-flip family, concavity of the old marginal
and monotonicity under projection give H(F)-H(g)>=beta(H(g')-H(g)).
Thus the ratio to J diverges whenever k sqrt(alpha) tends to zero,
including k polynomial in the old dimension with t<=k/2. This says
nothing against a proof that uses the core's existing FEI slack.

## Prior work and reproducibility

The [gated phase extension manuscript](https://itsdavis.com/solved-conjectures/results/fei-gated-phase-extensions/proof/)
proves closure with bounded old interface or fixed Fourier rank and
an influence margin. Its older spectral-marginal fee h(beta)+beta d
cannot give a uniform local rate relative to J as alpha decreases: the
h(beta) term alone is at least J/(2 alpha). Here the weighted
Jensen-Shannon estimate instead pays O(J), while the affine reflection
bound pays the branch entropy shift. Its coset invariance under multiplication is
also used here. The result here gives a matched width threshold for
a local increment estimate with unbounded rank, not general FEI.
[Shmalo, Section 8](https://arxiv.org/html/2610.16069v1#S8) studies
selector fees and rare activations. See [STACS 2026 on spectral norm](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2026.30)
for the standard Maiorana-McFarland family; the choice of three-element
fibers here serves the entropy perturbation calculation. No priority
claim is made. The checker directly transforms both truth tables, before and after
flipping the origin, and verifies their exact coefficient multiplicities.
The displayed entropy differences are floating-point diagnostics. This
is a finite check, not a formal proof.

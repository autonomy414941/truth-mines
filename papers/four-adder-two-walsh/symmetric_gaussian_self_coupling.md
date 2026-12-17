# The symmetric Gaussian limit for dyadic arities

Fix a dyadic arity h=2^k>=2 and 1<alpha<=2. In the Gaussian
Hamming-weight limit, every centrally symmetric input law has
power ratio at least one, with equality only for the standard
Gaussian. For finite binary inputs, this entails the following
asymptotic statement: if p_m are exchangeable laws on m bits and
their normalized signed Hamming sums converge weakly to a
symmetric probability law q other than N(0,1), then for all
sufficiently large m the Renyi-alpha entropy of their h-fold
integer sum is strictly below the uniform value. No absolute
continuity or moment bound is required of the limiting q. This
does not handle arbitrary finite binary inputs or varying input
sequences whose normalized Hamming law tends to N(0,1).

## A Gaussian relative-entropy formulation

Let nu on h fair count values be proportional to binom(h,k)^alpha.
Let A=E_nu(1-2k/h)^2 and B=(hA-1)/(h-1), so -1/(h-1)<B<0.
Set tau=1-B, a=1-1/tau, V_G=h^2 A, and
lambda=(1/V_G-1/(h tau))/2>0. Then lambda V_G=a h/2.
For an input probability q on R let g(dx)=exp(a x^2/2) q(dx),
P=g^{*h}, and let gamma=N(0,V_G). As reference let
q_G=N(0,1), g_G(dx)=exp(a x^2/2) q_G(dx), and P_G=g_G^{*h}.
Define the nonnormalized scalar measure
m(ds)=exp(c-lambda s^2) P(ds), where exp(c) is the constant
from gamma/P_G=exp(c-lambda s^2). The power ratio is

  W(q) = int (d m / d gamma)^alpha d gamma,

with infinite value if the measure does not have such a density.
This is exactly the functional described in the Hamming Gaussian
limit: its row covariance is diag(1) with off-diagonal B, and the
ratio of joint Gaussian to the product of N(0,1) densities is
exp(c+a sum x_i^2/2-lambda (sum x_i)^2).

Suppose W(q)<infinity and q has finite positive second moment M.
Every joint law Pi with q marginals and finite total correlation
I=D(Pi||q^{tensor h}) has sum law rho of second moment V. Lift the
reference m to the row measure
exp(c-lambda(sum x_i)^2) g^{tensor h}(dx); it has finite mass
because its pushforward is m and int dm<=W(q)^(1/alpha).
Hence ordinary data processing applies and gives
D(rho||m)<=I-a h M/2+lambda V-c.
The entropy variational principle with bounded test
(alpha-1)phi/alpha and Holder against gamma gives

  log W(q) >= (alpha-1)D(rho||gamma)-alpha D(rho||m).

This proves the inequality without assuming pre-existing differential
entropy of the input or output. For the reference Gaussian joint law
of covariance C_h(B) (ones on the diagonal, B off diagonal), the
row lift is exactly that Gaussian law, and
c=I_G-a h/2+lambda V_G, with I_G=-0.5 log det C_h(B).
Substitution yields

  log W(q) >= (alpha-1)D(rho||gamma)
             + alpha a h(M-1)/2 - alpha(I-I_G)
             - alpha lambda(V-V_G).

## Recursive negative coupling of symmetric marginals

We use Theorem 1 of Zou, Chen, Ozgur and Wang,
[A Self-Coupling Gaussian Extremal Inequality](https://arxiv.org/abs/2610.25041):
for a scalar law with variance v>0 and r in (0,1), two copies
can be coupled with covariance >=r v and information
<=-0.5 log(1-r^2); the information bound is strict for a
non-Gaussian marginal. Mix with the independent coupling to
achieve covariance exactly r v, preserving these bounds by
convexity of relative entropy in the joint law. If the law is
symmetric about zero, reflecting the second copy creates a
coupling with the opposite covariance and the same marginals
and information.

Induct on r=1,2,4,...,h to construct a sign-symmetric r-row
coupling with q marginals, covariance M C_r(B), and total
correlation <=I_{G,r}=-0.5 log det C_r(B). The single row
base is trivial. A bundle of r rows has symmetric sum
law of variance r M[1+(r-1)B]. Positively self-couple the
two copies of this sum at correlation
c_r=-r B/[1+(r-1)B] in (0,1), then reflect the second
bundle. Draw the two bundles conditionally independently
given their coupled sums, using their previously constructed
conditional laws. The marginal law of each bundle is preserved,
and the extra mutual information between bundles is exactly
the mutual information of their sums. Average over row
permutations and global reflection: this preserves q marginals
and total sum variance, does not increase entropy cost, and
makes the resulting covariance exactly M C_{2r}(B). The
Gaussian determinant ratio for this split is
det C_{2r}(B)/(det C_r(B))^2=1-c_r^2 (the cross-block matrix is
rank one). Thus the cost bound propagates exactly. If q is
not Gaussian it is already strict at r=2 and remains strict.

The resulting h-row coupling has V=M V_G and I<=I_G, so the
non-entropy moment terms in the displayed lower bound cancel.
Consequently log W(q)>0 for non-Gaussian symmetric q of
positive finite variance, unless W is already infinite.
A Gaussian q of variance M!=1 also has a strict bound:
its coupled sum is N(0,M V_G), giving
log W(q)>= (alpha-1)(M-1-log M)/2.
A point mass at zero has infinite power value. For infinite
variance, truncate q symmetrically and renormalize. Positivity
of convolution and the power norm gives W(q)>=mu_R^(h alpha)
W(q_R), where mu_R is the retained mass. The same coupling
for q_R and the Gaussian maximum-entropy bound give
log W(q_R)>=(alpha-1)(M_R-1-log M_R)/2, since the sum
variance is exactly M_R V_G. Hence W(q)=infinity.
For q Gaussian of variance one the reference gives equality.

## Return to arbitrary exchangeable Hamming laws

Let q_m be the input law of T_m=m^(-1/2) times the signed
Hamming sum. Exchangeability means the density relative to
uniform is exactly q_m(T_m)/u_m(T_m) on the lattice, where
u_m is the fair Hamming law. Work under the joint fair-row
reference tilted by the alpha power of the output count mass.
Each column is an independent full-support law on h signs
with covariance C_h(B). Write t_i for the scaled Hamming
sum of row i, and s=sum_i t_i. The input-output likelihood
ratio relative to the fair law is the conditional mean of
prod_i q_m(t_i)/u_m(t_i) given the output count vector.

First restrict each row t_i to [-L,L], with q assigning no mass
to the endpoints. This only lowers the likelihood. When the
tilted reference is projected to s, the resulting finite measure
m_{m,L} has, at each vector of row sums, the factor prod_i q_m(t_i)
times the tilted joint Hamming probability divided by prod_i u_m(t_i).
On every fixed compact box this last ratio converges uniformly
on the common lattice to phi_{C_h}(t)/prod_i phi_1(t_i). This
is the standard iid multivariate lattice local CLT: the column
law has full vertex support, maximal lattice differences
2 Z^h and positive covariance, so the usual Fourier proof has
only one peak modulo a fundamental domain and the central
quadratic term is C_h. The fair product lattice prefactors
are the same and cancel. The limiting density ratio is exactly
exp(c+a sum t_i^2/2-lambda s^2). Weak convergence of the
restricted q_m then gives convergence of m_{m,L} to the
nonnegative measure m built from the restricted subprobability q.

The reference law gamma_m of s under the tilt converges
weakly to gamma by the ordinary CLT. Conditional Jensen gives
W_m>=int (d m_{m,L}/d gamma_m)^alpha d gamma_m, since
projection to s retains only part of the information. The power
integral is lower semicontinuous under simultaneous weak
convergence of these finite measures: take the supremum of
alpha int phi d m -(alpha-1) int phi^{alpha/(alpha-1)} d gamma
over continuous bounded nonnegative tests. This also accounts
for a singular limit. Let L increase through continuity radii
and use the monotone convergence of the restricted output
measures, or monotonicity in the same dual expression.
Consequently liminf W_m>=W(q). The strict comparison above gives
the asserted eventual finite entropy inequality.

The finite centrally symmetric gluing theorem in this draft
is stronger in its order window, where it needs neither
exchangeability nor a limiting assumption. This Gaussian
argument covers the full upper order range but only the stated
asymptotic class and dyadic arities. The scalar self-coupling
theorem is a distinct external ingredient, not a prior result on
binary adder entropy. This proof awaits independent review.

# A 3.765 bound for quartic Boolean phases

**Draft, conditional on the cited component bounds until independently
reviewed.** For a Boolean polynomial P of algebraic degree at most four
over the binary field, let f=(-1)^P, I be total influence on the fair cube,
and H be its Fourier entropy in bits. The proposed bound is

    H(f) <= (753/200) I(f) = 3.765 I(f).

[Mergen's December 8 quartic attempt, Claims 1–3](https://www.gokhanmergen.com/agentic-information-theory/problems/log-sobolev-hypercube-sharp.html)
reports 3.795, and the four-coordinate point sign gives a lower bound of
about 3.40248. We reuse the component structure and all but one component
estimate from that research note, not the numerical 3.795 conclusion.
The changes are selective physical conditioning, a joint budget for
the two entropy estimates of the previously limiting singleton, and an
affine-factor grouping for high influences near 1/4. We do not
claim the component structure, ordinary probe bounds, or the interpolated
entropy method as new. This is not a bound for unbounded algebraic degree.
There is no Lean proof in this Draft.

## Setup and scope of the reused estimates

Drop inactive coordinates. Put p=1/8 and let L denote the coordinates of
influence p, M those of influence in the interval (p,1/4], and J0 the
remaining high coordinates. The minimum-influence classification and
the lower bound 3/16 in M are the Reed–Muller facts used in the cited
argument. Join two low coordinates if the mixed difference of the
binary exponent is nonzero. In particular each low derivative has an
affine support of codimension three. Its spectrum conditional on inclusion
of that low coordinate is invariant under translation by the normal
space of that support, since a character from the normal space is
constant on the support. Thus Fourier bits corresponding to independent
columns of the support equations are conditionally fair and independent.

Let J be only those coordinates of J0 having a nonzero mixed difference
with some coordinate in L. Put R=M union (J0 minus J). Every coordinate
in R minus M is a zero column in every low derivative's affine support
equations: translates of an affine flat by a coordinate are identical
exactly when that column is zero, and otherwise are disjoint. Thus
omitting those input restrictions changes none of the derivative support
ranks, activating events, or medium probe choices. For a low pair i,k
with nonzero mixed difference, the union of the support of D_i P and
its k-translate is the same as the union of the support of D_k P and
its i-translate. Projecting the union onto J gives the same activation
event for both. The two endpoint support ranks in an active slice agree
because both endpoint influences are p and the two activation
probabilities coincide. If the common rank is t, each endpoint has
active-slice influence 2^(-t); the k column of the i support is nonzero
and remains so in the slice, giving conditional Fourier inclusion
probability 1/2 for k given i. Thus their simultaneous inclusion
probability is 2^(-t-1), the value needed in the original pair estimates.
Additional Fourier conditioning on R minus M only decreases entropy;
the ordinary retained high directions are not used as medium probes.

Let Z be the full squared Fourier law and (W_L,W_R,Y_J) the mixed
Walsh/physical law with J in the original basis. Partial Parseval gives
(W_L,W_R) the same marginal as (Z_L,Z_R). Entropic uncertainty as used
in the cited Claim 3 gives

    I(W_L;Y_J | W_R) <= H(Z_J | Z_L,Z_R).

Interpolate at lambda=211/1000 between bounding H(Z_U|Z_R) directly and
bounding H(W_U|W_R,Y_J) on physical slices. By subadditivity across low
components and the preceding uncertainty inequality, the total budget
is the sum of H(Z_R), the interpolated low-component terms, and
(1+lambda) H(Z_J|Z_L,Z_R).

## Selective charge for high coordinates

The R charge is at most h(3/16)/(3/16) times their total influence,
where h is binary entropy, because h(t)/t decreases with t. For each
j in J choose any adjacent low i. The conditional fairness stated
above gives Pr(Z_j=1|Z_i=1)=1/2. At t=I_j,

    H(Z_j | Z_i) = b(t) = p+(1-p) h((t-p/2)/(1-p)).

The contribution to H(Z_J|Z_L,Z_R) is at most the sum of these bounds.
There is no assumption that the chosen low neighbors are distinct:
this is the chain-rule upper bound for different high bits, each
conditioned on the whole low vector. On the valid domain 1/4<=t<=1-p/2=15/16,
concavity of b and (1/4)b'(1/4)<=b(1/4) give
b(t)/t <= 4 b(1/4). The certificate checks the slope inequality. Write B0=4 b(1/4). We now improve the use of this bound near its lower endpoint.

### Grouping high coordinates near 1/4

Let tau=17/64. By Kasami–Tokura–Azumi,
[Corollary 1(2)](https://doi.org/10.1016/S0019-9958(76)90355-7),
a cubic polynomial with weight fraction strictly between 1/4 and 17/64
has an affine linear factor. Indeed the cited no-linear-factor corollary
allows only weight fraction 17/64 in the interval (1/4,9/32).
A polynomial of degree at most two has no weights in the narrower open
interval by the quadratic weight formula. We need no factor assertion
at exact weight 1/4, since those directions now stay in R and all probe
upper bounds still allow influence 1/4.

Let V be the charged high coordinates j in J with t_j=I_j<tau.
For each choose a factor ell_j of its binary exponent derivative:
D_j P is zero on ell_j=0. This factor is independent of j, since
D_j P is independent of that input and is nonzero. Every coordinate k
with a nonzero coefficient in ell_j obeys I_k>=I_j. In fact the
supports of D_j P and its k-translate are disjoint, so the mixed
binary derivative is nonzero on a fraction 2 I_j. Its weight is at
most 2 I_k, by a union bound on the two translates of D_k P. In addition
Pr(Z_j=Z_k=1)>=I_j/2: on any spatial two-coordinate fiber with mixed
binary derivative one, the sign's four squared Walsh coefficients
are all 1/4.

Split V into U, whose chosen factors involve only coordinates outside V,
and V minus U. Let O be all the original high coordinates outside V,
including uncharged ones retained in R. All factors for U depend on O,
by the influence inequality just proved. Conditional on the whole
outside-U physical input, any j in U with ell_j=0 is a dummy input in
the restriction. Consequently the partially transformed Fourier bits
on U are zero in such directions, and their full marginal is the
mixture over those restrictions. Encoding the factor vector first gives

    H(Z_U) <= |O| + sum_{j in U} (1/2) h(2 I_j) <= |O| + |U|/2.

If |U|>=4 |O|, the resulting contribution per unit of U influence,
including 1+lambda, is at most 3(1+lambda). Otherwise the total
U influence is at most (17/4) times the total O influence. A charged
coordinate in O has t>=tau and hence charge at most
B1=(1+lambda) b(tau)/tau, using the same tangent inequality at tau.
An uncharged O coordinate is already charged only its marginal
entropy in R, no larger than B1 per influence. Budget U and O together
at at most ((17/4)(1+lambda) B0+B1)/(21/4) per influence, or B1 when
there is no U cost.

For j in V minus U, choose one factor coordinate k in V. Order U
first and then the remaining V coordinates by nonincreasing influence,
breaking ties uniformly at random. The chosen k is earlier with
probability at least one half, since its influence is not smaller.
Given such a neighbor, the joint inclusion lower bound and
t_j,t_k in [1/4,tau] imply

    H(Z_j | Z_k) <= tau + (3/4) h(2 tau/3).

Indeed for joint mass w>=t_j/2 this conditional entropy is maximized
at the lower endpoint w=t_j/2, since w is above the independent joint
mass. Then the t_k term is at most tau, and the other term is of the
form x h(a/x) with x<=3/4 and a<=tau/2, giving the displayed bound.
The other orderings use the original low witness and rate B0. Averaging
the chain-rule budget over the orders gives the per-influence bound
(1+lambda)(B0+4[tau+(3/4)h(2 tau/3)])/2 on V minus U. All these
comparisons are in the accompanying rational certificate. Nothing
requires pairwise disjoint chosen partners or assumes independence
between different Fourier bits.

## Coupled singleton with two independent retained probes

For a singleton low component whose support equations have rank two
on the medium coordinates, let V be its Fourier inclusion bit and K
the count of included bits in two independent medium probes. Let E
indicate that the derivative support is nonempty after fixing the
physical J inputs. Then Pr(E=1)=1/2. When E=1 the sliced derivative
density is 1/4; when E=0, V is zero. Given V=1 and E=1 the probes are
uniform by translation of frequencies by the sliced support normals.
Hence the masses w_j=Pr(K=j,V=1) in the mixed law are
(1/32,1/16,1/32). Define r_j=Pr(K=j,E=1,V=0),
s_j=Pr(K=j,E=0,V=0), and q_j=r_j+s_j. These are masses in the
same mixed law whose low/retained Fourier marginal is the full
Fourier marginal. They satisfy

    sum r_j=3/8,  sum s_j=1/2,  sum j*(r_j+s_j)<=3/8.

The last inequality uses total expected count at most 1/2 minus the
V=1 count contribution 1/8. By conditioning on the probes instead of
the full retained vector, and on E instead of the full physical
assignment, the interpolated singleton cost is bounded by

    (1-lambda) H(V|K) + lambda H(V|K,E).

Write z=6769/100000, q*=(1/2+z,3/8-2z,z), and
r*=((3/8-z)/3,2(3/8-z)/3,z). Use Bernoulli references
w_j/(w_j+q*_j) and w_j/(w_j+r*_j) respectively. Cross-entropy
makes the bound affine in r and s, with constant

    F0 = sum_j w_j [(1-lambda)log2(1+q*_j/w_j)
                         +lambda log2(1+r*_j/w_j)].

The coefficient on s_j is c_j=(1-lambda)log2(1+w_j/q*_j),
and the one on r_j is d_j=c_j+lambda log2(1+w_j/r*_j).
For any gamma>=0 the affine upper bound is

    F0 + (3/8) max_j(d_j-j gamma)
       + (1/2) max_j(c_j-j gamma) + (3/8) gamma.

The checker supplies a rational gamma close to c_1-c_0 and
bounds the expression divided by p strictly below 3.763265.
For comparison, leaving these two estimates independent at the same
lambda yields approximately 3.76708 for this singleton instead of
3.76327. The checker certifies both values to emphasize that the
same-table constraint, not a change in rounding, drives the saving.
No realization or optimality of the reference probabilities is claimed.

## Other component costs and verification

The certificate copies the scalar costs of the remaining original
component rows, including the rank-three medium singleton and the
interacting pairs. For larger components the marginal costs dominate
both the direct and slice bounds by partial Parseval and conditioning.
The charge per unit of influence is at most the maximum over all rows,
which is strictly below 753/200. The largest row is the grouped near-threshold high budget. The normalized
bound also includes constant signs, for which H=I=0.

Run the standard-library-only exact scalar certificate with
`python3 -E -B check_budget.py` from this directory. It uses rational
bounds to logarithms from a positive atanh series with a geometric
tail. The scalar checker does not certify the analytic reductions or
the cited component theorem. The early-review questions are whether
selective conditioning preserves every reused slice estimate, whether
the joint table covers the rank-two singleton with retained high bits,
and whether a stronger quartic estimate supersedes this one.

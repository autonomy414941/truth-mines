# A 3.755 bound for quartic Boolean phases

**Draft, conditional on the cited component bounds until independently
reviewed.** For a Boolean polynomial P of algebraic degree at most four
over the binary field, let f=(-1)^P, I be total influence on the fair cube,
and H be its Fourier entropy in bits. The proposed bound is

    H(f) <= (751/200) I(f) = 3.755 I(f).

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

Interpolate at lambda=2247/10000 between bounding H(Z_U|Z_R) directly and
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

To use an earlier factor coordinate k, suppose I_j=t and I_k=v, with
1/4<=t<=v<=beta<=1/2. The joint inclusion lower bound implies

    H(Z_j | Z_k) <= v h(t/(2v)) + (1-v) h(t/(2(1-v))).

The right hand side is the conditional entropy at joint mass t/2;
raising the joint mass can only decrease it, since t/2>=tv. For fixed v,
the right hand side divided by t decreases with t by concavity and its
zero value at t=0. For fixed t, the right hand side increases with v up
to 1/2 by concavity in v and symmetry around 1/2. Thus the ratio is at
most

    G(beta) = 4[beta h(1/(8 beta))+(1-beta)h(1/(8(1-beta)))].

Fix eta=2971/10000. Order charged coordinates outside V before V.
Split V into three disjoint groups, in this priority order:

* If a factor coordinate k lies outside V and has I_k<=eta, put j in
  the external-partner group. That k is either in R, already
  conditioned on, or is ordered before V. The charge is at most
  (1+lambda)G(eta) per unit influence.
* Among the remaining j, put those with any factor coordinate in V in
  the internal-partner group. Order the other two groups before this
  group, then order this one by decreasing influence with random ties.
  The chosen factor coordinate k in V is earlier with probability at
  least one half because I_k>=I_j. Averaging the chain rule gives a
  charge at most (1+lambda)(B0+G(tau))/2 per unit influence.
* For the remaining group U all factor coordinates lie outside V and
  have influence greater than eta. Let O be all original high
  coordinates outside V with I_k>eta, including any such coordinates
  already retained in R. The rank of the factor vector for U is at
  most |O|. Given the outside-U physical input, any j in U with its
  factor zero is a dummy in the restriction. By partial Parseval the
  Fourier marginal on U is the mixture over those restrictions.
  Encoding the factor vector first gives

      H(Z_U) <= |O| + sum_{j in U} (1/2) h(2 I_j)
             <= I(O)/eta + 2 I(U).

  We can also use H(Z_U|Z_L,Z_R) <= B0 I(U) by the original individual
  low-witness bounds under the conditioning. Take the minimum of
  these two costs. Let B_eta be the larger of h(eta)/eta and
  (1+lambda)b(eta)/eta. The former suffices for O stored in R; the
  latter suffices for O in J by the same tangent inequality at eta.
  Thus the combined charge for U and O divided by their total influence,
  writing x=I(U)/I(O), is at most

      [ (1+lambda) min(B0*x, 1/eta+2*x) + B_eta ]/(1+x).

  Its maximum is at the crossover x=1/(eta*(B0-2)); the scalar
  certificate checks both slope signs. If O is empty then U is empty
  because each affine factor is nonconstant. O is removed from every
  other budget. The ordinary high directions outside O retain their
  usual charge at most max(h(1/4)/(1/4),(1+lambda)b(tau)/tau) per unit
  influence as appropriate.

This grouping does not require independence of Fourier bits, distinct
partners, or one factor-coordinate choice that works for more than one
near-threshold direction. The entropy chain order is used only for
charged high coordinates; retained coordinates are already conditioned on.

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

Write z=17/250, q*=(1/2+z,3/8-2z,z), and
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
bounds the expression divided by p strictly below 3.754294.
For comparison, leaving these two estimates independent at the same
lambda yields approximately 3.75801 for this singleton instead of
3.75430. The checker certifies both values to emphasize that the
same-table constraint, not a change in rounding, drives the saving.
No realization or optimality of the reference probabilities is claimed.

## Other component costs and verification

The certificate copies the scalar costs of the remaining original
component rows, including the rank-three medium singleton and the
interacting pairs. For larger components the marginal costs dominate
both the direct and slice bounds by partial Parseval and conditioning.
The charge per unit of influence is at most the maximum over all rows,
which is strictly below 751/200. The largest rows are a partner-prediction row and the coupled singleton. The normalized
bound also includes constant signs, for which H=I=0.

Run the standard-library-only exact scalar certificate with
`python3 -E -B check_budget.py` from this directory. It uses rational
bounds to logarithms from a positive atanh series with a geometric
tail. The scalar checker does not certify the analytic reductions or
the cited component theorem. The early-review questions are whether
selective conditioning preserves every reused slice estimate, whether
the joint table covers the rank-two singleton with retained high bits,
and whether a stronger quartic estimate supersedes this one.

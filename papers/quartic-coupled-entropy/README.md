# A 3.744 bound for quartic Boolean phases

**Draft, conditional on the cited component bounds until independently
reviewed.** For a Boolean polynomial P of algebraic degree at most four
over the binary field, let f=(-1)^P, I be total influence on the fair cube,
and H be its Fourier entropy in bits. The proposed bound is

    H(f) <= (468/125) I(f) = 3.744 I(f).

[Mergen's December 8 quartic attempt, Claims 1–3](https://www.gokhanmergen.com/agentic-information-theory/problems/log-sobolev-hypercube-sharp.html)
reports 3.795, and the four-coordinate point sign gives a lower bound of
about 3.40248. We reuse the component structure and all but one component
estimate from that research note, not the numerical 3.795 conclusion.
The changes are selective physical conditioning, a joint budget for
the two entropy estimates of the previously limiting singleton, an
affine-factor grouping for high influences near 1/4, and a linear
activation-syndrome measurement with a paired budget for its exceptional
high pivots. We do not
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

### Conditioning on activation syndromes

Let Z be the full squared Fourier law. For each low component U, its
activation as a function of the physical J inputs is the projection
of any endpoint's affine support onto J. If its rank after fixing J
is t, this projection has codimension 3-t. Collect all these activation
equations and let N be the binary span of their linear parts, of rank d.
Let E be the d-bit physical syndrome given by a basis of N. The
activation event of every component is determined by E. First apply
the Walsh transform on L and R, giving Fourier labels W_L,W_R.
Partial Parseval identifies their marginal with Z_L,Z_R. Measuring E
without observing any further physical information averages the usual
physical slices with the same E value. Thus all singleton/pair B
bounds that only use activation, the active ranks, or their probe
marginals still apply with E. A rank-one component of size three,
when t=1 or t=2, has the additional B estimate below.

Projecting the J-frequency label onto its coset C modulo N commutes
with measuring E: each character defining E acts by frequency
translation inside the coset. Conditional on W_L,W_R,C, the J state
lies on a frequency coset of size 2^d. In that subspace the E and
Fourier measurements are mutually unbiased: summing each physical
syndrome character over its coset yields the d-bit Walsh matrix, up
to unit phases. Choose d pivot coordinates T on which restriction of
N is invertible; within a fixed C the Fourier outcome is specified
by Z_T. The Maassen–Uffink inequality therefore gives
H(E|W_L,W_R,C)+H(Z_T|Z_L,Z_R,C)>=d. Because the two measurements
commute, ignoring C leaves the same mixed law used for E. Hence

    I(W_L,W_R;E) <= d-H(E|W_L,W_R,C)
                 <= H(Z_T|Z_L,Z_R,C).

In particular, in the conditional budget one may subtract
I(W_R;E), rather than discard it. Independent matched activation rows
E_i give a sum of disjoint credits:
I(W_R;E) >= sum_i I(W_R;E_i) >= sum_i I(K_i;E_i), even if probes
K_i overlap. This follows from independence of the selected linear
forms, conditional subadditivity, and data processing.

In the interpolation at lambda=2399/10000, the total budget is now the
sum of H(Z_R), the interpolated low-component terms A_U/B_U,
the original H(Z_J|Z_L,Z_R), and the *extra*
lambda [H(Z_T|Z_L,Z_R,C)-I(W_R;E)]. For nonexceptional charged high directions
we pessimistically keep the previous (1+lambda) multiplier; an
exceptional high direction only pays it if selected in T.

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

Let tau=9/32 and call a charged high coordinate exceptional if its
binary derivative has no affine linear factor and its influence is
below tau. By Kasami–Tokura–Azumi,
[Corollary 1(2)](https://doi.org/10.1016/S0019-9958(76)90355-7),
every such derivative has normalized weight 17/64. Polynomials of
degree at most two have no weights strictly between 1/4 and tau by
the quadratic weight formula. Weight exactly 1/4 stays in R so all
probe upper bounds still apply.

Let V be the remaining charged high coordinates j in J with t_j=I_j<tau.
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

For a charged near-high j choose a low neighbor i and a factor coordinate
k. The factor ell_j has zero coefficient on i because otherwise
I_i>=I_j by the preceding translate argument. Its coefficient on j is
also zero. Thus D_i D_j P is supported in ell_j=1. That mixed support
is the union of the pivotal affine flat of i and its j-translate,
so ell_j is among its affine equations and is a member of the normal
span for i. In the latter span it vanishes on j and not on k. The
columns j and k are therefore distinct and both nonzero. Consequently,
conditioned on Z_i=1, the two Fourier bits Z_j,Z_k are independent fair
bits. This also verifies that k differs from i.

Condition on both Z_i and an earlier partner. With t=I_j, v=I_k,
a=t-p/2 and b=v-p/2, the outside-Z_i=1 joint mass of j,k is at least
a/2 by the original t/2 joint lower bound after subtracting p/4.
For 1/4<=t<=v<=beta<=1/2, this gives

    H(Z_j | Z_i,Z_k) <= F(t,v)
       = p + b h(a/(2b)) + (1-p-b) h(a/(2(1-p-b))).

The outside joint mass is bounded below by a/2, above its independent
value since b<=(1-p)/2. The conditional entropy decreases as the
joint mass increases on that interval. For fixed t the right hand
side is increasing in v up to 1/2 by symmetry and concavity. For
fixed v, its derivative in t at 1/4 is at most log2(11/3), using
the product bound at b=(1-p)/2. The ratio F(1/4,v)/(1/4) is at
least 4F(1/4,1/4), which the certificate checks is larger than that
derivative bound. Concavity in t therefore gives a charge at most

    G(beta) = 4 F(1/4,beta)

per unit influence. This improves the two-bit partner charge by
keeping the low witness in the conditioning.

Fix eta=823/2500. Order charged coordinates outside V before V.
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

Write z=853/12500, q*=(1/2+z,3/8-2z,z), and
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
bounds the expression divided by p strictly below 3.743709.
For comparison, leaving these two estimates independent at the same
lambda yields approximately 3.747951 for this singleton instead of
3.743709. The checker certifies both values to emphasize that the
same-table constraint, not a change in rounding, drives the saving.
No realization or optimality of the reference probabilities is claimed.

## Joint probe for a rank-three pair

Let U be a two-coordinate low component with rank three on U union R.
Its mixed support B is the outside-U codimension-two flat obtained by
projecting either endpoint's pivotal flat off the pair. Outside B the
phase restriction is constant on the pair; on B its quadratic term
is nonzero and each of the four Walsh-amplitude magnitudes is 1/2.
For each nonzero pair label, the corresponding partial Walsh amplitude
as a function of the outside bits has support B. Its squared spectrum
is therefore invariant under the normal span of B. The projection of
that normal span onto M has rank two: in either endpoint's support
equations the nonzero column of the other endpoint is eliminated to
obtain the equations of B, reducing the rank on U union R from three
to two. No extra columns come from R minus M. Choose the same two
independent medium probes for all three nonzero pair labels.

Put C=1 when the pair's Fourier label is nonzero, and again let K count
the two probes. Each nonzero pair label has mass 1/16, with identical
uniform probe law. Thus H(Z_U|K)=H(C|K)+(3/16)log2(3).
Here Pr(C=1)=3/16, K conditioned on C=1 is Bin(2,1/2), and
E[K 1_{C=0}]<=1/2-3/16. This is the original probe cross-entropy
formula applied to the aggregate label probability 3/16, with
references u=1843/2000 and v=1503/2000. The resulting cost per
influence is below 3.612372 and bounds both the direct and slice
costs by conditioning. This replaces the earlier separate-endpoint
row near 3.752641.

## Pooling the costly three-medium singletons

A singleton with three independent medium columns can use any nonzero
medium column as one member of a probe basis. If one such column has
influence at most theta=99/400, the cited three-probe reference saves
(1/4-theta) log2(125/108) bits relative to its c3 row. Assign every
other such singleton to one of its adjacent medium coordinates j, all
of which have influence above theta. Their joint Fourier marginal is
the law of their vector of binary derivatives evaluated at uniform
outside physical inputs: the phase is affine in any set of singleton
low coordinates, so partial Walsh transformation on them is
deterministic on each such physical slice.

For the singletons assigned to one host j, let A_i denote the affine
pivotal support of i (density 1/8) and B_i=A_i union its j-translate.
These are codimension-two flats, independent of the assigned singleton
bits. Their union has density at most 2 I_j <= 1/2: the exponent
derivative at j depends affinely and nontrivially on at least one
assigned singleton there, so is balanced on that part of the input.
There are two cases.

* If the B_i lie in a common affine hyperplane, the vector of
  singleton inclusion bits is zero outside that half of the cube.
  Conditional on the half, each marginal has probability 1/4.
  For m>=17 this bounds their joint entropy by 1+(m/2)h(1/4),
  which has the certified rate below 3.715701. For m<17 we put
  them into the residual group below.
* Otherwise the normal span has dimension at most four. Choose a
  first flat, then choose a second that enlarges the normal span
  if there is one. At any step a rank-two addition is independent
  of previous normal bits. A rank-one addition lies in a shared
  hyperplane H given by the old normal, and occupies half of
  every old-normal fiber contained in H. The full union meets
  any hyperplane in density at most 3/8, since some family flat
  has density at least 1/8 outside it.
  - If the second flat adds two normals, their union has density
    7/16 and meets any hyperplane in density at most 5/16. In
    fact disjoint normal spans prevent a hyperplane containing
    both flats; if it contains one, its intersection with the
    other contributes 1/8 minus their intersection 1/16, and if
    it contains neither it meets each in at most 1/8. Any further
    rank-one addition therefore adds at least 3/32, exceeding
    the total density cap 1/2; the independent rank-two addition
    also exceeds it.
  - If the second flat adds one normal and conflicts with the
    first on the common normal, their union already has density
    1/2. Any additional rank-one flat adds positive density,
    since its shared hyperplane has at least 1/8 uncovered
    density, and a rank-two addition also adds positive density.
  - Otherwise the first two flats have union of density 3/8 in
    the common hyperplane. An additional rank-one flat using that
    hyperplane would force its coverage above 3/8, impossible.
    In a different shared hyperplane the previous union covers at
    most 1/4, so the addition costs at least 1/8 and reaches the
    full cap (normal dimension four). A rank-two addition again
    exceeds the cap.

  Work in the quotient by the resulting normal span, padding the
  quotient to four bits if necessary by taking a product with free
  coordinates. The union has at most eight of the sixteen points and
  is not contained in a hyperplane. The included finite verifier
  enumerates the 140 affine two-flats and the 30 affine hyperplanes,
  then checks all 33,896 eligible point sets; each contains at most
  seven affine two-flats. This bounds the number of distinct B_i.

  For a common B_i bucket, the A_i vector is zero off that
  density-1/4 flat and is uniform on an affine image inside it.
  If the image contains zero, the entropy is bounded by that of
  zero-inflated uniform m bits; its entropy per bit decreases with
  m by the chain rule and exchangeability. If the image excludes
  zero, its rank is at most m-1, giving h(1/4)+(m-1)/4. In either
  case for m>=4 the rate is no larger than the four-bit point
  ratio. The buckets of size at most three leave at most 21
  residual singletons at the host.

For the residual group, use the old c3 rate and charge the host once
at h(theta)/theta per unit. The residual influence divided by the
host influence is at most 21 p/theta; the resulting weighted rate
is below 3.705829. Groups are disjoint by assignment, and ordinary
host charges are used only from H(Z_R), never from the high budget.
The unconditional group entropies are valid for both conditional
low budgets. A rank-three singleton has no activation row and hence
none of these grouped coordinates carries an exceptional pivot
assignment.

## Assigning exceptional pivots

Choose the basis of N from original activation equations, keeping each
row's component provenance. The restriction of this basis to T is an
invertible square matrix. A nonzero determinant gives a matching of
all columns to distinct basis rows at nonzero entries. Therefore
each exceptional pivot may be assigned to one low component that
contributed a matched row. A component receives at most 3-t such
assignments. Nothing is charged to an exceptional nonpivot beyond
its base conditional bound b(17/64), and exceptional pivots are
not in the outside gate budget above, since eta>17/64.

For an assigned rank-two singleton there is at most one exceptional
pivot j, and its nonzero matrix entry means that flipping j toggles
this singleton's activation. Together with the two medium probes,
j gives three independent support columns. Let K count the medium
Fourier bits and Q be the high Fourier bit at j. For V=1, (K,Q)
has its fair independent-probe law. For V=0 write b_k for
Pr(K=k,Q=1,V=0), keeping r_k and q_k from the coupled singleton.
The entire charged high cost and the singleton row are bounded by

    (1-lambda)H(V|K)+lambda H(V|K,E_i)+(1+lambda)H(Q|V,K)
      + lambda H(E_i|K) - lambda.

The final two terms use the disjoint mutual information credit above,
since E_i is fair for the rank-two singleton.

Here E_i is the singleton activation bit determined by E. It is enough
for the high element of both entropy charges to use its own low
singleton and these two probes, even though W_R and other low bits are
available.

There is a finite exact constraint on the three mass vectors (r,q,b).
Fix the physical input outside the singleton and the three probe
coordinates. Its derivative is supported at exactly one point of that
three-bit cube; translate that point to zero. Translations do not
change a full Fourier marginal and simply translate the spatial
activation label in the mixed marginal. Let s be the minus section
of the sign on the three probes, normalized to s(0)=1, and let W_0
and W_1 be its two unnormalized two-bit Walsh transforms according
to the high pivot's physical bit. At medium label k, put u=W_0(k)-1
and v=W_1(k). The contributions to r,q,b, in units of 1/64, are
respectively 2u^2, 2(u^2+v^2), and (u-v)^2. These are averaged over
spatial restrictions, and the medium label is then aggregated by
its cardinality. Thus the same nine entries are in the convex hull
of 128 local tables. The certificate uses cross-entropy references
and an affine majorant on every such point, with the constraints
sum k*q_k<=3/8 and sum b_k=13/64. It bounds the whole pair cost
divided by p+17/64 by 3.740814. This is a finite convex certificate,
not a claim that its optimizer is globally realizable.

For any other component, the potential excess of an assigned
exceptional pivot over its target influence share is at most the
positive part of (1+lambda)b(17/64) - (3.744)(17/64).
The certificate budgets that excess up to 3-t times per component.
For a rank-one three-vertex component with t<3, within each active
high syndrome the low component activates over the remaining inputs
with probability 2^(1-t). Its spectral entropy is at most
h(2^(1-t))+3*2^(1-t) by including the switch and the three bits.
The high-syndrome activation probability is 2^t p, giving B<=5/4
for t=1 or 2; this leaves room for up to two pivot excesses. For
t=3 it has no activation row and takes its original direct bound.
Exceptional pivots matched to a rank-two singleton are already
paid in the joint row and incur no separate excess.

## Other component costs and verification

For an active rank-one three-vertex component, the quadratic part is
fixed. The linear coefficient vector is affine in the outside bits
on the affine activation event: each pivotal support is an affine
hyperplane fiber with fixed nonzero normal, whose offset is affine
on the projection. The Fourier coset modulo the rank-two row space
therefore either stays fixed or is uniform across the two cosets.
The old arbitrary mixing parameter can only be 0, 1/2, or 1; the
certificate takes the maximum of those exact three cases.

The certificate copies the scalar costs of the remaining original
component rows, including the other interacting pairs. For larger components the marginal costs dominate
both the direct and slice bounds by partial Parseval and conditioning.
The charge per unit of influence is at most the maximum over all rows,
which is strictly below 468/125. The largest row is the near-high internal partner charge. The normalized
bound also includes constant signs, for which H=I=0.

Run the standard-library-only exact scalar certificate with
`python3 -E -B check_budget.py` from this directory. It uses rational
bounds to logarithms from a positive atanh series with a geometric
tail. The scalar checker does not certify the analytic reductions or
the cited component theorem. The early-review questions are whether
selective conditioning preserves every reused slice estimate, whether
the joint table covers the rank-two singleton with retained high bits,
and whether a stronger quartic estimate supersedes this one.

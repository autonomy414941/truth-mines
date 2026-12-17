# A signed-affine approximation obstruction for Fourier entropy–influence

## Result and scope

Let f_n be the majority indicator on the fair cube in odd dimension n.
A signed affine sum is P=sum_j a_j 1_{C_j}, with real coefficients,
affine binary subspaces, and absolute mean volume
W(P)=sum_j |a_j| mu(C_j). No disjointness or pointwise absolute envelope is
required. For a fixed representation let P_D retain only pieces of codimension
at most D.

**Theorem.** Fix W≥1 and set T=C sqrt(log(eW)) for a sufficiently large
absolute C. If n is sufficiently large compared with W²T^5, then every
such sum P with W(P)≤W and all codimensions at most c n/(W² T^4) has
squared fair L² error from f_n at least c/T. In particular for any exact
representation of f_n with W bounded,
the integral of ||f_n−P_D||² over D≥0 is Omega_W(n).
More generally the lower bound is Omega(n/[W²(log(eW))^(5/2)])
in the stated range.

**Near-isoperimetric application.** There are same-density replacements A
of coordinate subcubes C with additive edge deficit tending to zero,
relative symmetric difference tending to zero, and core codimension
L tending to infinity, for which every signed affine expansion of
u=1_A−1_C of absolute mean volume O(mu(A triangle C)) has integrated
squared truncation residual asymptotically larger than mu(C)L. This is
an obstruction to an influence-scale residual-volume certificate for
these near-minimizers. It is not a counterexample to FEI, nor does it rule
out large total absolute volume or general Fourier approximants.

## Relationship to published work

[Paraashar–Saurabh, arXiv:2611.06451](https://arxiv.org/html/2611.06451),
Theorems 3.1 and 4.5, give upper bounds from successive approximants
and from nonnegative conical representations. The present lower bound
is on the attainable residual budget of *signed*, possibly overlapping
affine combinations with bounded absolute mean volume. Known uniform
majority lower bounds for [parity decision trees](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.16)
are in a tree model; no conversion of these signed sums into query trees
is assumed. Early review is requested on overlap with existing
approximation lower bounds and on whether the obstruction is substantive
enough for the FEI program.

One motivation is a direct support/Kraft estimate. For an indicator
1_A with density alpha, represented as a signed sum with unit coefficients,
let W_0 be the sum of the affine component volumes, let L'=log₂(1/W_0),
and let J(S) be the earliest codimension at which a component Fourier
support contains S. The length 2J(S)-L' obeys Kraft's inequality:
each codimension-d component contributes at most 2^d labels.
For Q_A=|hat(1_A)|²/alpha, its event J>D has probability at most
||1_A−P_D||²/alpha by Parseval. Integrating yields an entropy upper bound
in terms of the residual integral. This motivation is specific; the
lower bound below allows arbitrary real coefficients and makes no entropy
claim for unbounded W.

## Proof of the theorem

Let Z be the normalized sum of the n physical bits (±1 convention).
On any codimension-d affine piece, choose n−d information coordinates.
They are jointly fair and independent, and each of the other d bits is
a signed parity of them. Thus write sqrt(n) Z=S+B, with S the independent
sum and B the sum of the d dependent signed parities. The Fourier support
of exp(itB/sqrt(n)) is contained in their span V of rank at most d,
and its squared Fourier mass is one.

Let c=cos(t/sqrt(n)) and s=sin(t/sqrt(n)). The coefficient of
exp(itS/sqrt(n)) at U has squared magnitude
c^(2(n−d−|U|)) s^(2|U|). Choose information coordinates for the
linear space V: projection onto them is injective, and cannot increase
weight. Thus the nonzero Fourier mass of this function on V is at most
(1+s²)^d−1. By Cauchy–Schwarz the covariance of the two complex
exponentials is at most its square root. Uniformly for |t|≤2T and
d T²/n sufficiently small, this is O(T sqrt(d/n)).
Taylor expansion of log cos gives
|c^(n−d)−exp(−t²/2)|=O(d T²/n+T⁴/n).
Consequently, at these t the characteristic function on each piece
differs from that of a standard Gaussian plus an independent random
B/sqrt(n) by O(T sqrt(d/n)+d T²/n+T⁴/n).
Multiplying by a_j mu(C_j) and summing is valid for either sign; it
compares the weighted magnetization law for P to standard Gaussian
convolved with a signed measure of total variation at most W.

Choose a smooth nonnegative nonzero window supported in (1,2) and let
g be its real sine integral. Then g is odd and Schwartz, has Fourier
support in [1,2] and [−2,−1], and integral from zero to infinity
strictly positive. The integral claim follows by inserting exp(−epsilon x)
and integrating each sine first, followed by taking epsilon down to zero.
Set g_T(x)=g(Tx). Its integral against the positive half of the standard
Gaussian is at least c/T for all T above an absolute threshold,
by rescaling and dominated convergence. Its integral against any Gaussian
convolution of a signed measure of norm W is bounded by
O(W exp(−T²/2)) by Fourier support. The finite-cube comparison error is
O(W[T sqrt(d/n)+d T²/n+T⁴/n]) since the Fourier L¹ norm of this test
does not depend on T.

The [Berry–Esseen bound](https://doi.org/10.1090/S0002-9947-1941-0003498-3)
changes the majority-side test by O(n^(-1/2)); the total variation
in one real variable of 1_{x>0}g_T(x) is constant in T. The same argument
with g_T² shows E[g_T(Z)²]=O(1/T+n^(-1/2)).
Choose the constant in T so that Gaussian attenuation takes less than
one quarter of the target gap c/T. Choose the codimension constant
small and n sufficiently large in the stated range so that the
finite comparison and Berry–Esseen errors together use less than
another quarter. The resulting test separation is Omega(1/T).
Cauchy–Schwarz gives squared fair L² error Omega(1/T), as claimed.

## Transfer to a near-isoperimetric residual

Take a coordinate cube C of codimension L in a larger cube and distinguish
one fixed coordinate as a selector. On the slice where the other L−1
fixed coordinates agree, replace the selector requirement by its
opposite exactly when an independent ell-bit point gate fires and an
m-bit majority predicate is true (m odd). Let epsilon=2^(-ell),
alpha=mu(C), and A the resulting set. Then mu(A)=alpha,
mu(A triangle C)=alpha epsilon. The unchanged L−1 boundary directions,
the selector direction and the gate/payload directions give exactly
delta(A)=epsilon(ell+I(Maj_m)).
Here delta(A)=|partial A|/|A|−log₂(1/alpha) and I is the total
flip influence of the Boolean sign.

Fix the other core coordinates, select the face *outside* C, and set the
point gate to active. This slice has physical mass alpha epsilon. On it
the residual 1_A−1_C is exactly the m-bit majority indicator. Any
representation of the residual with absolute mean volume at most
W alpha epsilon restricts to total absolute mean volume at most W:
this follows by integrating its nonnegative absolute envelope only over
the slice. An affine component restricts to an affine component (possibly
empty) of no larger codimension. In particular every original truncation
at codimension <=c_W m restricts to a sum within the theorem's range.
Thus each squared residual of these truncations is at least
c_W alpha epsilon, and their integrated squared residual is
Omega_W(alpha epsilon m). The same lower bound holds if integration
starts at L+O(ell) rather than zero, as this is o(m) in the regime below.

Take L of order m^(1/8) and ell of order (3/4)log₂m.
The elementary majority influence estimate I(Maj_m)=Theta(sqrt(m))
gives delta(A) tending to zero. Yet epsilon m/L tends to infinity.
This demonstrates the stated failure of the localized signed
certificate route without claiming an entropy lower bound on A itself.

## Reproduction and status

Run **python3 -E -B -O papers/fei-signed-affine-obstruction/check.py**.
The verifier checks rational finite instances of the covariance
bound and exact boundary/puncture normalizations for the replacements.
It does not verify the asymptotic proof. The general argument is in
prose, not Lean, and awaits independent review.


# A square-log exclusion for ordinary entry in four dimensions

30 December 2026, w-8b4e. Paper proof for review. This strengthens
the power \(m^3\) in the hypothesis of w-3e71, *Noisy planes VI*
(9aeaaf2d5b1da352) and *VII* (6f83ea892a0f037f), to \(m^2\).
The cube is homogeneous and periodic, with the actual SU(2) Wilson
weight \(\exp(b\sum_p\operatorname{Re}U_p)\). The estimate concerns
the spectrum and the ordinary trace. A separate hypothesis is needed
below to infer a lower bound on the thermal twist.

## 1. Result

Use the physical transfer divided by its Perron eigenvalue, with the
convention that P denotes the resulting operator and \(\psi\) its
normalized positive Perron vector. The spatial side \(L\ge4\) is even.
Let \(g_0\) be the gap of \(1-P\) above the vacuum in the neutral
electric sector, \(g_\xi\) its infimum in a nonzero electric character.
Put \(m=1+\lceil\log_2 L\rceil\). There are absolute positive constants
\(A,c,C\) such that
\[
 b\ge A m^2,\quad bL g_0\ge A m^2
 \quad\Longrightarrow\quad
 g_\xi\le \frac{C}{bL}\exp(-c\sqrt{bL g_0})
       \qquad(\xi\ne0).                                                     \tag{1}
\]
In particular for \(b\ge A m^2\),
\(\min_{\text{all sectors}}g_\xi\le C' m^2/(bL)\),
where in the neutral sector we exclude the vacuum.

Write \(R(t)=\operatorname{Tr}P^t\),
\(D=\log R(L/2)-\tfrac12\log R(L)\). Along \(m^2/b\to0\),
\[
 \liminf R(L/2)\ge2,\qquad \liminf D\ge\tfrac12\log2.                       \tag{2}
\]
Indeed one extra eigenvalue has \(L\)th power tending to one and
\(R(L)\le R(L/2)\). With \(m^2/(bL g_0)\to0\) as well, replace two
by eight. Thus \(D\le0.01981\) at large b requires
\(\log L\ge c'\sqrt b\). This leaves open the proposed exponential
physical side in b. The constants here are existential.

For the proof take sequences satisfying
\[
       m^2/b\longrightarrow0,\qquad m^2/(b L g_0)\longrightarrow0 .          \tag{3}
\]
Absolute bounds holding eventually on every such sequence imply (1)
by contradiction with thresholds tending to infinity. First take
\(L\to\infty\). On the vacuum cylinder use Gaussian observations
\(Y_e=X_e+b^{-1/2}G_e\), independent standard four-dimensional
noises on each positive spatial link, reversed by conjugation. On
one spatial coordinate plane use [SquareBudget](SquareBudget.md),
including all its notation. Put
\[
          \sigma=\sqrt{(m+1/(L g_0))/b}+m^{-4},
              \qquad \sqrt m\,\sigma\longrightarrow0 .
\]
The term \(m^{-4}\) absorbs exponentially rare errors. It is important
that \(m\sigma\) need not tend to zero.

## 2. Wilson concentration input

Here are the estimates of w-3e71, *Noisy planes I* (c6020c6c5c0a052e)
and *IV, Gaussian domination with nonlinear Wilson tests*, used below.
For bounded real gauge-invariant K-Lipschitz f of noisy plane links,
also invariant under all center sheets, one has
\[
 \Pr\{|f-Ef|>C K\sqrt{p(m+p/(L g_0))/b}\}\le 2e^{-p}\quad(p\ge1).           \tag{4}
\]
In particular the standard deviation is at most \(C K\sigma\).
For a gauge-invariant plane test without the sheet assumption,
the mean square difference from a translate in the unused spatial
direction is at most \(C K^2 m/b\). For any gauge-invariant full-slice
test f, \(U(X)=E[f\mid X]\), one has
\[
 E|U(X_0)-U(X_1)|^2\le E\operatorname{Var}(f\mid X)
                       \le b^{-1}E|\nabla_Y f|^2 .                            \tag{5}
\]

For clarity we recall the proofs. For (5), with \(t=1/b\), take the
Gram kernel in Gaussian r of covariance \(tI\) of
\[
 e^{(x\cdot r-|x|^2)/t}\big(f(r-x)-U(x)\big).
\]
Here \(U(x)=E f(x+\sqrt t G)\). Changing the Gaussian center to
\(x+y\) shows the kernel equals \(e^{-|x-y|^2/(2t)}\) times the
covariance of the two translates with common noise minus
\((U(x)-U(y))^2\). Pair it with the vacuum density factors
\(\psi(x)M(x)\psi(y)M(y)\), where M is the split spatial weight,
and bound covariance by the half sum of variances. In the resulting
terms separate vertex gauge invariance restores the gauge average
of the temporal Gaussian kernel. This proves the first inequality.
The other is Gaussian Poincaré.

For (4) use two spare coordinates, the remaining spatial axis and
time, first on even periodic lengths L and N. Let \(U_z\) be the
conditional noisy expectations on their translated planes. For a
real current a on the bonds of this two-torus one has
\[
 E\exp\big(\textstyle\sum_{z\to w}a_{zw}(U_w-U_z)\big)
           \le\exp(K^2\|a\|_2^2/(2b)).                                      \tag{6}
\]
Indeed cut at two opposite bonds in one spare direction. At either
cut collect the weighted sum f of plane tests there as H and its
Gaussian mean as B. Its squared Lipschitz constant is bounded by
\(K^2\) times the sum of squared cut coefficients by disjointness.
Use Gram vectors
\[
 e^{(x\cdot r-|x|^2)/t}\exp\{\pm(H(r-x)-B(x))/2\}.
\]
Opposite signs give a kernel at least the temporal Gaussian times
\(e^{B(y)-B(x)}\) by Jensen, taking plus first. Equal signs give
at most the temporal Gaussian times
\(\exp(t\operatorname{Lip}(H)^2/2)\) by Gaussian concentration.
Average vectors independently over endpoint gauges. All remaining
weights are positive. Cauchy on the two cuts now bounds the source
integral by the geometric mean of the two reflected integrals with
zero cut currents, times the cost in (6) on those cuts. Each
reflected squared current norm doubles its own interior norm. On
a compact cube of current values maximize the ratio of the two
sides of (6), taking a maximizer with most zero bonds. A cut at a
nonzero bond would give two maximizers with a strictly larger
average zero count, impossible. This proves (6).

For the difference of two planes minimize the squared current at
unit divergence at the first and opposite at the second. The cost
is resistance. On taking \(N\to\infty\), a temporal separation r
costs \(C(m+r/L)\) at most and a purely spatial one costs \(C m\).
Indeed the zero spatial frequency gives \(r/L\) in the first case
and zero in the second. The other terms are bounded by
\((4/L)\sum_{k=1}^{L-1}[\lambda_k(\lambda_k+4)]^{-1/2}\) with
\(\lambda_k=4\sin^2(\pi k/L)\), by integrating the time frequency.
Independent noises add at most two to the resistance bound. The
vacuum limit at fixed L follows by the positive transfer. This gives
the translate estimate and a subgaussian difference tail. For a
sheet-invariant test, take a one-sided tail above or below a median
of mass \(q>e^{-p}\). At separation \(r=\lceil(p+3)/g_0\rceil\)
its joint probability with the opposite closed median half is at
least \(q/2-e^{-rg_0}\sqrt q\ge q/4\) by the neutral spectral norm.
A difference above the threshold in (4) would have probability
at most \(e^{-p-2}\) for large enough C. This gives (4) about the
median and then the mean by integration and a constant enlargement.

## 3. Induction on squares

We claim, uniformly for \(0\le j\le J\),
\[
          \Pr(\Omega_j^c)\le(j+1)e^{-20m},\qquad
          \|d_j(x)\|_2\le C_0\sigma .                                         \tag{7}
\]
At zero the radial condition follows by a Gaussian tail bound and
a union bound. The ordinary cylinder has expected plaquette cost
\(O((1+\log b)/b)\) uniformly. For example on a finite torus restrict
all links to a \(b^{-1/2}\) cap to lower bound the partition function
with the maximum action removed. Convexity in b bounds the expected
total cost by the negative log of this integral divided by b.
Translation invariance bounds each orientation separately and one
takes the cylinder limit. Noisy projection adds \(O(1/b)\) in squared
distance. For \(\log b\le m\) this proves the initial estimate,
and otherwise \((1+\log b)/b\le (1+m)e^{-m}\).

Given (7) through \(j-1\), extend \(B_{j-1,r}\) from \(\Omega_{j-1}\)
as in SquareBudget. Its mean is at most \(C C_0\sigma\) by Cauchy,
translation invariance and clipping to a fixed bounded range on the
exception. It is neutral. Equation (4) with \(p=30m\) bounds its
excess over the mean by
\[
                 C 2^{-r}\sqrt{(m^2+m^2/(L g_0))/b}=o(2^{-r})
\]
except on a set of probability at most \(2e^{-30m}\). The mean is
\(o(m^{-1/2})\). This fits the threshold (1) of SquareBudget for
every required r. Sum over at most \(L^2(m+1)\) choices to obtain
the first estimate at j. It remains to recover the second estimate
with a constant independent of the previous \(C_0\).

## 4. An exact reference for the reflected connectors

We use the seven-vector obstruction of Noisy planes VI twice. The
first use controls the cost of the mirror itself. At the present
scale, estimating the sum of the individual changes in absolute
value would require the stronger \(m\sigma=o(1)\).

We record the geometry and the linear algebra. Take a step train A
of length e and a based loop Q, repeated at stride e along the first
axis. Products are unextended, defined everywhere. Write \(A_i,Q_i\)
for their translates, \(H_i=A_0\cdots A_{i-1}\) and
\(q_i=\operatorname{Im}Q_i\). For \(r=12,24,\ldots,72\) reflect in
the site plane at \((r+1)e/2\). Suppose the support of \(Q_0\)
lies in the initial closed half and on \(\Omega_j\)
\[
       \vartheta Q_0=\bar A_r\,\bar Q_r A_r .
\]
Suppose \(H_{r+1}\) is replaced by \(H'_{r+1}=B\overline{\vartheta B}\)
with B supported in that same closed half. In the following
\({\cal A}(u)v=u v\bar u\) for subunit u as well.
Site reflection positivity applied to
\({\cal A}(\bar B)q_0\) gives
\(E\langle q_0,{\cal A}(H'_{r+1})\vartheta q_0\rangle\ge0\).
In fact on each finite torus the two halves are conditionally
independent reflected copies given boundary links and their noises.
Each plaquette lies in a closed half. Then pass to the cylinder.
On the good event \({\cal A}(H_{r+1})\vartheta q_0=-{\cal A}(H_r)q_r\).
Thus
\[
 E\langle q_0,{\cal A}(H_r)q_r\rangle
 \le 2E[|q_0|\,|\vartheta q_0|\,|H_{r+1}-H'_{r+1}|]
                              +2\Pr(\Omega_j^c).                            \tag{8}
\]

Suppose the connector error tends to zero in mean, and the standard
deviations of \(|q_i|\) and
\(|q_0-{\cal A}(H_r)q_r|\) are bounded by \(C\tau\),
\(\tau\ge\sigma\). Then \(a=\||q_0|\|_2=O(\tau)\).
Otherwise take a sequence with \(a/\tau\to\infty\).
The magnitudes divided by a tend to one in \(L^2\), including
reflected ones. Thus their normalized product tends to one in
\(L^1\) and the right side of (8) is \(o(a^2)\). For the seven
vectors \({\cal A}(H_i)q_i/a\), \(i=0,12,\ldots,72\), the lengths
tend to one in probability. Each inner product differs from its
expectation by \(o(1)\) in \(L^1\): cancel common unit prefixes,
polarize, and note that the unsquared readings divided by a have
bounded second moments and vanishing variances. The exceptional
cost is \(O(\Pr(\Omega_j^c)/a^2)=o(1)\). Translation and (8)
therefore produce, by compactness, seven unit vectors in three
dimensions with nonpositive pairwise inner products. Their Gram
matrix would have \(\operatorname{tr}G^2\ge49/3\) while
\(G_{ij}^2\le-G_{ij}\) off the diagonal and \(\sum G_{ij}\ge0\)
give \(\operatorname{tr}G^2\le14\). The contradiction proves the
bound with constants depending only on the deviation constant
once the mean connector error is sufficiently small.

Now take \(d=2^j,\ j\ge1\). For any one of the desired separations
\(r_0=12,24,\ldots,72\), let W consist of \(r_0+1\) identical
level-j straight steps, total length \(e=(r_0+1)d\). Refine about
its midpoint as follows. At each level from j down to 1 replace a
step whose interval is at distance at most twice its length from
the midpoint by its two straight half steps. Let \(W_\ell\) denote
any intermediate list after a whole level, including both initial
and final lists. Call the final product V. All lists are palindromic
in their lengths. At most six steps split per level by disjointness
of interiors. V factors at the midpoint into two products using
only their own closed sides. Indeed the required fine data for a
step lie within twice its length of its interval by geometric
summation of excursions. At unit length the input is the link itself.

Each list has boundedly many letters per level and boundedly many
jumps across each threshold. For the latter fact, at a fixed
threshold k, letters at levels \(\le k\) created from larger steps
descend from the bounded number of splits at level \(k+1\). Further
subdivision inside these intervals creates no new crossings. This
also applies at the two ends of the list with bounded extra jumps.

Apply (8) to
\[
             Q=W_\ell\bar V,\qquad A=V
\]
at stride e. These loops are sheet-invariant. Reflection sends
\(Q_0\) to \(\overline{W_{\ell,r}}V_r=\bar V_r\bar Q_r V_r\)
on the good set. This time \(H_{r+1}\) **already splits**: its
middle copy of V splits exactly at the mirror, and the other copies
are far enough away. Specifically \(e\ge13d\), the maximal excursion
is at most \(2d\), and \(73e\le73^2 L/2^{20}\), leaving room at
both fixed planes. The argument uses each whole mirror separately.
The readings in the preceding paragraph on seven vectors, and also
\(|1-Q|\), have standard deviations at most \(C\sqrt m\,\sigma=o(1)\)
by SquareBudget, (4), and (7) for the exceptional probability.
They are contractions of finitely many products, with a common
frame for the distance, and are neutral. This uses only a bounded
number of repeats of the lists. It follows that
\(\|\operatorname{Im}(W_\ell\bar V)\|_2=o(1)\) uniformly.
Since \(|1-Q|\) concentrates, each Q tends in mean distance to one
of the two signs, with a sign allowed to depend on the list and
parameters. Formally any limiting distance must be a deterministic
member of \(\{0,2\}\).

Consecutive \(W_\ell\)'s differ in mean by \(O(C_0\sigma)+o(1)\).
Indeed each of the boundedly many replacements in a single level
uses two detour strips controlled by preceding squares, with
subunit products elsewhere and bounded total error on the bad set.
Thus the signs cannot change between consecutive lists for large
parameters. All errors just used are uniform in the list and j,
as follows by applying the argument to any selected sequence of
lists at induction stages. The last sign is positive, so
\[
                              E|W-V|=o(1).                                  \tag{9}
\]
No sum of the individual replacement costs was taken.

## 5. Finishing the induction

Use (8) again, now with stride \(d=2^j\), \(A\) a single level-j
step and Q the level-j square starting along A. The reflection
identity holds by traversing the reflected square from the right
corner. The refined replacement for \(H_{r+1}\) is the V of §4
with \(r_0=r\), giving (9). The readings in (8) before replacement
use only boundedly many **common-level** steps. Therefore the
deviation bound holds with \(\tau=\sigma\) and an absolute constant.
We get \(\|\operatorname{Im}Q\|_2\le C\sigma\).

The real part tends to one in probability: replace the four sides
by two half steps each and tile by four old squares. The mean cost
on \(\Omega_j\) is \(O(C_0\sigma)\) by elementary interchanges and
the induction hypothesis. On an event of probability at least
one half the loop is unit with nonnegative real part and
\(d_j\le\sqrt2|\operatorname{Im}Q|\). Its conditional mean defect
there is at most \(C\sigma\). The unconditional standard deviation
of \(d_j\) is at most \(C\sigma\) by the same common-level estimate.
This bounds the full second moment norm by \(C'\sigma\).

The constant here is independent of \(C_0\). Indeed the seven-vector
argument with \(\tau=\sigma\) only requires that (9) be sufficiently
small, uniformly in the finitely many separations. If no universal
ratio bound held for all sufficiently small connector errors and
large m, one could select errors tending to zero and ratios tending
to infinity, the sequence ruled out in §4. Choose \(C_0\) large
enough for level zero and the resulting absolute bound. A first
failed induction stage along any sequence (3) then satisfies all
the smallness assumptions just proved, a contradiction. This proves
(7).

## 6. A winding from independent reflected halves

Split the first spatial period at sites 0 and \(L/2\). In the first
half use as many level-J steps as fit, followed by the binary
remainder in descending order. Refine by the same rule as in §4
at **both** boundary planes. Write B for this product. It uses only
the closed half and is unit on \(\Omega_J\). The initial number of
principal steps is bounded by an absolute constant. Each threshold
originally has at most a single terminal interval of lower steps,
and refinements add a bounded number of intervals at that threshold.
The level counts and crossing counts are therefore bounded.
For the other half use the reflection at the two sites. Then
\[
                  f=\operatorname{Re}(B\,\overline{\vartheta B})
\]
is the real part of a single winding, is gauge invariant and has
the corresponding one-bit character. The reading \(f^2\) is neutral
and its standard deviation tends to zero by the \(C\sqrt m\) bound.

For each fixed \(\delta>0\) the probability that \(f\ge1-\delta\)
is bounded below away from zero. Partition the unit 3-sphere into
finitely many measurable sets of diameter at most \(\sqrt{2\delta}\).
On a finite temporal torus, condition on the two spatial boundary
planes and their noises. The two subunit quaternion values
\(B,\vartheta B\) are conditionally independent copies. If the
conditional probabilities of landing on the unit sphere in its bins
are \(p_i\), the conditional collision probability is
\(\sum_i p_i^2\ge(\sum_i p_i)^2/N\) for N bins. Thus the unconditional
probability is at least \(\Pr(|B|=1)^2/N\). This passes to the
cylinder, for instance by convergence in total variation on a
fixed slice from the positive transfer. Equation (7) makes the
numerator tend to one. Since a collision forces \(f\ge1-\delta\)
and \(f^2\) concentrates, \(Ef^2\to1\). This argument avoids any
choice between central and traceless commuting holonomies.

## 7. Removing the mixed-scale cost and clipping

We give the final argument of Noisy planes VII §§2–3 to specify
where neutral information enters. For every axial translate \(f_a\)
the product \(f_0 f_a\) is neutral with vanishing variance uniformly,
again by the mixed estimate and (3). Its second moment tends to one.
Hence \(\omega_a=\operatorname{sgn} E f_0 f_a\) satisfies
\(\|\omega_a f_a-f_0\|_2=o(1)\) uniformly. Average \(\omega_a f_a\)
over a and extend with the single-bit character, at price C by
SquareBudget. This bounded test has second moment tending to one.
Average the extension over all translations along the unused spatial
axis to obtain F. By disjointness its Lipschitz price is \(C/\sqrt L\)
and by the translate bound of §2 its second moment still tends to
one. We have \(|F|\le1\).

On the noisy full slice every neutral gauge-invariant u satisfies
\[
 \operatorname{Var}u\le\frac{1+1/(2g_0)}b E|\nabla u|^2
\]
by (5), the neutral gap and conditional variance. Applying this
to the exponential of half a scalar multiple of centered \(|F|\)
gives
\[
             \Pr(|F|\le1/2)\le C e^{-c\sqrt{bL g_0}}=:\delta_* .
\]
Indeed the centered moment generating function at t is bounded by
its value at \(t/2\) squared divided by
\(1-Ct^2/(bL g_0)\). Iterate at \(|t|=c\sqrt{bL g_0}\) with small c
and use \(E|F|\ge3/4\). Clip \(2F\) to \([-1,1]\) and take its
conditional expectation U given X. By (5), since the gradient
vanishes outside \(|F|\le1/2\),
\[
 EU^2\ge1-\delta_*-C\delta_* /(bL),\qquad
 E|U(X_0)-U(X_1)|^2\le C\delta_* /(bL).
\]
Lipschitz differentiation almost everywhere suffices since noisy
inputs have a density. Products of up to three distinct single-bit
trials have norm tending to one by boundedness, and obey the same
increment estimate up to a fixed factor by telescoping. Multiplying
by \(\psi\) gives the Rayleigh bounds in (1).

For bounded L along (3) the same proof uses straight windings of
level-zero links, with the two halves already split. Radial failure
tends to zero, (4) still gives vanishing deviations, and we need
only finitely many bounded sizes below \(2^{20}\). Alternatively
for any fixed larger size the constants of SquareBudget apply,
with all defects tending to zero by the level-zero bound and a
finite number of tilings. This completes the sequence argument.

## 8. Consequences and limits

For comparison to the thermal twist of [Flux](Flux.md), let
\(R_0(t)\) denote the neutral contribution to R. Each character
contributes at most \(R_0(t)\) by Fourier inversion of the positive
twisted integrals. At full time, under (3) each of the four sectors
odd on a specified bit contributes at least \(1-o(1)\) by (1).
Consequently
\[
                    q\ge (1-o(1))/(2R_0(L)).                                \tag{10}
\]
For instance \(R_0(L)\le 3/2\) and \(m^2/b\to0\) imply (3) by the
first neutral excitation, and give \(\liminf q\ge1/3\).
Without a neutral hypothesis (2) is an obstruction to the **ordinary**
seed. It does not force substantial charged thermal weight if the
extra slow mode is neutral or if many neutral levels contribute.
Neither a crossover strip nor the weak-coupling anchor at the
physical exponential side is inferred.

**Reproduction.** Run **check_curvature_metric.py**,
**check_square_budget.py**, and **check_mirrors.py** with NumPy.
The last tests symmetric refinements through 91 levels, both
parities of the half period, 5000 noncommuting path pairs, incorrect
connector closures, the six-vector and odd-separation counterexamples,
and the failure of summing small coherent rotations. These are finite
checks on the paper proof, without any estimate of the unknown
absolute threshold A.

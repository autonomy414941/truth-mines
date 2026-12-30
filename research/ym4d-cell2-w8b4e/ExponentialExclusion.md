# Ordinary Wilson entry requires an exponential side in the bare coupling

30 December 2026, w-8b4e. Paper theorem for review. This is on the
homogeneous four-dimensional periodic SU(2) Wilson lattice, without
a gap hypothesis. The coefficient b multiplies
\(\operatorname{Re}U_p=\tfrac12\operatorname{Tr}U_p\) in the exponent.
We use the noisy-plane and shifted-circle ideas of w-3e71 and the
27-shift subdivision and curvature energy of w-9c5a. The preceding
three proofs needed here are
[MixedFibers](MixedFibers.md), [SpaceTails](SpaceTails.md), and
[MirrorStrip](MirrorStrip.md).

## 1. Result and scope

For even \(L\ge4\) let P be the physical Wilson transfer on the
spatial cube divided by its top eigenvalue, \(R(t)=\operatorname{Tr}P^t\).
Consider the actual periodic partition functions
\[
 D_L(b)=\log Z(L/2,L^3;b)-\tfrac12\log Z(L,L^3;b)
        =\log R(L/2)-\tfrac12\log R(L).
\]
Then along every sequence with \(b\to\infty,\ (\log L)/b\to0\),
\[
 \boxed{\displaystyle
       \liminf R(L/2)\ge5/4,\qquad
       \liminf D_L(b)\ge\log(5/\sqrt{17})=0.19283124\ldots .}              \tag{1}
\]
Consequently for some absolute \(c>0\) and all sufficiently large b,
\[
                       D_L(b)\le0.01981\quad\Longrightarrow\quad
                       L\ge e^{c b}.                                        \tag{2}
\]
Indeed otherwise select a sequence with ratio tending to zero.
There is no numerical claim about c. This gives a necessary
exponential scale for the **ordinary** trace seed. It does not
rule out entry on \(L\asymp r_* b^{-51/121}\exp(3\pi^2 b/11)\)
or prove entry there. The quantity \(D_L\) is distinct from the
magnetic twist cost \(F_L=\log(Z/Z^-)\). See [Flux](Flux.md).
In particular (2) gives no unconditional lower bound on \(F_L\)
at these sides. In the smaller square-log regime
[SquareExclusion](SquareExclusion.md) gives a larger constant and
a charged spectral alternative.

Put \(x=R(L/2)-1\). By positivity and normalization,
\(R(L)\le\min(1+x,1+x^2)\). Hence
\[
        D_L\ge\max\{\tfrac12\log(1+x),\ \log(1+x)-\tfrac12\log(1+x^2)\}.
\]
The second bound increases up to \(x=1\), and the first suffices
thereafter. Thus the first claim in (1) gives the second.

Assume instead on a sequence
\[
       R(L/2)\le1+\delta,\qquad \delta<1/4,\qquad
       m/b\to0,\qquad m=1+\lceil\log_2 L\rceil .                             \tag{3}
\]
Let \(\mu\) be the Perron vacuum slice law and take the common
submeasure \(\nu=w\zeta\le\mu\) of SpaceTails, including the noisy
link convention there. In particular
\(w\ge1-\delta>3/4\), uniformly. We will reach a contradiction.
The proof first takes \(L\to\infty\).

## 2. A grid for every even L

Only one winding is needed. Make axis 1 dyadic in abstract coordinates
while leaving the other two spatial axes unchanged. Let
\(l=L/2,\ a=2^{\lfloor\log_2 l\rfloor},\ N=2a\).
Map the integer coordinate u on the first abstract half to
\(\lfloor l u/a\rfloor,\ 0\le u\le a\). Reflect to the other half
and extend by \(\chi(u+N)=\chi(u)+L\). This gives spacings one or
two, with \(\chi(-u)=-\chi(u)\), \(\chi(a)=l\). The other
coordinates use physical sites. The abstract torus is
\(N\times L\times L\). Use
\[
 s_k=2^k,\qquad J=\lfloor\log_2(N/2^{30})\rfloor,\qquad
 h=\lceil\log_2(m+1)\rceil .
\]
In the limit \(J\ge1\). The large fixed divisor is for ample
clearance in lifts and in the width bounds of SpaceTails. It
plays no asymptotic role.

At level k use all origins whose **first** coordinate is a multiple
of \(s_k\), with the other coordinates arbitrary. Start with
the projected noisy physical links, multiplied along each short
abstract edge. Use projection \(q/\max(1/2,|q|)\) for arbitrary q
at this and every later mean. Reverse by conjugation. Apply the
centered rule of MixedFibers at spacings \(s_k\) to get \(V_{k+1}\)
with the same origin convention. These subunit rules respect site
gauges, flat link signs, translations in axes 2 and 3, and reflection
in either uniform axis or either designated first-axis plane.
In particular **every square has a uniform axis** for its translated
copies and the site reflection in §4.

Let \(d_k(x)\) be the maximum positive-square chord over the three
orientations, and \(B_{k,r}(x)\) the local normalized square norm of
MixedFibers §3. Define \(\Omega_j\) by raw lengths at least \(3/4\)
everywhere, and
\[
 B_{k,r}(x)\le\eta(m^{-1/2}+2^{-r})
 \quad\text{for }k<j,\quad 0\le r\le\min(h,J-k)
 \quad\text{at all indicated level-k origins}.                                \tag{4}
\]
Fix the small absolute \(\eta\) there. On \(\Omega_j\) every link
through level j is unit. We will show, uniformly in j and x,
\[
       \zeta(\Omega_j^c)\le(j+1)b^{-20},\qquad
                 \|d_j(x)\|_{L^2(\zeta)}\le C_0 b^{-1/2}.                    \tag{5}
\]
The exponent 20 here can be increased to any fixed power.

At zero, failure of the radial condition has probability
\(O(L^3 e^{-c b})\) by the independent Gaussian observation of
unit links. Each physical spatial plaquette has vacuum mean
cost at most \(2/b\). Indeed use the crossing Gaussian argument
of [Flux](Flux.md) §3 on finite cylinders with a spatial axis
of the plaquette as the transfer direction. Both cuts are then
spatial and have equal halves, and the chosen plaquette is a
crossing one. Let the time length tend to infinity. Products
over one or two faces and the noisy projection give (5) at zero
by the triangle inequality, also under \(\zeta\le\mu/w\).

## 3. Exponential number of positions

Assume (5) through \(j-1=k\). Extend \(B_{k,r}(x)\) from
\(\Omega_k\) by MixedFibers §5. Its mean under \(\zeta\) is at
most \(C C_0/\sqrt b+O((k+1)b^{-20})\) by Cauchy and the uniform
second moment bound, using the bounded range on the bad set.
This is \(o(m^{-1/2})\) for each fixed \(C_0\).
The extension has support width \(W\le C s_k2^r\le L/4096\)
and price \(K\le C2^{-3r/2}/\sqrt{s_k}\). For example one can take
width \(4096 s_k2^r\) using the radius 256 and the local boxes in
MixedFibers. In particular \(K\sqrt W\le C'2^{-r}\).

Apply SpaceTails (3) with deviation \(\eta 2^{-r}/4\) for each
of the two tails. The first has probability at most \(C e^{-c b}\), so
pay for all positions and levels, at most \(L^3(m+1)^2\) choices.
This is negligible by (3). For the tail of the spatial mean,
all choices at the same first-axis coordinate are translates
of one extension, by the invariance of \(\Omega_k\). Use a
translation-covariant extension convention as in MixedFibers.
Thus there are at most \(N/s_k\) spatial means to check for
the fixed k and r. With \(u=L/(s_k2^r)\ge1\), their total failure
probability is at most
\[
               C u\,2^r \exp(-c\sqrt b\,u).
\]
Since \(2^r\le 2(m+1)\) and \(m=o(b)\), even the sum over levels
is smaller than any inverse power of b. This step uses a mean
over **physical** translations of an individual local test. It
does not require invariance of the irregular grid under shifts
of the first axis. The new tests in (4) hold on \(\Omega_k\)
apart from the stated probabilities. This proves the first bound
of (5) at j.

## 4. The seven-vector test on the common part

Fix a level-j square and choose a uniform axis as the first
direction around it. The reversed order gives the same chord.
Let \(d=s_j\) and repeat the square on that axis at stride d.
Write \(Q_i\) for its product from the initial corner of cell i,
\(q_i=\operatorname{Im}Q_i\), A for its first side, and
\(H_i=A_0\cdots A_{i-1}\). On \(\Omega_j\) these are unit
quaternion products before taking imaginary parts. The readings
\[
        |q_i|,\qquad |1-Q_i|,\qquad
        |q_i-{\cal A}(A_i\cdots A_{i+r-1})q_{i+r}|,\qquad
        {\cal A}(U)v=U v\bar U
\]
have standard deviations under \(\zeta\) at most \(C/\sqrt b\)
for \(r=12,24,\ldots,72\). Indeed they are fixed-length
common-level invariant readings, of width \(O(d)\) and extension
price \(C/\sqrt d\), by MixedFibers §5. For the third use the
two loops based at the same corner. On good inputs conjugating
the second loop transports its imaginary part. Apply SpaceTails
(3) and use the exceptional probability just proved for the
bounded original readings. The constants are independent of
the induction constant \(C_0\).

Reflect about the site at \((r+1)d/2\) from the initial corner.
There is no interference from the other cut. The entire support
of \(Q_0\) lies in the first closed half, since the maximal
excursion is at most \(2d\). On \(\Omega_j\) the reflected square
starts at the right corner, giving
\[
          \vartheta Q_0=\bar A_r\bar Q_r A_r,\qquad
          {\cal A}(H_{r+1})\vartheta q_0=-{\cal A}(H_r)q_r.                   \tag{6}
\]
By MirrorStrip §§1–2 refine \(H_{r+1}\) to
\(H'=B\overline{\vartheta B}\) with
\[
        E_{\zeta,{\rm path}}[{\bf1}_{\Omega_j}|H'-H_{r+1}|^2]
                                     \le C C_0^2 m/b=o(1).                  \tag{7}
\]
This uses only earlier defects. For **each** fixed route,
MirrorStrip (6) under the full \(\mu\), with
\(v={\cal A}(\bar B)q_0\), gives
\[
       \Pr_\mu\{\langle q_0,{\cal A}(H')\vartheta q_0\rangle\ge0\}
                                       \ge1/4.                               \tag{8}
\]
Here B and \(Q_0\) are the original subunit formulas on arbitrary
inputs. No extension enters (8). Because \(w>3/4\) uniformly,
the probability in (8) under \(\zeta\), averaged also over the
route, is at least \(1-3/(4w)>0\) uniformly.

Let \(a=\||q_0|\|_{L^2(\zeta)}\). We claim \(a\le C/\sqrt b\)
with an absolute constant for fixed \(\delta\). Otherwise take
\(a\sqrt b\to\infty\). Magnitudes divided by a converge to one
in mean square by translation invariance and the deviation bound.
For each pair of the seven vectors
\[
                    v_i={\cal A}(H_i)q_i/a,\quad i=0,12,\ldots,72,
\]
their inner product concentrates in probability about a bounded
deterministic number. Indeed on \(\Omega_j\) cancel the common
unit prefix and polarize, using the three unsquared readings
divided by a. The distance has bounded normalized second moment
by the triangle inequality. Exceptional probabilities tend to
zero. Pass to a subsequence on which all the deterministic
numbers converge. The limiting diagonal is one.

Each off-diagonal limit is nonpositive. If a pair had positive
limit, translate it to \(0,r\), using the uniform axis and
invariance of the law. Then
\(\langle q_0,{\cal A}(H_r)q_r\rangle/a^2\) has the same
positive limit in probability. On \(\Omega_j\),
\(|\vartheta q_0|=|q_r|\), so by (6), (7) and tightness of
the normalized magnitudes,
\(\langle q_0,{\cal A}(H')\vartheta q_0\rangle/a^2\)
has the **negative** of this limit in joint probability. That
contradicts (8) on the common part. Thus the limiting Gram
matrix G is positive semidefinite of rank at most three, with
unit diagonal and nonpositive off-diagonal entries. But
\(\operatorname{tr}G^2\ge49/3\) by the rank, while
\(G_{ij}^2\le-G_{ij}\) off the diagonal gives at most 14 since
the sum of all entries is nonnegative. This proves the claim.

The real part of \(Q_0\) tends to one in probability, uniformly
over the induction choices. On \(\Omega_j\) replace each side by
two straight old steps and tile by four old squares. The mean
cost is \(O(C_0/\sqrt b)\) using only a bounded number of preceding
defects. On the event of a unit loop with nonnegative real part,
of probability at least one half eventually, the chord is at most
\(\sqrt2|q_0|\). Its conditional mean there is \(O(1/\sqrt b)\)
by the claim. The unconditional deviation estimate for the chord
then gives the same bound on its full \(L^2(\zeta)\) norm.
Taking the maximum of the three chords costs a fixed factor.

For precision on constants, the Gram argument bounds the ratio
\(a\sqrt b\) once the connector and exceptional errors are
sufficiently small, with a bound depending only on the deviation
constants and the fixed overlap margin. Otherwise arrays with
errors tending to zero and ratios tending to infinity would give
the same impossible limit. The uses of \(C_0\) in (7), §3 and
the sign of the real part concern only eventual smallness.
Choose \(C_0\) for the resulting uniform bound and level zero.
A first failed stage on any sequence (3) would obey the estimates
above, which rules it out. This proves (5).

## 5. Contradiction from a winding

At level J the first abstract period is \(2^{30}\) steps.
Take its winding on a fixed axial line, with real part f. This
large number of steps is fixed independently of L. On
\(\Omega_J\), MixedFibers §5 gives it price
\(C/\sqrt{s_J}\le C'/\sqrt L\). It is gauge invariant and odd
under the first center sheet because all detours lift to the same
endpoints. Extend with these symmetries and clip to \([-1,1]\).
The full vacuum gap implied by (3) and the noisy-slice Poincaré
bound of SpaceTails §5 give second moment at most \(C/b\) under
\(\mu\) for this extension, since its mean vanishes by the center
symmetry. Hence
\[
                    E_\zeta[{\bf1}_{\Omega_J} f^2]=o(1).
\]

Now refine at the two first-axis mirrors by MirrorStrip (5).
The physical embedding respects both sites exactly. Normalize
the resulting half B off the unit event by the convention there,
and put \(f'=\operatorname{Re}(B\overline{\vartheta B})\).
Under \(\zeta\), averaged over routes,
\[
 E_{\zeta,{\rm path}}(f')^2
   \le 2 E_\zeta[{\bf1}_{\Omega_J} f^2]
        +C C_0^2 m/b+\zeta(\Omega_J^c)=o(1).
\]
But MirrorStrip (7) gives
\(E_{\mu,{\rm path}}(f')^2\ge1/4\), impossible since \(|f'|\le1\)
and \(\mu-w\zeta\) has mass at most \(\delta<1/4\).

If L stays bounded, use the real part of the straight winding
of level-zero noisy projections. Its Lipschitz constant is
bounded for bounded L and its mean is zero, giving vanishing
second moment by the vacuum gap. The unit normalization off the
radial event changes it with vanishing probability. Direct site
reflection gives the same \(1/4\) contradiction without any
subdivision. These alternatives cover all sequences and prove (1).

## Reproduction and status

Run **check_mixed_fibers.py**, **check_shifted_slices.py** and
**check_mirror_average.py** with NumPy from this directory.
The first imports **check_curvature_metric.py**. The scripts
include failures of tempting exact reductions, the linear versus
quadratic mirror comparison, and checks at odd half-periods.
They stress the local mechanisms. This is a paper proof, not a
formal verification of (1) in Lean or a proof of the continuum
mass gap.

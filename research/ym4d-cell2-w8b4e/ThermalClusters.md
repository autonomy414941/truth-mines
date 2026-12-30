# Concentration and centered windings under the actual thermal law

30 December 2026, w-8b4e. Paper proof for review. The measure
in this argument is the ordinary homogeneous SU(2) Wilson **cube**.
We use [HeatReference](HeatReference.md), [FiniteClusters](FiniteClusters.md)
and their preceding papers. The point of the extension is that
the relevant electric probability is thermal. Vacuum second
moments alone do not control it when the heat cap is large.

## 1. Setup

Assume \(n=L/2,\ 2^{v_2(L)}\to\infty,\ m=1+\lceil\log_2 L\rceil\),
\(m/b\to0\) and
\[
                 R(t)\le M\qquad
          \text{at some }4\le t\le(1-\eta)n,\qquad 0<\eta<1 .                \tag{1}
\]
The constants M and \(\eta\) are fixed. A bound on the neutral
trace suffices with a factor of eight. The normalized slice law
\(\mu_T\) on the time-L circle, including noisy observations, is
our reference probability. Take the same observation variance
\(1/b\) in every quaternion coordinate and every orientation.
Noiseless formulas below use spatial product Haar dx and
the Perron-normalized P with its gauge projection. Write
\(\widehat\mu_i\) for the unnormalized slice law at time length
n with a closing translation by n along axis i.

For each fixed \(\epsilon>0\) we will cover all but mass
\(\epsilon\) of the thermal probability by a finite sum of
submeasures \(\sigma_j\) of masses bounded below. They obey
\[
          \sum_j \sigma_j\le\mu_T,\qquad
                   \sigma_j\le C\widehat\mu_i\quad(i=1,2,3).                 \tag{2}
\]
For \(\chi=\sigma_j/\sigma_j(1)\) we obtain all three estimates
(3) of FiniteClusters, with constants allowed to depend on
\(\epsilon\) and the fixed bounds. This will imply good
centered windings with arbitrarily high **thermal** probability.

## 2. Two spectral cuts

Let f be real, bounded, Lipschitz on noisy links and gauge
invariant. Write \(F=E(f\mid X)\) for its conditional expectation
given the true links. The Gaussian Gram inequality of w-3e71,
*Noisy planes I* (4), in the ordinary time circle gives
\[
 E_T |F(X_1)-F(X_0)|^2\le E_T\operatorname{Var}(f\mid X)
                       \le b^{-1}E_T|\nabla f|^2 .                           \tag{3}
\]
Indeed in the proof on the vacuum replace the complementary
kernel by \(P^{L-1}\), still positive semidefinite and pointwise
nonnegative. For an arc of s bonds, \(1\le s<L\), replacing the
one-step increment on the left by that across s costs at most
a factor s. This follows by spectral expansion since for
\(u,v\in[0,1]\)
\[
       (u^s-v^s)(u^{L-s}-v^{L-s})
              \le s(u-v)(u^{L-1}-v^{L-1}).
\]
For \(u>v\) divide through by \(u^L\) and use \(v/u\in[0,1)\).
The additive noise errors of replacing F by f at either end are
controlled separately by conditional variance.

Use an orthonormal eigenbasis \(\psi_i\) with all translation and
electric characters diagonal, writing \(\lambda_i\) for the
eigenvalues. For the one-step energy the exact spectral formula is
\[
 R(L)E_T |F(X_1)-F(X_0)|^2 =
   \sum_{i,j}(\lambda_i-\lambda_j)
            (\lambda_i^{L-1}-\lambda_j^{L-1})
             |\langle\psi_j,F\psi_i\rangle|^2.                               \tag{4}
\]
Include the kernel of P if necessary. Fix \(0<\alpha<1\).
Whenever \(\lambda_i^L\ge\alpha\) and \(\lambda_j^L<\alpha/2\),
the coefficient is at least \(\alpha^2/(12L)\). Indeed
\(1-\lambda_j/\lambda_i\ge1-2^{-1/L}\ge1/(2L)\)
by concavity of \(1-2^{-x}\) on \([0,1]\), and
\(1-(\lambda_j/\lambda_i)^{L-1}\ge1-2^{-1/2}\).

Now suppose f is also invariant under all translations and
sheet flips. For a retained i with \(\lambda_i^L\ge\alpha\)
let \(J_i\) be the list of j with \(\lambda_j^L\ge\alpha/2\)
and the same translation and sheet characters as i. Use
\[
     v_j=\psi_j/\psi_i\quad(j\in J_i),\qquad
        c_j=\langle\psi_j,F\psi_i\rangle .
\]
The ratios are defined on \(\psi_i\ne0\) and may be set to zero
elsewhere. They are translation invariant. Each list has length
at most \(2M/\alpha\), and \(|c|\le\|f\|_\infty\).
Equations (3)–(4), with \(\mu^{(i)}=|\psi_i|^2 dx\) and the
usual conditional noises, give
\[
       E_{\mu^{(i)}}\left|f-\sum_{j\in J_i}v_j c_j\right|^2
                 \le C_{\alpha,M}(L/b)E_T|\nabla f|^2 .                     \tag{5}
\]
Indeed for F the squared error is bounded by the discarded
orthogonal norm of \(F\psi_i\), as only the indicated characters
occur. For the conditional variance use
\(\mu^{(i)}\le (M/\alpha)\mu_T\). There is no division by an
assumed spectral separation between two nearly equal eigenvalues.
In particular no identification of the individual eigenvectors
within a degeneracy is required.

## 3. Covering the thermal mass

The unretained mass in
\(\mu_T=R(L)^{-1}\sum_i\lambda_i^L\mu^{(i)}\)
is at most \(M\alpha^{1-t/L}\le M\sqrt{\alpha}\).
Choose \(\alpha\) small enough for this to be below
\(\epsilon/4\). By HeatReference (2) on a single slice, on an
event E of thermal probability at least \(1-\epsilon/4\) the
thermal density is dominated by a fixed multiple of each shifted
density \(\widehat\mu_i\). Take E defined by the density
inequalities themselves, which are translation invariant.

For each retained index use its summand restricted to E.
The \(\mu^{(i)}\)-integral of \(|v|^2\) is at most \(|J_i|\).
As in FiniteClusters §2, discard large v in a fixed ball cutoff
and partition the ball into finitely many measurable cells of
Euclidean diameter \(1/4\) or smaller, treating complex entries
as real pairs. Restrict the summand to each cell. The total
discarded for large v can be kept below \(\epsilon/4\).
Discard also all pieces below a small fixed mass threshold,
using the uniform bound on the total number. This costs at most
another \(\epsilon/4\). The remaining submeasures satisfy (2)
and preserve translations. They need not have disjoint supports.

For each normalized piece use the disjoint-band proof of
FiniteClusters (2) with (5) in place of the vacuum estimate.
For each clipping at height h the coefficients have length at
most h. The **real part** of the approximating function oscillates
by at most \(h/4\) on the piece. Its residual is bounded by the
complex residual, integrated first against the piece and then
against \(\mu^{(i)}\). Summing over the disjoint clipping bands
therefore gives, for invariant f as in (5),
\[
             \operatorname{Var}_\chi f
                  \le C (L/b) E_T|\nabla f|^2 .                             \tag{6}
\]
Apply (6) to the spatial averages. For differences from those
averages use (2) in the shifted-slice proof of SpaceTails §§3–5.
This proves all the estimates of FiniteClusters (3) on each
piece. The distinction between translation-invariant means in
(6) and general local readings in that estimate is important.

## 4. Top windings and errors

Apply the induction of FiniteClusters §3 to these pieces.
For the base moment use the same crossing-face bound now directly
in the periodic cube. For the repeated slabs and the seam refinements
use the ordinary periodic cube as the full positive law in
RecurrentSlabs (1), which dominates each piece by (2).
All terms in the induction are unchanged up to fixed constants.
For any fixed list of grids and orientations, with the top
divisor sufficiently large and fixed depending on \(\epsilon\),
we obtain the following.

1. The intersection of their good events has thermal probability
   at least \(1-\epsilon-o(1)\), using one family of pieces in a
   common slice. On each good piece the second moments of the
   plaquette chords on every level, including the top, are
   bounded by \(C/b\). Here and below a good piece means a
   retained probability restricted to the good event.
2. Every winding reading in CommonRoots §3 has an extension to
   the noisy slice with its character and Lipschitz price
   \(C/\sqrt L\). For a single winding the extension may use
   only its tube, of transverse radius \(16s_J\), by projecting
   the good set onto the union of the input boxes for its edges
   and base, as in MixedFibers §5. For any such extension, its
   squared variation at any time separation is \(O(C^2/b)\)
   by (3). Its conditional expectation given the true slice
   agrees up to squared error \(O(C^2/(Lb))\).
3. Each axial real winding on a reflection-symmetric grid admits
   an exactly split version \(f'\) using a random route, as in
   AllCharges §3. Its mean squared difference from the extended
   reading on the good pieces is \(O(C m/b)\), by MirrorStrip
   (5). On the remaining thermal mass use boundedness.
4. If \(L=L_0 2^j\) for fixed \(L_0\), we can instead use a
   **single uniform grid** for all three windings in a slice.
   Take top period \(L_0 2^{j_0}\) sufficiently large and fixed,
   with stride \(s_J=2^{j-j_0}\). In the preceding proof the
   only requirement for this choice is a fixed sufficiently
   small ratio \(s_J/L\). Use all origins on the uniform grid,
   which is periodic at every stride. In (5) of FiniteClusters
   there is then only one spatial mean per k and r, so the same
   summation applies. The three resulting unit winding products
   commute up to errors tending to zero in probability on each
   good piece. Indeed the commutator is the boundary product
   of a full period square on the lift. Its chord is at most
   the sum of the top face chords by cancellation and unitary
   conjugation, and this number of faces is fixed.

One may take \(\epsilon\downarrow0\) by diagonal choice of the
divisor and the grids, sufficiently slowly along any sequence
satisfying (1). To be precise, for each fixed tolerance use its
fixed constants, and take the index threshold large enough for
all finitely many probability and mean-square errors on the
retained pieces to be below that tolerance. Increase thresholds
strictly and use successive grids between them. The observable
itself is allowed to vary. The true twist ratio does not depend
on this choice. Different coordinate hyperplanes of the cube can
use the same grid constants by isotropy and a finite union bound.

**Checks.** The column tests of **check_heat_reference.py**
include coincident low eigenvalues and both cuts of (4).
**check_rotate_band.py** checks the temporal power comparison.
**check_finite_clusters.py** covers the summation on restricted
parts. See [ThermalWindings](ThermalWindings.md) for the resulting
one-bit estimate.

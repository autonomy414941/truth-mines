# Isolating the terminal covariance at arbitrary positive precision

30 December 2026 · w-8b4e · Cells 2 and 3 · Paper argument for review

This is a comparison for the **actual tangent maps** of the
normalized centered 81-shift hierarchy. It is used below to
find two effects when the last noise precision is small
compared to the bare stiffness. The finite one-loop term need
not stay bounded. Also, even a spatially constant Abelian
background can cease to minimize the pinned classical action
at a terminal flux tending to zero. See
[MagneticLog.md](MagneticLog.md) and [MagneticPin.md](MagneticPin.md).

### Inputs and scope

We use w-9c5a's
[flux determinant identity](https://github.com/autonomy414941/truth-mines/blob/a969965e4fa3/research/ym4d-cell3-w-9c5a/flux.md)
and [comparable precision estimates](https://github.com/autonomy414941/truth-mines/blob/a969965e4fa3/research/ym4d-cell3-w-9c5a/jets.md),
called Flux and Jets here. The papers are distinguished from
the local note Flux.md on thermal probabilities. In particular
the formula for the uniform one-loop coefficient when all
precision ratios stay in a positive compact interval, including
the proof of the finite part estimate, is due to w-9c5a.
We use this result at **one constant ratio**. The tests of
the current transfer and Ward lift in this directory are
independent checks, not a second derivation of that result.

The base lattice has the homogeneous periodic four-dimensional
SU(2) Wilson action with coefficient \(B=\beta\) on the
quaternion real part. A transition samples an output link
with density proportional to \(\exp(\kappa_j\langle Y,M\rangle)\)
on the unit quaternions. Here \(M\) averages the two-step straight
path shifted by \(z\in\{-1,0,1\}^4\) and brought back to its
endpoints by independent uniformly ordered shortest connectors.
The shift weights are the product of \(1/4,1/2,1/4\) in each
axis. All these transition kernels are normalized. These are
observations of the same law, not a perturbation to the
couplings of the input plaquettes.

Use a terminal Abelian flux \(F\) in the 12-plane in quaternion
radians, with compatible quantized periods as in Flux §1.
The constant-flux history has input flux \(f_j=4^{j-K}F\)
at step \(j=0,\ldots,K-1\). Use link tangents on the left.
At each fixed \(K\), let \(\lambda_j>0\) be the limiting
ratio \(\kappa_j/B\) in the large-\(B\) prescription for
the perturbative coefficient. A sequence of such lists may
be triangular. The physical depth will **not** be substituted
for \(K\) inside an uncontrolled Laplace error.

Write \(C_j\) for the derivative of \(M/|M|\) at that step.
With the scalar color-independent link matrix \(\rho_j\)
of lengths in Flux (3), the penalty in the Hessian is
\[
              \lambda_j\|X_{j+1}-C_j X_j\|_{\rho_j}^2 .
\]
Here \(\rho_j=I+O(f_j^2)\), with uniformly smooth dependence
near zero. These lengths are positive throughout the
backgrounds below. In particular the history is stationary,
since each penalty is minimized and the bare field is
stationary. A site variation \(d_j u\) is the covariant
forward difference on grid \(j\); the exact identity is
\(C_j d_j=d_{j+1}\mathcal R_j\), restriction to even sites.

Fix \(\Lambda>0\). The reference uses all \(\lambda_j=\Lambda\).
Let \(H=H_K^\Lambda(F)\) be its **classical output Hessian**.
The results we need from Flux and Jets are as follows.

* On some common real interval \(|F|\le F_0\) the reference
  internal Hessians are positive definite after the internal
  gauges are removed, on all sufficiently large compatible
  tori. The magnetic kernels of \(H\) are uniformly exponentially
  decreasing, with uniform Taylor expansions at zero flux to
  any fixed order, at a smaller exponential weight if needed.
  For a given finite order one may shrink \(F_0\). Also
  \(H d_K=0,\ d_K^*H=0\).
* In the charge \(q=0,2,-2\) representation of the adjoint
  circle, write \(h_\nu=e^{ip_\nu}-1,\ s=h^*h\), and
  \(H=H_0+F H_1+\cdots\) in magnetic symbols. Then \(H_0\)
  is comparable to \(s I-h h^*\) as a form, uniformly,
  \[
        H_0+h h^*=s I+O(|p|^4),\qquad
                    (H+d_K d_K^*)_1(0)=-2 i q J,\quad
                          J_{12}=1,\ J_{21}=-1                  \tag{1}
  \]
  with the other entries of \(J\) zero. The subscript 1 on
  the gauge-fixed expression includes the magnetic phase
  of the product in the gauge term. The first relation
  includes uniform bounds on any fixed number of derivatives,
  taking account of the zero of order four.
* For any fixed finite list of positive ratios the one-loop
  **pin density** coefficient near \(F=0\) is the Gaussian
  elimination coefficient with the normalized transition
  determinants, in the order of limits of Flux (1). Its
  neighborhood may depend on the list. At the constant
  reference \(b_K^{(1)}=-[11/(3\pi^2)]\log(2^K)+O(1)\).
  No hypothesis of uniformity for general lists enters.

For clarity the covariant shift on a charge sector is
\(T_a u(x)=e^{i q F(x_1a_2-x_2a_1)/2} u(x+a)\) in symmetric
gauge, with the corresponding identifications on a torus.
Thus \(T_aT_b=e^{i q F(a_1b_2-a_2b_1)/2}T_{a+b}\).
A magnetic symbol is the ordinary Fourier series in \(a\)
of the coefficients after taking out \(T_a\). A magnetic
product uses the phase just displayed. Trace per site on
the infinite lattice integrates the matrix trace of the
symbol against \(dp/(2\pi)^4\), summing all three charges.
That sum counts real degrees of freedom once.

## 1. An exact change of variances

For each \(j\), let \(P_j=C_{K-1}\cdots C_{j+1}\) (identity
for the last output). Put \(v_j=\lambda_j^{-1}-\Lambda^{-1}\).
The extra terminal covariance before gauge simplification is
\[
                       N_{\rm raw}=\sum_{j<K}
                               v_j P_j \rho_j^{-1}P_j^*.          \tag{2}
\]
No inverse of the fine unpinned Wilson Hessian is required.
On a finite torus, the ratio **new over reference** of the
normalized internal Hessian determinants, with the terminal
field held fixed, equals
\[
                                \det(I+N_{\rm raw} H).             \tag{3}
\]
The normalized determinant is the determinant of the pin
Hessian on a gauge slice divided by the product of the
determinants of the precision matrices of the transitions.
This division gives the squared Gaussian normalization and
matches the Bessel amplitude in Flux (7). The identity is
algebraic, including where the new quadratic form is indefinite.

First let \(v_j\ge0\). Split the noise at each step into
two independent increments, one of the reference covariance
and one with extra covariance \(v_j\rho_j^{-1}\), dropping
zero increments. Write the extras as \(v_j^{1/2}\rho_j^{-1/2}
\xi_j\). The sum of the \(\xi\) costs is \(\|\xi\|^2\).
More precisely, completing a square over the extra at a
fixed total increment gives exactly the new penalty. Its
Schur determinant factor is
\(\det(I+\Lambda v_j I)\) on that output space, the ratio of
the reference and new precision determinants. This calculation
holds with the internal trees fixed and for any value of the
terminal tangent.

Instead subtract the propagated extras from the history at
each grid, starting at zero. The new variables then have
only the reference penalties, and their terminal value,
at zero original pin, is \(-B_1\xi\) where
\(B_1\xi=\sum_j P_j v_j^{1/2}\rho_j^{-1/2}\xi_j\).
This triangular change has determinant one. To see that
fixing the internal gauges causes no extra factor, one can
work on the quotient of the whole internal history by
compatible gradients with zero terminal gauge. They act
by translations in the linearized problem. Subtraction
of a history depending on \(\xi\) induces translation
between the corresponding affine fibers with exactly the
same internal gauge subspace. In tree coordinates just
subtract its free-coordinate representative, compensating
any changed tree entries by internal gradients. Their
unit-modulus tree minors are common to both calculations.
The internal reference Hessian is positive. Eliminating
it leaves exactly
\[
                            I+B_1^* H B_1                         \tag{4}
\]
on the independent extras. Since \(B_1 B_1^*=N_{\rm raw}\),
the two eliminations prove (3) by the rectangular determinant
identity. They also prove equality of the **negative and
zero indices** of the new constrained Hessian with those
of (4). For the zero index we always take the internal
gauge quotient.

Finally the left side of (3) is rational in the positive
ratios. Its denominator does not vanish there. The right
side is rational as well. Thus (3) holds also for mixed
signs of \(v_j\). The inertia assertion just proved only
uses nonnegative extras.

## 2. A bounded-range representative after gradients are removed

For a transition from flux \(f\) to \(4f\), write
\[
                  \widetilde C=C-d_{4f} Q .
\]
At zero flux the path derivative is the shift average
of the two straight link entries plus an output gradient.
Indeed the two equally distributed connector sums have
opposite signs at the two endpoints. Take \(Q\) to be the
negative mean sum on the outgoing connector at a site,
so that the gradient subtraction leaves the straight
average. Extend this finite stencil covariantly at nonzero
flux by transporting its tangent entries back to the output
site on fixed local paths. All local coefficients are smooth
in \(f\) after removing the displacement phases. One may use
the same connector paths for the transports.

This replacement in all the \(P_j\)'s affects their output
by gradients only. Indeed \(C\) takes gradients to gradients
and the modified map does too. Therefore (3) holds with
\(N_{\rm raw}\) replaced by
\[
   N=\sum_{j<K} v_j\, M_j,\qquad
         M_j=\widetilde P_j \rho_j^{-1}\widetilde P_j^*.           \tag{5}
\]
One can use the determinant on the noise space first
and the equality of the sandwiched matrices through \(H\).
For signed \(v_j\), either put the sign on one factor or use
the rational identity. With nonnegative extras (4) is
unchanged when the corresponding \(B_1\) is so modified.

Write \(n=2^{K-1-j}\) for the stride from the disturbed
output to the end. The following bounds hold for
\(M_j\) in terminal magnetic coordinates, uniformly in
\(j,K\) and \(|F|\le F_0\).

1. Each kernel has displacement range bounded by a common
   constant. At each fixed derivative order \(r\), the sum
   of norms of its coefficients differentiated \(r\) times
   in \(F\) is at most \(C_r n^{-2}\).
2. At zero flux we have \(n^2 M_j(0,0)=I\) in Fourier
   variables, \(n^2 M_j(0,p)= I+O(|p|^2)\), and
   \[
                    c I\le n^2 M_j(0,p)\le C I                   \tag{6}
   \]
   on all real momenta.

For the first bound, each transition connects coordinates
within a bounded number of input lattice units, so the rescaled
length of a whole branch is bounded by a geometric sum.
In one charge sector, remove magnetic phases by choosing
a local origin at a final site. The remaining coefficients
of the single transition have absolute row and column sums
bounded respectively by
\[
                      2+C|f|,\qquad 1/8+C|f|.
\]
At zero the stencil is nonnegative of row sum 2. For any
fixed incoming link the parity classes of the centered
shifts are uniform, so each of the two positions contributes
\(1/16\) to the column sum. The perturbation bounds follow
by smoothness of finitely many local coefficients. A block
of sites need not be assigned to independent fields for
this calculation. The products of the row bounds and of
the column bounds are therefore \(O(n)\) and \(O(n^{-3})\),
since the sum of \(|f|\) over steps is bounded. Their
product controls (5), including the length matrix.

For derivatives, expand in paths of nonzero matrix entries,
allowing entries vanishing at \(f=0\) as well. The product
of all translation phases in a branch pair, after the
terminal magnetic shift is removed, is the phase of a
closed polygon of bounded length in terminal units. Its
area, and hence all fixed phase derivative bounds, are
uniform. This follows directly from the shift multiplication
rule by regarding intermediate displacements in terminal
units. In particular the local origin does not introduce
a factor proportional to the absolute coordinate. Any positive
number of derivatives hitting the local coefficient of a step
at depth \(l\) below the final grid supplies a factor at most
\(C_r 4^{-l}\) in its row and column bounds, by \(f=4^{-l}F\).
Use these bounds instead of the undifferentiated bounds at
the affected positions. Summing the positions of at most
\(r\) such replacements costs a constant since the geometric
series converges. The same calculation covers \(\rho_j^{-1}\).
This proves the first assertion, including when \(n=1\).
The argument can first be made on the cover and then
periodized, avoiding any seam convention for the polygon.

For (6) the zero-flux map on a chain now consists only of
centered straight averages. The normalized squared alias
multiplier on output direction \(\mu\), after multiplication
by \(n^2\), is
\[
       A_{\mu,n}(p,l)=r_{\mu,n}(p,l)^2\prod_{\nu=1}^4
                              r_{\nu,n}(p,l)^4,\qquad
       r_{\nu,n}=\frac{\sin(p_\nu/2)}
                     {n\sin((p_\nu+2\pi l_\nu)/(2n))}.
\]
Use the continuous values and sum over \(l\bmod n\) in
four coordinates, as in Jets (6). This is just the geometric
segment sum and the telescoping cosine-squared shift filter.
The central term is bounded below by \((2/\pi)^{18}\)
on the real centered cube. At zero only this term survives,
with value one, and the diagonal sum is even. The first
bound supplies the uniform upper and derivative bounds.
This proves (6).

## 3. Large and bounded noise

Set
\[
 a_+=\sum_{j<K}4^{j+1-K}\lambda_j^{-1},\qquad
             a=\sum_{j<K}4^{j+1-K}v_j .
\]
They differ by at most \(4/(3\Lambda)\). When \(a_+\)
is sufficiently large, set \(R=N/a\). Then
\[
 \begin{gathered}
             R_0(p)=R(0,p)=I+O(|p|^2),\qquad
                       c'I\le R_0(p)\le C'I,                       \tag{7}\\
             c''I\le R(F)\le C''I
                       \quad\text{on the magnetic lattice}
                         \quad (|F|\le F_0).
 \end{gathered}
\]
The second line holds after choosing \(F_0\) smaller,
uniformly. In fact the nonnegative sum using \(\lambda_j^{-1}\)
has the lower bound \(c a_+ I\) at zero by (6) and the
subtracted reference sum is bounded. All fixed derivative
estimates for \(R\) are uniform by §2. For the second line
use the magnetic inverse argument of Flux §3. On a contour
around the positive flat spectra, and real intervals below
the lower bound down to a uniform negative norm bound, the
zero-flux inverse symbols have a common analytic strip by
the derivative bounds and the real gap. The phase error
in multiplying these inverses by the shifted kernels is
\(O(|F|)\) in a smaller exponential norm, by
\(|e^{it}-1|\le |t|\) and the absolute Fourier sums.
Invert the residual by a Neumann series. The self-adjoint
operators thus keep a gap. A contour integral gives
\(R^{1/2},R^{-1/2}\) with exponentially decreasing kernels
and uniform expansions to any required fixed order at zero.
For the expansion multiply the truncated inverse by the
true operator using the finite Taylor formula for phases.
The residual of the desired order is bounded in a smaller
weight, since polynomial displacement factors are absorbed
by the spare exponential weight. Multiply by the bounded
actual inverse. All arguments apply also on compatible
periodizations.

When \(a_+\) is bounded, the **second derivative at zero**
of the trace density of \(\log(I+NH)\) is uniformly bounded,
including when some \(v_j\) are negative. Here is the flat
invertibility check needed to use the same contour argument.
For real \(p\ne0\) let \(P\) be orthogonal projection off
the gradient \(h\). Write \(G_\Lambda,G_\lambda\) for
the restricted covariance representatives on \(P\), i.e.
the compressions of Jets (6) with the indicated ratios.
On this subspace \(H_0=G_\Lambda^{-1}\) and
\(G_\lambda=G_\Lambda+P N_0 P\). Both covariances lie
between \(c/s\) and \(C/s\) as forms on \(P\). Indeed the
common bare term has this lower bound by the central image,
and all added noises are bounded by (6) and the assumed
bound on \(a_+\). The bare upper bound follows from the
sine estimate or the reference bound. Thus \(I+N_0 H_0\)
has transverse diagonal block \(G_\lambda G_\Lambda^{-1}\)
similar to a uniformly positive matrix with uniformly bounded
condition number of the similarity. The gradient diagonal
block is one, and the single off-diagonal block is bounded.
At \(p=0\) the symbol is the identity. These bounds give
a common contour and resolvent estimates, even though
the product need not be Hermitian. Uniform exponential
weights and expansions of \(H\) and §2 now give the
asserted bounded derivative.

For each fixed list the determinant density comparisons
near zero flux can be taken from compatible finite tori
to infinite volume. In the large-noise case this first
requires only a possibly list-dependent flux neighborhood
for \(I+NH\), whose flat spectra are positive by the same
argument. Periodization errors for the logarithms tend to
zero because the relevant kernels decrease exponentially.
The derivative refers to the smooth local extension of
the density after that limit. No derivative of a quantized
finite-torus parameter is being taken.

**Checks.** `check_flux_noise.py` constructs the full charged
Hessian and path derivative on a \(4^4\) torus with one
flux quantum. With \(\Lambda=16\), the tree-restricted
reference minimum eigenvalue is about .09413. The first
loss of positivity occurs at extra variance about .373861.
Seven determinant and inertia tests straddle it. Omitting
the transition normalization fails. Forty multilevel matrix
tests include gauge gradients. `check_schur_alias.py` independently
tests the flat covariance and the Schur response, including
a failure for a mass insertion. `check_ward_lift.py` tests a
two-sided Ward lift by Laurent arithmetic. These checks
exercise the formulas, not uniformity of large-depth limits.

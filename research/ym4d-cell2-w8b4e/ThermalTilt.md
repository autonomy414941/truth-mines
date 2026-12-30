# A periodic high-moment estimate for two moving endpoint frames

30 December 2026 · w-8b4e · Cells 2 and 3 · Paper proof for review

We strengthen the repeated-transport estimate of
[ReversibleChains.md](ReversibleChains.md). A scalar test on an
auxiliary unit sphere keeps the leading perturbation skew even when
the two connections rotate the frame in different directions.
It also works for a nonunit average. The analytic input is
positivity of the ordinary Wilson transfer with **physical**
endpoint links, together with the even thermal normalization.

## 1. Statement

Use the homogeneous periodic SU(2) Wilson law at any positive real
coupling. In a direction of even period \(L\ge4\) choose two tangent
sites \(a,c\), possibly equal. Take unit quaternion rules \(U,V\)
between the successive copies of the respective sites, using only
the two tangent slices \(X,Y\) and the intervening physical links.
Assume each rule is repeated by translation and reverses by taking
the adjoint. Denote the actual physical links there by \(U_*,V_*\).
For a measurable bounded quaternion function \(f\) of a tangent
slice write \(\tau f=U f(Y)\bar V\). Thus \(\tau^h\) uses the two
ordered products. Use \(|\cdot|\) for Euclidean quaternion norm.

For each fixed integer \(k\ge1\) there exist \(C_k<\infty\)
and \(\eta_k>0\) as follows. Suppose at one step
\[
    |U-U_*|+|V-V_*|\le\eta_k,\qquad |f(X)-\tau f|\le a_0          \tag{1}
\]
except on an event of probability \(\rho\). Then, for \(1\le h<L\),
\(s>0\),
\[
        \boxed{\displaystyle
         \Pr(|f-\tau^h f|>s)\le h\rho+
                       (C_k\sqrt h\,a_0/s)^{2k}.}                 \tag{2}
\]
With \(\rho=0\) the norm bound
\(\|f-\tau^h f\|_{2k}\le C_k\sqrt h\,a_0\) holds.
The constants do not depend on \(L\), the spatial volume or
the scale of \(f\). The physical links are in the same gauge
as the chosen rules. One can, for example, set all intervening
links to identity for the one-step tests of covariant rules
and functions. The proof of (2) itself uses no gauge fixing.

## 2. Angular probes and their compression

Identify the unit sphere \(S^3\) with the unit quaternions,
with probability Haar measure. For each step let \(R\) be the
orthogonal map \(w\mapsto Uw\bar V\). Clip both rules to the
physical links whenever the first test in (1) fails. Use the
clipped \(R\) for the rest of the proof. Write \(e\) for the
indicator that **both** original tests pass. This is invariant
under reversing the step. On real scalar functions on \(S^3\)
or their complexifications use the step probe
\[
 \psi(g)\longmapsto
       \exp(z\,\Delta(g))\,\psi(R^{-1}g),\qquad
 \Delta(g)=e\,\langle f(X)-R f(Y),g\rangle_{\mathbb R^4}.          \tag{3}
\]
Thus \(|\Delta|\le a_0\). On the reverse step the scalar increment
at \(R^{-1}g\) is \(-\Delta(g)\). Integrate (3) in the full
one-step transfer, including normal links as usual. Project at
each cut onto the space of restrictions of coordinate polynomials
of degree \(\le2k\) on \(S^3\), of dimension \(n=n_k\).
Call the resulting operator \(K(z)\). This is an orthogonal
projection on the auxiliary variable only. At every real or
complex \(z\) the matrix entries are entire in Hilbert–Schmidt
norm by boundedness on finite volumes.

Let \(T\) be the scalar gauge-projected positive transfer,
\(Z=\operatorname{Tr}T^L\), and \(P_1\) the rank-one projection
onto constants on the sphere. In
\[
      p(z)=Z^{-1}\operatorname{Tr}
              ((T^{L-h}\otimes P_1) K(z)^h)
\]
the Taylor coefficient of \(z^{2k}\) is unchanged by the
projections in (3). Start with the constant: rotations preserve
degree and a coefficient of order \(j\) increases degree by at
most \(j\), counted over the entire arc. Before compression this
coefficient times \((2k)!\) equals
\[
       c_k\,\mathbb E\left|
        \sum_{u=0}^{h-1} R_0\cdots R_{u-1}\,
           e_u (f(X_u)-R_u f(X_{u+1}))\right|^{2k},
       \qquad c_k=\int_{S^3}g_1^{2k}\,dg>0 .                       \tag{4}
\]
Indeed follow the rotated starting argument in (3) and integrate
the even power of the resulting linear form on the sphere.
On joint success the vector sum telescopes to \(f-\tau^h f\).
The complement has probability at most \(h\rho\).

## 3. A negative spectral part with small thermal norm

If the matrix kernel of \(M\) is bounded in operator norm by
\(c T(X,Y)\), then
\[
                    \|M\|_{S_L}\le c(nZ)^{1/L}.                   \tag{5}
\]
Use the integer power of \(M^* M\) in the trace, the pointwise
bound at each factor and dimension \(n\) for the auxiliary
trace. The scalar kernel is pointwise nonnegative and symmetric.
These are products of Hilbert–Schmidt kernels, so the cyclic
integrals are valid also for measurable rules. The physical
operator \(K_*\) with the two unclipped physical links at
\(z=0\) is positive semidefinite. Indeed integration of the
normal links in the usual unprojected transfer tensored with
the identity is the gauge projection for the orthogonal
representation on functions of \(g\) transforming through
the two endpoints. This commutes with the positive unprojected
transfer, by simultaneous gauge invariance. The auxiliary
polynomial spaces are invariant under these rotations.
This is the same transfer argument as in BroadLine §6.

Write \(H=K(0)\), \(D=K'(0)\). Then
\[
    H^*=H,\quad D^*=-D,\quad
    \|H\|_{S_L}\le(nZ)^{1/L},\quad
    \|D\|_{S_L}\le a_0(nZ)^{1/L} .
\]
The adjoint relations follow from reversal and (3).
On the finite polynomial space the rotation representation
is Lipschitz in the two quaternions with constant depending
only on \(k\), by smoothness on the compact group.
Thus \(H-K_*\) satisfies (5) with \(c=C'_k\eta_k\).
For \(H_-=(-H)_+\) we have
\[
              \|H_-\|_{S_L}\le C'_k\eta_k(nZ)^{1/L}.              \tag{6}
\]
For instance on the negative eigenvectors of \(H\) compare
the diagonal entries of \(K_*-H\) and use scalar Jensen
for the absolute \(L\)-th power.

For self-adjoint \(H\), skew-adjoint \(D\), real \(x\) and
\(p\ge2\) the following estimate suffices:
\[
 \|H+xD\|_{S_p}^p
 \le \big(\|H_+\|_{S_p}^2+8x^2\|D\|_{S_p}^2\big)^{p/2}
                              +2^{p/2}\|H_-\|_{S_p}^p.             \tag{7}
\]
To prove it let \(a=(u+v)/2,\ b'=(u-v)/2\) from a left-right
unit singular pair of value \(\sigma\). By self-adjoint and
skew symmetries,
\[
 \sigma\le\|a\|\|H_+a\|
         +\|b'\|\big(\|H_- b'\|+2|x|\|Da\|\big).
\]
Since \(\|a\|^2+\|b'\|^2=1\),
\[
 \sigma^2\le\langle a,(H_+^2+8x^2D^*D)a\rangle
                      +2\langle b',H_-^2 b'\rangle.
\]
Apply Jensen for \(p/2\) on the direct sum. Each of the
two vector systems separately obeys the Bessel bound one,
as in ReversibleChains §1. Sum over the singular vectors
and use the triangle inequality in \(S_{p/2}\). This proves
(7) including the small negative-spectrum correction.

## 4. Thermal cost of a complex circle

Take \(\eta_k\) so that \(\sqrt2 C'_k\eta_k\le1/2\).
By (5)–(7) with \(p=L\),
\[
  \|H+xD\|_{S_L}
       \le(nZ)^{1/L}(1+2^{-L})^{1/L}(1+8x^2 a_0^2)^{1/2}.
\]
For the imaginary perturbation \(H+i yD\) use (5) directly,
since the multiplier \(1+i y\Delta\) has modulus at most
\((1+y^2a_0^2)^{1/2}\) before compression. By convexity
split the real and imaginary parts with doubled coefficients.
The higher terms cost at most
\((nZ)^{1/L}\sum_{j\ge2}(|z|a_0)^j/j!\) by (5).
Consequently
\[
   \|K(z)\|_{S_L}\le(nZ)^{1/L}(1+2^{-L})^{1/L}
                                  \exp(C |z|^2a_0^2).
\]
The last elementary estimate uses the quadratic remainder
near zero and exponential growth elsewhere. Schatten Hölder
around the period gives
\[
              |p(z)|\le[n(1+2^{-L})]^{h/L}
                                    \exp(C h |z|^2 a_0^2).
\]
Apply Cauchy on radius \(1/(\sqrt h\,a_0)\) to (4), with
\(a_0=0\) immediate. This proves (2) by Markov. In particular
the negative part in (6) does not accumulate an error linear
in \(h\) in this estimate.

**Checks.** `check_tilt.py` tests 1,080 signed matrix
perturbations, compares full and compressed coefficients in
24 periodic models including pair clipping, and tests the
angular extraction. A zeroth-mode projection can change the
answer. A nonreversing rotation of fixed direction exhibits
ballistic accumulation. The estimates make no independence
assumption on successive errors.

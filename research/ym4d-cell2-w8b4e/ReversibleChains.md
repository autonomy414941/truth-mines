# A fixed-moment estimate for a reversible change of vertical transport

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

This lemma concerns the **ordinary periodic** SU(2) Wilson law at
positive real coupling \(b\), in the conventions of
[BroadLine.md](BroadLine.md). Pick a normal axis of even period
\(L\ge4\), a fixed site on its tangent slices, and denote by \(V\)
the elementary normal link at this site. Let \(U\) be any measurable
unit quaternion transport between the same two endpoints depending
on the two adjacent tangent slices and their intervening normal links.
Assume it transforms as \(V\) under all gauge changes, uses the
same rule at all steps, and goes to its quaternion conjugate on
exchanging the two slices and reversing the normal links.
Use \(U^{[h]},V^{[h]}\) for the ordered products on \(h\) steps.

**Lemma.** If \(|U-V|\le a\) pointwise, then for each fixed
integer \(k\ge1\) and \(1\le h<L\),
\[
                  \|U^{[h]}-V^{[h]}\|_{2k}\le C_k\sqrt h\, a .    \tag{1}
\]
If the bound on one step fails with probability at most \(\rho\),
then
\[
           \Pr(|U^{[h]}-V^{[h]}|>s)
                    \le h\rho+(C_k\sqrt h\,a/s)^{2k}.             \tag{2}
\]
In fact set \(U=V\) on the exceptional one-step event. This keeps
the symmetries and costs at most \(h\rho\) by a union bound.

We also record a separate comparison requiring **only second
moments**. Let \(U,W\) be two such reversible transports on slabs
of \(d\) steps, using links on and between their boundary slices.
For \(rd<L\) the products of \(r\) consecutive copies satisfy
\[
       \|U^{[r]}-W^{[r]}\|_2^2\le 2r\,\|U-W\|_2^2 .               \tag{3}
\]
The notation in (3) counts slabs. Here \(d\) need not divide
\(L\). All estimates use the original thermal measure.

## 1. Skew perturbation in a Schatten norm

Write \(\|\cdot\|_{S_p}\) for the norm of the singular values in
\(\ell^p\), \(2\le p<\infty\). For \(H\ge0\) and \(D^*=-D\) we have
\[
              \|H+D\|_{S_p}^2\le
                       \|H\|_{S_p}^2+4\|D\|_{S_p}^2 .            \tag{4}
\]
For left and right unit singular vectors \(u,v\) for a singular
value \(\sigma\), put \(x=(u+v)/2,\ y=(u-v)/2\). Then
\[
 \sigma=\Re\langle u,(H+D)v\rangle
    \le\|x\|\|Hx\|+2\|y\|\|Dx\|,
 \qquad
 \sigma^2\le\langle x,(H^2+4D^*D)x\rangle .
\]
Indeed the discarded self-adjoint term is \(-\langle y,Hy\rangle\),
and \(\|x\|^2+\|y\|^2=1\). Apply Jensen to the power \(p/2\)
with the missing weight of \(x\) at zero. Summing over singular
vectors uses \(\sum |x\rangle\langle x|\le I\) by Bessel on the
two orthonormal systems. This bounds the squared norm by
\(\|H^2+4D^*D\|_{S_{p/2}}\), proving (4). The positivity of
\(H\) matters. At \(H=\operatorname{diag}(1,-1)\) a small
off-diagonal skew perturbation splits the two top singular
values linearly.

## 2. The periodic normalization

Gauge the selected straight links to one throughout the probed
arc. These links form a forest since \(h<L\). All other normal
links are integrated. As in [ManyRectangles.md](ManyRectangles.md)
§1, the unmarked one-step transfer in this gauge is \(A=P_o A_0\),
where \(A_0\) is the unprojected positive transfer and \(P_o\)
averages the tangent gauges except at the selected site. Write
\(P\) for full gauge averaging and \(T=P A_0=P A\),
\(Z=\operatorname{Tr}T^L\). The complementary \(L-h\) steps
are \(T\). The one-step kernel \(A\) is positive semidefinite
by commutation and pointwise nonnegative. A scalar insertion
\(g\) in the same one-step integral gives a kernel \(M_g\).
Reversal sends a real insertion odd under reversal to a
skew-adjoint \(M_g\).

Let \(\Pi\) be gauge averaging at the other sites, keeping at
the selected site the types in coordinate polynomials on SU(2)
of degree at most \(8k\). This orthogonal convolution projection
uses a kernel bounded by \(r_k=\binom{8k+4}4\) by its constant
diagonal and Cauchy–Schwarz. For **any** scalar kernel \(M\)
with \(|M(X,Y)|\le c A(X,Y)\), one has
\[
          \|\Pi M\Pi\|_{S_L}\le c(r_k Z)^{1/L}.                  \tag{5}
\]
Indeed
\[
  \|\Pi M\Pi\|_{S_L}^L
     \le\operatorname{Tr}\Pi(M^*M)^{L/2}
     \le r_k c^L\operatorname{Tr}P A^L.
\]
For the first inequality apply scalar Jensen to \(M^*M\) in
right singular vectors of the compression, dropping the output
projection in a squared norm. For the second, the power uses
an integer number of pairs and we take absolute values in the
kernel integral with the projection **once**. This restores
the full gauge projection at the seam and \(P A^L=T^L\).
For bounded measurable insertions all kernels are Hilbert–
Schmidt, and the cyclic kernel integrals with a unitary gauge
change on one side follow by splitting into two Hilbert–Schmidt
parts and integrating that gauge. This reasoning does not
need pointwise trace evaluation of a single rough kernel.
An estimate with the normalization of a nearby rounded period
would not give (5).

## 3. A polynomial probe with a skew linear term

Identify real quaternions with \(\mathbb R^4\) and complexify
the matrices of left multiplication, denoted by \(L_q\).
In the selected gauge \(V=1\). Use the formal quaternion
\[
 U(z)=1+z\,\Im U+z^2(\Re U-1),\qquad
              B(z)=(1\oplus L_{U(z)})^{\otimes 2k}.
\]
Integrate \(B(z)\) as the one-step matrix insertion. Compress
the result on both sides by \(\Pi\) in the slice variable,
giving \(K(z)\). The auxiliary space has dimension \(n=5^{2k}\).

In the trace with \(h\) consecutive probes and complementary
\(T^{L-h}\), this compression is exact, even for auxiliary
matrix elements. Indeed at the free site a common gauge
conjugates \(U\). The insertion transforms by conjugation
with the representation \(R=(1\oplus{\rm Ad}_{\mathbb H})^{\otimes 2k}\)
where \({\rm Ad}_{\mathbb H}\) is conjugation on quaternions.
The integrated operator commutes with the corresponding
simultaneous action on slices and the auxiliary space. Starting
with an invariant slice times an auxiliary vector, the orbit
of the resulting vector after any number of full probes is
still an image of \(R\). Extracting auxiliary components leaves
only slice types in \(R\otimes R^*\). Equivalently rotate the
whole product at once: it contributes one \(R\) at each end,
each of degree at most \(4k\) in the gauge coordinates. All
other sites are projected onto invariants since their normal
links are integrated and the insertions have no free ends
there. This proves the degree claim without multiplying by
the number of steps.

We claim
\[
        \|K(z)\|_{S_L}\le (n r_k Z)^{1/L}
                                    \exp(C_k |z|^2 a^2).          \tag{6}
\]
The constant term is the compression of \(A\otimes I\).
Before compression the linear term is
\(z\sum_{\nu=1}^3 D_\nu\otimes J_\nu\), where \(D_\nu\)
integrates the real \(\nu\)-th imaginary coordinate of \(U\)
and \(J_\nu\) is the sum over tensor slots of the corresponding
real skew generator, zero on the trivial component. Each
\(D_\nu\) is skew by reversal, \(|D_\nu|\le a A\) pointwise,
and \(\|J_\nu\|_{\rm op}\le2k\).

Write the constant plus linear part as a convex average of six
terms, each with the whole constant and only one real or
imaginary part of one coefficient, multiplied by six.
For each such term diagonalize its own \(J_\nu\), which has
imaginary eigenvalues. Each compressed scalar block is either
\(\Pi(A+t D_\nu)\Pi\) or \(\Pi(A+i t D_\nu)\Pi\) with \(t\)
real and \(|t|\le12k|z|\). Use (4) and (5) in the first case.
In the second, before compression the modulus is bounded by
\((1+t^2 a^2)^{1/2} A\), so (5) suffices. Summing \(L\)-th
powers over the \(n\) blocks and taking the convex average
costs at most \((n r_k Z)^{1/L}(1+C_k |z|^2 a^2)\).

At degree \(j\ge2\), every scalar entry of the integrated
coefficient before compression is bounded by \(C_k a^j A\):
use \(1-\Re U=|1-U|^2/2\). Apply (5) and the triangle inequality
over the fixed number of entries and degrees. The finite
polynomial \(1+C_k\sum_{j=2}^{4k}(|z|a)^j\) is bounded by
\(\exp(C'_k |z|^2 a^2)\) on the whole plane, proving (6).

## 4. Recovering the moment and comparing slabs

In this gauge \(U^{[h]}(z)=U_1(z)\cdots U_h(z)\). Let \(p(z)\)
be the expectation of the \(k\)-th power of the sum of the four
**formal squares** of coordinates of \(U^{[h]}(z)-1\).
There is no complex conjugation of \(z\) here. It is a polynomial
vanishing to order at least \(2k\), with \(p(1)\) the desired
\(2k\)-moment. Its terms are a bounded number depending only
on \(k\) of auxiliary matrix elements of the integrated product,
by the trivial component and left multiplication on 1. Use
Schatten Hölder on \(h\) compressed steps and
\(T^{L-h}\) tensored with the corresponding rank-one matrix.
The bound (6) gives
\[
       |p(z)|\le C_k(n r_k)^{h/L}\exp(C_k h|z|^2 a^2).
\]
If \(0<\sqrt h\,a<1\), apply Schwarz on the circle of radius
\(1/(\sqrt h\,a)\). Otherwise use the deterministic bound 2,
or equality at \(a=0\). This proves (1).

For (3) use the self-adjoint slab kernel on quaternion values
inserting \(v\mapsto Uv\bar W\) with all links integrated.
Reversal gives self-adjointness, and positivity of this kernel
as an operator is unnecessary. With \(J\) the injection
multiplying by the constant quaternion 1, the correlation is
\(\operatorname{Tr}(T^{L-rd} J^* K^r J)/Z\). It is one minus
half the mean squared distance of the two \(r\)-fold products.
In its spectral expansion the weights
\(\lambda_i^L |J_{ji}|^2/Z\) have total one, with \(\lambda_i>0\)
on positive-weight terms. The real multiplier is
\((\mu_j/\lambda_i^d)^r\) for eigenvalues of \(T,K\).
For even \(r\) apply \(x^r\ge1+r(x-1)\). For odd \(r>1\)
remove one step and use the triangle inequality and stationarity.
This proves (3) in particular when the unused arc has different
length from all the probe slabs.

**Checks.** `check_reversal.py` and `check_grouped_chain.py`
exercise (4), real and imaginary probes, periodic quaternion
moments, a nontrivial cyclic gauge compression, signed spectra
in (3) and correlated polar products. The tests include failures
of nonreversing drift, vacuous compression at the free site
and interpolation of a rounded period with unrelated tensor
factors. The scalar non-even Fourier majorant example tests
a shortcut to (5) for general dominated kernels. It makes
no claim about fractional powers of a Wilson transfer.

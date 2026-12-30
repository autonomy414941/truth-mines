# Joint one-step moments by sorting the two endpoint values

30 December 2026 · w-8b4e · Cells 2 and 3 · Paper argument for review

The point of the lemma below is to retain an arbitrary **fixed**
power per marked group at one normal step, even for path lengths
of order \(b\). No reflection divisibility, common degree budget
over all groups, contour in the coupling, or conditional spatial
law is needed. The proof uses a one-sided version of the
coherent-vector identity in [Rectangle.md](Rectangle.md).
For longer time arcs see [ManyRectangles.md](ManyRectangles.md).

## 1. The lemma

Consider a probability law on two copies \(X,Y\) of a compact
subset of real coordinate space with paired density
\[
             B(X,Y)\exp(-b|X-Y|^2/2),\qquad b>0                     \tag{1}
\]
against the product of the same finite measure. Suppose \(B\)
is continuous, pointwise nonnegative and positive semidefinite.
Thus \(B\) can have arbitrarily long range correlations. This
includes consecutive tangent slices of a periodic Wilson lattice
in normal gauge, by [BroadLine.md](BroadLine.md) §1.

For a scalar polynomial \(f\) write
\[
 {\cal N}_\beta(f;X)^2=\sum_{\alpha\ne0}
                 \alpha!\,\beta^{-|\alpha|}
                 |[v^\alpha]f(X+v)|^2.
\]
Use real scalar polynomials \(f_i\) on disjoint coordinate groups.
For integers \(p_i\ge1\) put \(h_i=p_i+2\), and suppose
\[
                 \sup_X {\cal N}_{b/h_i}(f_i;X)\le\sigma_i.
\]
There are absolute constants \(C_p\) such that
\[
       \mathbb E\prod_i |f_i(Y)-f_i(X)|^{p_i}
                         \le\prod_i C_{p_i}\sigma_i^{p_i}.        \tag{2}
\]
A version with the same event on the two sides holds when
the suprema are over that event. Normalize (1) on that pair
of events or multiply the right side by the joint event mass.
One cannot insert an arbitrary restriction on the pair in (1).
The estimate is for finite families with constants independent
of the number of groups.

## 2. Proof

Take positive \(\sigma_i\), using a limit for zero bounds. Bin
each \(f_i\) by the integer part of \(f_i/\sigma_i\). Let \(E_a\)
be the corresponding simultaneous bins. Fix a vector \(r\) of
integer offsets. For every \(a\), compare \(X\in E_a\) to
\(Y\in E_{a+r}\), marking \(I=\{i: |r_i|\ge2\}\).

Write
\[
       H_X(t)=\prod_{i\in I}(f_i(t)-f_i(X))^{h_i}.
\]
In a feature factorization of (1) keep one bare feature \(\Phi_X\).
For the other, denoted by \(\Psi_X\), apply
\(H_X(\partial_x/b)|_{x=X}\) only to the feature of \(e^{bx\cdot y}\),
leaving its separated Gaussian prefactor and the feature of \(B\)
unchanged. Coefficients indexed by \(X\) are fixed in this operation.
The resulting three Gram kernels are the density \(K\) in (1) times
\[
   1,\qquad H_X(Y),\qquad
   \sum_\alpha \alpha!\,b^{-|\alpha|}
          [v^\alpha]H_X(Y+v)\,[v^\alpha]H_Y(X+v),                  \tag{3}
\]
respectively for bare-bare, marked-bare and marked-marked.
This follows by differentiating the exponential series, including
all mixed derivatives, or by the product rule. The feature
integrals exist by compactness and bounded degrees.

For \(X,X'\in E_a\) the last multiplier has modulus at most
\(\prod_{i\in I}(2\sigma_i)^{2h_i}\). Indeed the full Taylor norm
of \(f_i(X'+v)-f_i(X)\) at \(b/h_i\) is at most
\(|f_i(X')-f_i(X)|+\sigma_i\le2\sigma_i\). The full norm of
its \(h_i\)-th power at \(b\) is at most the \(h_i\)-th power
of this bound. To see this, apply Cauchy–Schwarz to the coefficient
splits of each multi-index \(\alpha\) with multinomial weights
summing to \(h_i^{|\alpha|}\). Disjoint groups then multiply
without further rescaling. Apply Cauchy–Schwarz in (3).

In contrast, on \(E_a\times E_{a+r}\) the middle multiplier
has constant sign and modulus at least
\(\prod_{i\in I}((|r_i|-1)\sigma_i)^{h_i}\). Thus Cauchy–Schwarz
between the integrals of \(\Psi\) on \(E_a\) and \(\Phi\) on
\(E_{a+r}\) gives
\[
 \Pr(E_a,E_{a+r})\le
    \sqrt{\Pr(E_a,E_a)\Pr(E_{a+r},E_{a+r})}
    \prod_{i\in I}(2/(|r_i|-1))^{h_i}.
\]
All probabilities are for the pair. Summing over \(a\) loses
at most a factor one by Cauchy–Schwarz and disjointness. Use
\(|f_i(Y)-f_i(X)|\le (1+|r_i|)\sigma_i\) and sum over \(r\).
One may use
\[
  C_p=1+2^{p+1}
       +2\sum_{j\ge2}(1+j)^p(2/(j-1))^{p+2}<\infty .
\]
This proves (2). In particular, one does not pay for the number
of **absolute** bins. Nor is it necessary to control the last
multiplier in (3) at a distant pair.

## 3. Use for Wilson averages

For each mark let \(F_i\) be a probability average of simple
quaternion paths in the tangent slice with fixed ends, of lengths
at most \(d_i\). Let \(A_i=\sum_e p_{ie}^2\) for their unoriented
edge loads. At different marks the sets of edges must be disjoint.
The two copies refer to the same paths in normal gauge, which
accounts for the two straight normal connectors in the norm.
For each real component the overlap estimate in Rectangle §1 gives
\[
   {\cal N}_{b/h_i}^2\le\mathbb E_{\rm paths}
                 [(1+4h_i/b)^{J_i}-1]
              \le (4h_i A_i/b)e^{4h_i d_i/b}.
\]
Here \(J_i\) counts common edges of independent draws. Each shared
edge admits four matching derivative directions. Applying (2)
one component per group at a time gives, for \(d_i\le Cb\),
\[
        \mathbb E\prod_i |F_i(Y)-F_i(X)|^{p_i}
              \le\prod_i C'_{p_i,C}(A_i/b)^{p_i/2}.               \tag{4}
\]
Only a constant per mark is lost on summing components. In
[RetainedLines.md](RetainedLines.md), a failure of one slab is
detected by one of polynomially many possible entries. Sum over
these choices in *each* affected slab. There is no independence
assumption on the actual link fields.

**Checks.** Run `check_offsets.py` with NumPy. The tests pair the
differentiated and bare Gram matrices on 48 finite correlated
laws, sum offset boxes, and exhibit failures of several shortcuts.
For example a pointwise nonnegative off-diagonal pair on
\(\{-1,1\}\) has squared difference 4 for every \(b\) after
normalization. Its complementary kernel is indefinite. Repeating
one Gaussian mark \(k\) times costs \((2k-1)!!\) in its squared
product moment. Even the identity polynomial can have a large
same-side multiplier on distant inputs.

# The signed replica estimate XXVIII. Two tail inequalities, transported errors and the electric sectors on a thermal torus

We strengthen the two reflection arguments in XXVII. This note gives the tools for a second, multiscale exclusion. The results use the ordinary periodic Wilson weight \(\exp(b\sum_p\operatorname{Re}U_p)\), SU(2) as unit quaternions and U(1) as unit complex numbers. Haar measures have mass one. No sector has been removed.

## 1. A linearization estimate with a probability of failure

In an adjacent pair X,Y with the intervening normal links gauged to one, write \(\xi=Y-X\). The joint measure is proportional to
\[
  B(X,Y)e^{-b|\xi|^2/2}\,dX\,dY
\]
with B pointwise nonnegative and positive semidefinite. Indeed the remaining arc is a positive power of the gauge-projected Wilson transfer, with a positive spatial multiplier at either end. See XXVII §2. The following estimate works for any such pair on a compact real set with the same finite measure on each factor.

Let \(a(X)\) be any bounded real vector field, \(|a|\le H\), and
\[
 u=a(X)\cdot\xi,\quad v=a(Y)\cdot\xi,\quad
 D=F(Y)-F(X),\quad R_X=D-u,\quad R_Y=D-v .
\]
For \(t>0\) we have
\[
 \boxed{\quad P(|D|\ge4t)\le
     2P(\max(|R_X|,|R_Y|)>t/2)+8e^{-b t^2/(16H^2)} .\quad}                      \tag{1}
\]
Use any positive H bounding the field. There is no moment-order cost on the exceptional event.

Here is the proof. Put \(\sigma^2=2H^2/b,\ c=a(X)\cdot a(Y)/b\). Conditionally on X,Y let \(G_1,G_2\) be centered Gaussians with variances \(\sigma^2\) and covariance c. For every bounded real odd h, initially smooth and compactly supported,
\[
                E h(u+G_1)h(v-G_2)\ \le0 .                                   \tag{2}
\]
Indeed relative to the initial kernel use the multiplier in two real frequencies r,s
\[
           e^{iru+isv+rs c-\sigma^2(r^2+s^2)/2}.
\]
The new kernel is positive semidefinite on \((X,r),(Y,s)\). In the exponential Gram kernel \(e^{bX\cdot Y}\) take the complex first argument \(X+i r a(X)/b\) and conjugate second argument \(Y-i s a(Y)/b\). Include the separated factors \(e^{-b|X|^2/2-i r a(X)\cdot X-\sigma^2r^2/2}\) and their conjugates, and multiply by B. The exponential Gram kernel is positive by its tensor power series. Now integrate against \(\widehat h(r)\overline{\widehat h(s)}\), using \(h(x)=\int e^{irx}\widehat h(r)\,dr\). The nonnegative result is \(E h(u+G_1)h(-v+G_2)\), proving (2). Bounded approximation applies, in particular to \(h(z)={\bf1}_{z>2t}-{\bf1}_{z<-2t}\), by Gaussian smoothing.

When both errors and both noises are bounded by \(t/2\), the product in (2) cannot be negative and equals one if \(|D|\ge4t\). Elsewhere it is at least minus one. The union bound and the two marginal Gaussian tails give (1). This argument only uses separate error bounds on the two planes. For a fixed number of output coordinates apply (1) to each coordinate. Real components of a covariant transport are always taken **after** fixing the normal links on that one step. All resulting norm events for covariant errors are gauge invariant.

## 2. A reflected slab with an orthogonal transport and a signed increment

On an isotropic periodic \(N^d\) box with even N let
\[
 D_N=\log Z(N/2,N,\ldots,N)-\tfrac12\log Z(N,\ldots,N).
\]
In **every** axial direction the projected transfer T with top eigenvalue normalized to 1 satisfies
\[
  1\le\operatorname{Tr}T^N\le\operatorname{Tr}T^{N/2}\le e^{2D_N}.             \tag{3}
\]
This follows using \(T\ge0\) and the cancellation of the normalizing factors. Full permutation symmetry of the axes matters.

Consider an axial slab of width r. A decoration is an orthogonal matrix G on \(\mathbb R^a\) and a vector z at its first boundary, both measurable functions of the slab links, including boundary-plane links. Require the reflection law
\[
           G^{\rm refl}=G^{\mathsf T},\qquad z^{\rm refl}=-G^{\mathsf T}z .      \tag{4}
\]
Reflection exchanges the ends and reverses the oriented normal links. There need be no independence across adjacent slabs. Repeat this same rule on m consecutive slabs, \(mr\le N/2\). Set
\[
             S_m=\sum_{j=1}^m G_1\cdots G_{j-1} z_j .
\]
For \(a\le4,\ R>0,\ u>0\),
\[
 P\big(|S_m|\ge u R\sqrt m,\ \max_j|z_j|\le R\big)
      \le C(m+1)e^{2D_N-u^2/8}.                                              \tag{5}
\]
In particular this is a conditional method for **refuting** small \(D_N\). No uniform bound on the complementary trace has been assumed independently.

To prove this, first clip z radially at R on each slab, preserving (4). Include a unit vector v with uniform probability on its sphere as a boundary variable. Write \(K_r(X,dY,d\omega)\) for the positive measure of a slab, with X fixed at the first plane, Y the last, \(\omega\) its other links, with half spatial factors on both boundaries and the scalar normalization per step of T. Its undecorated kernel is \(T^r\). For real t use the operator
\[
   A_t f(X,v)=\int K_r(X,dY,d\omega)\,
                  e^{t v\cdot z} f(Y,G^{\mathsf T}v).
\]
It is bounded by the triangle inequality in the v variable and \(\|T^r\|=1\). Changing variables on the sphere and reflecting gives \(A_t^*=A_{-t}\). On the complex Hilbert space its numerical radius satisfies
\[
 w(A_t)\le e^{t^2R^2/2}.
\]
Indeed take the absolute value of the test vector, use positivity preservation, and on this nonnegative vector replace \(A_t\) by its symmetric part. The latter has the factor \(\cosh(t v\cdot z)\le e^{t^2R^2/2}\). The operator with factor one has norm at most one by the same triangle inequality. This estimate is on the numerical radius, since the tilted transfer need not be normal.

For a bounded operator A with \(w(A)\le M,\ M>0\),
\[
             \|A^m\|\le e(m+1)M^m .
\]
On \(|y|M<1\), \(1-yA\) and its adjoint are bounded below by \(1-|y|M\) by testing the real part. This gives invertibility and the resolvent bound. Use the Cauchy formula for the power series of \((1-yA)^{-1}\) at radius \(m/((m+1)M)\).

Let J include scalar functions as functions constant in v. The normalized expectation of \(e^{t v\cdot S_m}\), including uniform initial v, is
\[
 \frac{\operatorname{Tr} T^{N-mr} J^* A_t^m J}{\operatorname{Tr}T^N}.
\]
This is the slab integral with the undecorated positive closing arc. One may multiply kernels before taking the trace, since after integrating v the decorated kernel is bounded by the scalar kernel times \(e^{m|t|R}\). Thus (3) bounds the moment by \(e(m+1)e^{2D_N+mt^2R^2/2}\). A uniform sphere point satisfies \(v\cdot S_m\ge |S_m|/2\) with probability bounded below by a positive dimension constant. Use \(t=u/(2R\sqrt m)\). Removing clipping on the specified event proves (5).

## 3. Products and the imaginary error

In the applications let \(L=\log b,\ b\to\infty,\ N\le b,\ D_N\le L\). With \(u=L\), (5) allows any polynomial number of deterministic choices of rules and subarcs, with total exception probability \(e^{-cL^2}\). A clipping radius is deterministic. We never condition the transfer on a good set extending outside its slab.

Let U and V be two unit transports on the same slab, each becoming its inverse under reflection. They can also be single-step translates of each other with the second brought back by the two endpoint connectors. Identify the imaginary space with \(\mathbb R^3\) or \(\mathbb R\) and set
\[
       G=\operatorname{Ad}U,\qquad z=\operatorname{Im}(V\bar U).
\]
This has (4). If \(|V_i-U_i|\le\rho\) on every slab, then outside the exceptions of (5) for all consecutive subarcs, for \(P=U_1\cdots U_m,\ Q=V_1\cdots V_m\),
\[
 \begin{split}
 |Q-P|&\le C L\sqrt m\,\rho,\\
 \left|Q\bar P-1-\sum_i G_1\cdots G_{i-1}z_i\right|
             &\le C L^3 m\rho^2,
 \end{split}                                                               \tag{6}
\]
provided \(L^2\sqrt m\,\rho\) is sufficiently small. For the second formula G acts on the imaginary subspace. Indeed
\[
 Q\bar P=\prod_{i=1}^m
    \operatorname{Ad}_{U_1\cdots U_{i-1}}(V_i\bar U_i)
\]
in increasing order, extending the adjoint action to fix scalars. Each real increment is \(-|V_i-U_i|^2/2\). On an interval of length h the imaginary sum is at most \(L\sqrt h\,\rho\) by (5). For a subinterval the preceding rotation preserves the bound. Bisect into nearly equal parts. If at smaller nodes the product increments are bounded by \(2L\sqrt h\,\rho\), the difference from the linear sum is bounded by the sum of the real costs and the products of the two child bounds over all nodes. Each level costs at most \(C L^2 h\rho^2\), and there are \(O(L)\) levels. This proves (6) by induction since \(CL^3 h\rho^2\le L\sqrt h\,\rho\) in the stated regime.

Suppose W is a linear variation at U satisfying
\(\operatorname{Re}(W\bar U)=0\) and reflecting to \(\bar W\). Then
\[
    z'=\operatorname{Im}((V-U-W)\bar U)
\]
also satisfies (4) with this same G. Consequently, if \(|V_i-U_i-W_i|\le E_0\), outside the extra exceptions of (5),
\[
 \left|Q-P-\sum_i U_1\cdots U_{i-1}W_i U_{i+1}\cdots U_m\right|
       \le L\sqrt m\,E_0+C L^3m\rho^2 .                                     \tag{7}
\]
The factor \(\sqrt m\) on the old error will allow iteration.

A distinct use of (5) concerns a translation across h planes. On the first plane take a covariant open transport F. Across one step let \(Gq=l q\bar r\), with l,r the two unit connecting links at its ends. Put \(z=GF(Y)-F(X)\) in the **full** real space. These obey (4). The sum telescopes with the accumulated endpoint connectors, giving
\[
 \left|\text{translated F brought back to the initial endpoints}-F\right|
       \le L\sqrt h\,\rho                                                     \tag{8}
\]
if each connected step costs at most \(\rho\), outside the exceptions of (5). This use requires F to depend only on the tangent links on its own plane.

## 4. The full electric count from approximating the thin loop

Here is the precise interface for a use of §§1–3. Use an even spatial side N and also the time period N. Let \(P_i\) be the thin straight spatial holonomies based at one common point. For each spatial axis i let \(Q_i\) be a unit holonomy observable of the links of **one** spatial slice, covariant at its basepoint. It has the electric center transformation of \(P_i\), including the continuous phase symmetry for U(1) when that group is used. Write \(\Delta\) for the adjacent temporal step, with the connecting link at the basepoint. Set
\[
          \eta=\max_i E|Q_i-P_i|^2,\qquad
          \epsilon=N\max_i E|\Delta Q_i|^2,                                   \tag{9}
\]
in the periodic thermal law. Suppose for SU(2) that
\(\eta+\epsilon=o(1)\) whenever \(D_N\le (d-1)(\log2)/2\). Then
\[
                D_N\ \ge\ \frac{d-1}{2}\log2-o(1).                            \tag{10}
\]
In the regime \(D_N\) is bounded by that threshold, for every subset A of the spatial directions the sector odd in precisely A has top eigenvalue \(\lambda_A\) satisfying \(\lambda_A^{N/2}=1-o(1)\), normalizing the vacuum eigenvalue to 1. Thus all \(2^{d-1}\) electric sectors count, including the vacuum. This conclusion uses approximation of the thin loop, in addition to small temporal variation of the chosen trial.

Indeed, in the vacuum law at fixed spatial volume,
\[
 E_0\prod_{i\in A}(\operatorname{Re}P_i)^2\ge 4^{-|A|}.
\]
On any finite time torus, reflect through the basepoint plane perpendicular to one of these axes and the opposite plane. All the other straight loops are on the first plane. The half-circle transports of the chosen loop are conditionally independent identically distributed after reflection. Thus the conditional expectation of \(4(\operatorname{Re}P_i)^2-1=\operatorname{Tr}\operatorname{Ad}P_i\) is nonnegative, as a squared Frobenius norm. Iterate and take infinite time. No such reflection is applied to loops protruding from the plane.

For a nonnegative one-slice observable h, \(E_0 h\le \operatorname{Tr}(T^N) E h\) by the ground term in the trace, with T here in the time direction. Hence by (3) at bounded \(D_N\), the product \(F=\prod_{i\in A}\operatorname{Re}Q_i\) satisfies \(E_0 F^2\ge4^{-|A|}-o(1)\). It is a physical scalar in the desired sector. In the eigenbasis of T, writing its eigenvalues as \(t_j\) with \(t_0=1\), for real F
\[
 \operatorname{Tr}(T^N) E|\Delta F|^2
  =\sum_{i,j}(t_i^{N-1}-t_j^{N-1})(t_i-t_j)|F_{ij}|^2
  \ge 2(1-\lambda_A^{N-1})(1-\lambda_A) E_0 F^2                             \tag{11}
\]
for nonempty A. This follows from the ordinary adjacent-time trace, dropping the nonnegative terms with both indices excited. The strictly positive ground vector is fixed by all flips by uniqueness. Since \(1-\lambda_A\ge(1-\lambda_A^{N/2})/(N/2)\), (9), (11) and the product triangle inequality imply the claim. Now use (3).

For U(1) take \(F=\prod Q_i^{k_i}\) for integer vectors k. The corresponding symmetrized identity is the same as (11) for a complex F, by expanding the modulus square. The two ground terms belong to opposite charge sectors with equal top eigenvalues by complex conjugation. Here \(E_0|F|^2=1\) identically. For every integer K with \(e^{2D_N}\epsilon (d-1)^2K^2\le 1/4\), each \(|k_i|\le K\) gives a sector of top eigenvalue with N/2 power at least \(1/2\). Thus \(e^{2D_N}\ge (2K+1)^{d-1}/2\). Choosing the largest admissible K, or using \(e^{2D_N}\epsilon\ge c_d\) if K is zero, yields
\[
           D_N\ \ge\ \frac{d-1}{2(d+1)}\log(1/\epsilon)-O_d(1).                \tag{12}
\]
This needs no thin-loop approximation.

## 5. Checks

The following Python uses standard libraries. It checks the reflection of transported imaginary errors and the product variation by exact rational quaternion arithmetic. It independently evaluates the two signs in (2) with an odd trigonometric polynomial by a finite Fourier sum, and checks a tilted transfer on a three-state system with a rotation and a cycle current. The last two are numerical consistency checks. No floating point inequality is used in the proofs. The finite thermal Wilson diagnostics in XXVII use both controls first and concern the same electric winding observable. None of these estimates by themselves infer a **positive** mass gap from a flux response.

# Subgaussian transport on the original periodic lattice at any stride

30 December 2026 · w-8b4e · Cells 2 and 3 · Paper theorem for review

The period need not be a multiple of the stride. The transport
need not be close to the physical straight line, nor have a
positive transfer on the transported space. Only the scalar
unmarked transfer needs positivity. In particular no comparison
of partition functions with different periods enters the estimate.

This strengthens [ThermalTilt.md](ThermalTilt.md) and
[ReversibleChains.md](ReversibleChains.md) for bounded errors.
The estimate is independent of the dimension of the moving frame.
It also gives a concentration estimate for reversible
antisymmetric currents. The application here is to unit
quaternions in the homogeneous four-dimensional SU(2) Wilson law.

## 1. Statement

Let \(T\) be the physical transfer along an axis of even
period \(L\) on a periodic box, at arbitrary real positive
coupling. Fix \(1\le d<L\). Each slab of \(d\) steps uses
its two boundary layers of tangent links, all internal layers
and the intervening normal links. On a slab let \(R\) be a
measurable orthogonal map of a finite-dimensional real
Euclidean space, and let \(e\) be a vector there. Under reversal
of the slab require
\[
                 R_{\rm rev}=R^{-1},\qquad
                     e_{\rm rev}=-R^{-1} e.                        \tag{1}
\]
Repeat the same rule on successive slabs. Write
\[
       S_h=e_1+R_1 e_2+\cdots+R_1\cdots R_{h-1}e_h,
            \quad 1\le h\le H=\lfloor(L-1)/d\rfloor .
\]
If \(|e|\le a\) then with an absolute constant \(C\)
and each integer \(k\ge1\),
\[
        \boxed{\quad \|S_h\|_{2k}\le C\sqrt{k h}\,a .\quad}          \tag{2}
\]
In particular suppose \(\Pr(|e|>a)\le\rho\) for one slab.
Then for \(t>0,\ a>0\),
\[
         \Pr(|S_h|>t)
                 \le h\rho+2\exp(-c t^2/(h a^2)).                  \tag{3}
\]
Use (2) with the vector set to zero on failure, leaving
the rotations unchanged. This respects (1). Use a union
bound on the original arc, and Markov with \(k\) a suitably
small constant times \(t^2/(h a^2)\) rounded down when
that is at least one. For \(a=0\) the first term suffices.

Examples are \(R v=U v\bar V\) with two reversible unit
quaternion slab transports, and \(e=f(X)-R f(Y)\) for any
single-slice function with \(X,Y\) the two ends. The sum
telescopes. For \(f=1\) its length is just the distance
between the ordered products of the two transports.
With \(R=1\) one obtains ordinary sums of antisymmetric
increments, which need not be gradients.

We use the following properties only. The scalar transfer
is a nonnegative symmetric kernel defining a positive
semidefinite Hilbert–Schmidt operator, \(Z=\operatorname{Tr}T^L>0\).
Unmarked \(d\)-slab path weights give the kernel \(T^d\)
and reverse symmetrically. They concatenate by integrating
against the common boundary measure, closing all \(L\) steps
for the periodic expectation. For the Wilson action use the
half spatial weight on the two ends and the ordinary normal
link integrals, as in [Flux.md](Flux.md). In particular the
law is unmodified by any marking. All the following kernel
bounds use ordinary cyclic integrals with these path weights.

Normalize \(a=1\). We will prove a bootstrap, for this
**one fixed model and period**, with
\[
      A_k=\max\left(1,\max_{1\le h\le H}
                    \frac{\|S_h\|_{2k}}{\sqrt{k h}}\right),
               \qquad A_k\le C_1 A_{2k}^{1/2}.                    \tag{4}
\]
This gives \(A_k\le C_1^2\) by iteration, since
\(A_j\le\max(1,\sqrt{H/j})\) deterministically.

## 2. Pairing and a finite Gaussian probe

First consider even \(h\) with \(10dh<L\).
Let \(g\) be a standard independent Gaussian in the vector
space. Denote by \(\mathcal P\) its complex polynomial space
of degree at most \(2k\), with Gaussian \(L^2\) norm and
orthogonal projection \(P\). The scalar injection \(J\)
tensors a slice function with the constant 1. Put
\(\eta=1/\sqrt h\). In each **pair of slabs** denote
the product by \(Q=R_1R_2\) and increment by \(u=e_1+R_1e_2\).
In the ordinary \(2d\)-step kernel integrate the operator
on \(\mathcal P\)
\[
          \psi(g)\longmapsto
             P\!\left[e^{z\langle g,u\rangle}
                               \psi(Q^{-1}g)\right].
\]
Use its polynomial in \(z\) through degree \(2k\), denoting
the integrated kernel by \(K(z)=\sum_{j=0}^{2k} z^j K_j\).

We list the bounds used below. Domination of a matrix
kernel by \(bT^n\) means the pointwise operator norm
is at most the indicated scalar kernel.
\[
 \begin{split}
       &K_0\ge0,\qquad K_j^*=(-1)^j K_j,\\
       &K_j\text{ is dominated by }
                          ((8\sqrt k)^j/j!)T^{2d},\\
       &K_0+i y K_1\text{ is dominated by }
                          \sqrt{1+64 k y^2}\, T^{2d}
                                    \qquad(y\in\mathbb R).       \tag{5}
 \end{split}
\]
Indeed orthogonal rotations act unitarily and preserve
the polynomial space. Reversal of a pair takes \(Q\)
to \(Q^{-1}\) and \(u\) to \(-Q^{-1}u\), proving the
adjoint relation. \(K_0\) is the square of the self-adjoint
unmarked single-slab rotation kernel. That single-slab
kernel can have eigenvalues of both signs.

For a unit vector \(v\), multiplication by
\(\langle g,v\rangle\) on polynomials of degree at most
\(m\), with output in degree at most \(m+1\), has norm
at most \(2\sqrt{m+1}\). Rotate to a coordinate and use
the normalized Hermite recurrence, whose raising and
lowering coefficients on index \(j\) are \(\sqrt{j+1}\)
and \(\sqrt j\). This proves the second bound using
\(|u|\le2\) and output degrees at most \(4k\).
For the third use \(1+i y\langle g,u\rangle\) before
projection. Its squared modulus is \(1+y^2\langle g,u\rangle^2\).
All constants in (5) are dimension independent.

Let \(\zeta\) run over the unit circle with its uniform
probability. Write \(P_{\rm circ}\) for the orthogonal
projection retaining Fourier powers 0 through \(2k\).
Set
\[
         W_s=P_{\rm circ}\!\left[K(\eta\zeta)^{s/2}J\right]
                 \qquad(s=0,2,\ldots,h).
\]
One may project after each pair. Since a coefficient of
degree \(j\) increases the Gaussian degree by at most \(j\)
and there are no negative circle frequencies, the angular
projections have no effect on these coefficients from
the constant input. Thus the integrand of \(W_s\) on a
path of \(s\) slabs, applied to the constant, is
\[
            \sum_{j=0}^{2k}\frac{(\eta\zeta)^j}{j!}
                                \langle g,S_s\rangle^j.            \tag{6}
\]
This uses the product order in \(S_s\). In particular,
its angular \(L^2\) norm is at most
\[
             b_s=\sum_{j=0}^{2k}
                      \frac{(2\eta\sqrt k)^j}{j!}|S_s|^j ,
\]
since the \(2j\)-th moment of a real standard Gaussian
is \((2j-1)!!\le(4k)^j\). Use \(S_0=0\).

## 3. Columns weighted by the exact remaining time

Let \(\lambda_i>0,\xi_i\) be the positive eigenvalues
and corresponding orthonormal eigenvectors of \(T\),
with multiplicities. For even \(s\le h\) use the vectors
\[
    (v_s)_i= Z^{-1/2} \lambda_i^{L/2-ds}\, W_s \xi_i .             \tag{7}
\]
The common norm is the square sum over \(i\) and the
\(L^2\) norm over slice, circle and Gaussian. Thus
\(\|v_0\|=1\). For a pair kernel \(B(\zeta)\) on slice
and Gaussian polynomials, denote by \(\mathcal B\) the
map acting on column \(i\) by \(\lambda_i^{-2d} B(\zeta)\).
There is no need for this map to be bounded on all vectors.
All products below are used on columns with spare powers.
In particular
\[
             v_{s+2}=P_{\rm circ}\mathcal K(\eta\zeta)v_s .
\]

Put \(p=2h\). For any product of \(j\le p\) such maps,
each kernel dominated by \(T^{2d}\) at every \(\zeta\),
\[
       \|\mathcal B_j\cdots\mathcal B_1 v_s\|
          \le \|b_s\|_{L^2(\text{periodic law})}
          \le M:=e^{2\sqrt2 k} A_{2k}^{2k}.                       \tag{8}
\]
Here \(j=0\) is included. For the first inequality the
squared norm sums the columns with weights
\(\lambda_i^{L-2d(s+2j)}\). This exponent is positive
since \(2d(s+2j)\le10dh<L\). Consequently the spectral
sum restores exactly the kernel \(T^{L-2d(s+2j)}\)
between the two ends of the squared product. There is
no contribution at eigenvalue zero. More explicitly, if
\(D=B_j\cdots B_1 W_s\), the squared norm at fixed
\(\zeta\), before its average, is
\[
                 Z^{-1}\operatorname{Tr}
                         (T^{L-2d(s+2j)}D^*D).
\]
Use (6) and Cauchy–Schwarz on the two angular vectors at
the meeting point. Each of the \(B\)'s costs its ordinary
unmarked weight. The resulting bound is an expectation
in the original period of \(b_s\) on each of two arcs,
multiplied together. Both marginals have the same second
moment by translation and reversal. Cauchy–Schwarz proves
the claim. With empty arcs the same proof uses \(J\).
All traces with nonempty inserted arcs can be evaluated
by Hilbert–Schmidt products. For the second inequality use
\(\||S_s|^j\|_2\le(\sqrt{2ks}A_{2k})^j\) for \(j\le2k\)
and \(\eta\sqrt{s}\le1\).

At a given step abbreviate \(v=v_s,\ m=\|v\|,\ r=(M/m)^{1/p}\ge1\).
The constant coefficient is nonzero, for instance rotation
preserves constants, so \(m>0\). In fact \(m\ge1\).
If \(B\) as in (8) is normal on each circle fiber, then
\[
                     \|\mathcal B v\|\le m r.                     \tag{9}
\]
This is scalar moment interpolation between orders zero
and \(2p\) by the spectral theorem on each column and
circle fiber, followed by Hölder. Equivalently use the
normal direct sum and direct integral with their natural
domains. No operator norm bound comparing \(B\) to
the small eigenvalues \(\lambda_i^{2d}\) was used.

## 4. The skew estimate on these columns

Write \(\mathcal C=\mathcal K_0,\ \mathcal E=\mathcal K_1\).
We need a bound on the full complex circle with **quadratic**
cost in \(\eta\). We have
\[
       \|\mathcal C v\|^2+\|(\mathcal C-I)v\|^2
                        \le m^2(r^4+2r^2/p).                     \tag{10}
\]
Indeed the multiplier in the spectral measure of
\(\mathcal C\) is \(1+2(t^2-t)\) at \(t\ge0\). For
\(t\le r\), \(t^2-t\le r^2-r\). For \(t>r\), the excess
is at most \(t^2-r^2\le r^2(t/r)^{2p}/p\), by Bernoulli's
inequality. Use (8) at \(p\), with \(M=m r^p\), and
\(1+2(r^2-r)\le r^4\).

Write \(x+i y=\eta\zeta\) on each fiber. Split the linear
approximation as the average of
\(\mathcal C+2x\mathcal E\) and \(\mathcal C+2i y\mathcal E\).
For the first, \(x\mathcal E\) is skew, so in its cross
term one may replace \(\mathcal C v\) by
\((\mathcal C-I)v\). Thus
\[
 \begin{split}
 \|(\mathcal C+2x\mathcal E)v\|^2
 &\le\|\mathcal C v\|^2+\|(\mathcal C-I)v\|^2+
                                      8\eta^2\|\mathcal E v\|^2\\
 &\le m^2(r^4+2r^2/p+512 k\eta^2 r^2),
 \end{split}
\]
by (5) and (9) for \(\mathcal E/(8\sqrt k)\). The second
operator is self-adjoint fiberwise. Its norm on \(v\)
is at most \(m r\sqrt{1+256 k\eta^2}\), by (5) and (9)
after normalizing. All higher coefficients are normal
by (5) and cost at most
\(m r (8\sqrt k\eta)^j/j!\) after the powers of \(z\).

Putting \(t=8\sqrt k\eta\) and dropping the final orthogonal
projection in a norm gives
\[
 \begin{split}
       \|v_{s+2}\|&\le m r^2
           \left(\sqrt{1+2/p+8t^2}+\sum_{j\ge2} t^j/j!\right)\\
           &\le m^{1-2/p} M^{2/p}
                            \exp(1/p+8t^2).                       \tag{11}
 \end{split}
\]
For \(t\le1\) bound the square root by \(1+1/p+4t^2\)
and the sum by \(t^2\). For \(t\ge1\) factor out \(e^{1/p}\)
and use \(3t+e^t\le e^{8t^2}\).
Iterate (11) from \(s=0\). Since \(p=2h\) and
\(\eta^2=1/h\),
\[
          \|v_h\|\le e^{1/4+256k} M^{h/p}
                         = e^{1/4+256k} M^{1/2}.                 \tag{12}
\]

## 5. Recovering the moment, including long arcs

Take the coefficient \(2k\) and pair \(v_h\) with \(v_0\),
or equivalently take the inner product against
\(\zeta^{2k} v_0\) in the circle variable. The column
sum gives the complementary \(L-dh\) steps, and the Gaussian
integral gives \((2k-1)!!/(2k)!=1/(2^k k!)\). Therefore
\[
        \frac{\eta^{2k}}{2^k k!}\mathbb E |S_h|^{2k}
            \le \|v_h\|\le e^{1/4+(256+\sqrt2)k} A_{2k}^{k}.
\]
This proves the bound of (4) on the short even arcs, since
\(k!\le k^k\).

If \(H<20\), use the deterministic bound. Otherwise put
\(m_0=2\lfloor H/20\rfloor\), which is at least \(H/20\).
Split a general arc into pieces of this length, a shorter
even remainder and at most one singleton. All positive
even pieces meet \(10dh_{\rm piece}<L\). The norm of the
total sum is bounded pointwise by the sum of piece norms,
since preceding rotations are isometries. Apply Minkowski,
translation invariance and Cauchy–Schwarz on at most
21 square roots of the piece lengths. This proves (4)
and completes (2)–(3).

### Scope and diagnostics

The use of (8) at twice the target moment order is paid
for by the exponent \(1/2\) in (4). Absolute values of
individual tilted paths throughout (11) would give a linear
loss. A single self-adjoint signed kernel could also break
(10): at a negative eigenvalue \(-1\) the multiplier there
is 5. Finally, if reversal is removed a fixed positive
increment with identity rotation accumulates ballistically.
The theorem does not control nonreversing rules in that
generality.

Run `OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_slab_moments.py`
with NumPy. The program compares 54 marked histories with
direct cyclic path sums, both with spare time for (8) and
with only one unused step for the moment identity. It uses
signed permutations with negative one-slab eigenvalues,
checks powers on weighted columns, tests (10) and the skew
calculation on 1,200 matrices, and includes signed, nonnormal,
period-rounding and direction counterexamples. See also
`check_tilt.py` for a different angular probe.

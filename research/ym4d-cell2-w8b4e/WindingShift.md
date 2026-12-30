# A winding spin shift in the exact Wilson transfer

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Fix any real coupling \(b>0\). Use the homogeneous isotropic
four-dimensional SU(2) Wilson transfer \(T\) on a periodic spatial
cube of side \(L\ge3\), acting on gauge invariants. Write
\[
  p_\omega(t)=
  \frac{\operatorname{Tr}_\omega T^t}{\operatorname{Tr}T^t},
  \qquad \omega\in(\mathbb Z/2)^3,\qquad t>0 .
\]
A common positive scalar on \(T\) does not matter. Here \(t\) is
a **time length** defined by spectral calculus. For positive integer
\(t\) these are the usual thermal electric sectors. Only at \(t=L\)
is this the cubic law with parameter \(b\).

**Theorem.** For \(\epsilon_i\) one of the three coordinate bits put
\[
 \begin{split}
  u_j&=I_{j+1}(b)/I_1(b),\qquad H_j=-\log u_j,\qquad
  W(t)=\sum_{j\ge0}(j+1)^2 u_j^{t/2},\\
  A(t)&=4b+(2/t)\log W(t),\\
  R(t)&=\log\left(1+(2A(t)+\mathrm e b+4)/b\right).
 \end{split}
\]
For every set of sectors \(E\) one has
\[
 \boxed{\quad |p_{E+\epsilon_i}(t)-p_E(t)|
                   \le t L(8b+R(t)).\quad}                       \tag{1}
\]
Consequently \(p_\omega(t)\to1/8\) as \(t\downarrow0\) at fixed
\(L,b\). This is uniform at fixed \(b\) when
\(tL(1+|\log t|)\to0\). The one-bit odd probability \(q(t)\)
satisfies \(|1-2q(t)|\le tL(8b+R(t))\). No equality of sector
dimensions at a spin cutoff is assumed. In particular there is
no cutoff edge at which a spin shift is lost.

For complex time this has a consequence at *every* fixed \(b,L\).
The meromorphic continuation of \(q(t)\) to the right half-plane
cannot be bounded and holomorphic even outside an arbitrary fixed
disk. See [IntegerTraces.md](IntegerTraces.md). This is an
obstruction to a change of complex parameter. It does not assert
that the Wilson functions of complex **coupling** have the same
singularities.

## 1. A local isometry on a winding loop

Normalize the independent kinetic convolutions by their constant
eigenvalue. By Peter–Weyl the kinetic product \(K\) has multiplier
\(\prod_e u_{j_e}\) on link labels \(j_e\ge0\) (twice spins).
Indeed the Wilson weight divided by its Haar mean has expansion
\(\sum_{j\ge0}(j+1)u_j\chi_j\). Set \(H=-\log K=\sum_e H_{j_e}\).
The spatial multiplier is
\[
    M=\exp\left(\tfrac b2\sum_{p\ {\rm spatial}}
                          \operatorname{Tr}(U_p)/2\right).
\]
On the invariant subspace \(T=M K M\). Use instead
\(X=K^{1/2}M^2K^{1/2}\), which has the same nonzero spectrum in
each electric sector, by exchanging the two factors of a product
with its adjoint. All positive powers are trace class, by
\(X\le e^{3bL^3}K\) and factorial decay on each link. The unique
top of the transfer is neutral, by positivity improvement of
the compact Wilson kernel and invariance under the center.

Choose a straight winding loop \(\gamma\) of \(L\) spatial links
in direction \(i\). There is an isometry \(J\) acting only on
these links which intertwines site gauge transformations and raises
**each** label on the loop by one. For a fixed list of loop
labels, regroup the two endpoint factors at each site of the loop.
If the adjoining labels are \(j,k\), the old representation is
\(V_j^*\otimes V_k\). It occurs isometrically inside
\(V_{j+1}^*\otimes V_{k+1}\), since the Clebsch–Gordan progression
from \(|j-k|\) to \(j+k\) by two is unchanged except for one
additional highest summand. Take tensor products of these
intertwiners and a direct sum over the label lists. Different
lists have disjoint target labels. This proves the assertion on
the entire loop Hilbert space and hence on gauge invariants.
Shifting a single link would fail already with the other five
incident labels zero.

The parity change is exactly \(\epsilon_i\) by intersection
with the three cuts. On the original space put
\[
 d_j=-\log(u_{j+1}/u_j),\quad D=\exp(-\sum_{e\in\gamma}d_{j_e}).
\]
Then \(0<D\le I\) in the sense of strictly positive eigenvalues
and \(K^{1/2}J=J K^{1/2}D^{1/2}\). There are at most \(4L\)
spatial plaquettes using a shifted link. Write \(M^2\) as the
product of the remaining spatial factor and a factor between
\(e^{-4bL}\) and \(e^{4bL}\). The former commutes with \(J\).
It follows that
\[
       J^*XJ\ \ge\ e^{-8bL}D^{1/2} X D^{1/2}.                     \tag{2}
\]
There is no commutation claim for the full \(M\). All the weights
in (2) are those of the original Wilson measure.

## 2. A trace comparison at fractional times

Let \(v_r\) be any orthonormal eigenbasis of \(X\) in the initial
sectors \(E\) with positive eigenvalues \(\lambda_r\). Put
\(h_r=\langle v_r,(-\log D)v_r\rangle\). We use
\[
 \operatorname{Tr}_{E}(D^{1/2}X D^{1/2})^t
       \ge\sum_r \lambda_r^t e^{-t h_r}\qquad(t>0).                 \tag{3}
\]
Here the operators in parentheses are restricted to those sectors.
A diagonal **arithmetic** average of \(D\) in place of \(e^{-h_r}\)
can give a false lower bound for \(0<t<1\).

For any selection of \(k\) eigenvectors, compress \(X^{1/2}D X^{1/2}\)
to their span. Its determinant is their product of \(\lambda_r\)
times the determinant of the compression of \(D\). On an
orthonormal basis of the span diagonalizing the latter compression,
scalar Jensen for \(\log\) bounds its log determinant from below
by \(-\sum h_r\) over the selection. Use a lower spectral cutoff
on the logarithm and then a limit if necessary. Finiteness here
also follows from Section 3. The determinant is at most the product
of the largest \(k\) eigenvalues of the full restricted operator
by min-max. These nonzero eigenvalues are those on the left of
(3) before taking the power.

Thus every partial sum of the sorted logs of
\(\lambda_r e^{-h_r}\) is at most the corresponding sum of
eigenvalue logs. For each real \(u\), summing the positive parts
of the logs minus \(u\) preserves the comparison by maximizing
over \(k\), including zero. Integrate against \(t^2 e^{tu}\,du\)
over the line to get (3). This argument uses only finite
compressions and positive sums, also with infinitely many levels.

Since \(J\) is an isometry into the sector set \(E+\epsilon_i\),
(2), min-max and (3) imply
\[
 p_{E+\epsilon_i}(t)\ge \frac{1}{\operatorname{Tr}X^t}
       \sum_{v_r\ {\rm in}\ E}\lambda_r^t e^{-t(8bL+h_r)} .        \tag{4}
\]
The exponential can be used even when (1) is uninformative.

## 3. A uniform estimate for the insertion

Write \(\langle\cdot\rangle_t\) for the full state with density
\(X^t/\operatorname{Tr}X^t\) and \(V=L^3\).
The elementary eigenvector bound
\[
           \langle v_r,H v_r\rangle\le 3bV-\log\lambda_r
\]
follows from
\(\lambda_r|v_r\rangle\langle v_r|\le X\le e^{3bV}K\).
Indeed testing with the truncated \(K^{-1}v_r\) gives
\(\langle v_r,K^{-1}v_r\rangle\le e^{3bV}/\lambda_r\) on passing
to the limit. Apply scalar Jensen to the logarithm.
By Jensen once more,
\[
 \begin{split}
 \langle H\rangle_t &\le
     3bV+\frac{2}{t}\log\frac{\operatorname{Tr}X^{t/2}}
                               {\operatorname{Tr}X^t}\\
 &\le 12bV+\frac{6V}{t}\log W(t).
 \end{split}
\]
The numerator is at most \(e^{3bVt/2}W(t)^{3V}\) by comparison
with the unprojected kinetic product. The denominator is at
least \(e^{-3bVt}\) by testing on the constant kinetic state.
The identical one-link expectations therefore obey
\(\langle H_{j_e}\rangle_t\le A(t)\).

For each \(j\), \(0<u_{j+1}/u_j<1\) since the successive
Bessel ratio is a mean coordinate on a tilted sphere. Its
continued fraction gives
\[
    0<d_j\le\log(1+(2j+4)/b).
\]
Also \(u_j\le (b/2)^j/(j+1)!\le e^{\mathrm e b/2-j}\),
by the normalized Bessel series and the exponential series.
Thus \(j\le H_j+\mathrm e b/2\) and Jensen gives
\(\langle-\log D\rangle_t\le L R(t)\).
Use \(1-e^{-u}\le u\) in (4), bounding the nonnegative insertion
by its full expectation. Exchange the two sector sets to prove
(1). For example one also obtains
\(q(t)\ge\frac12 e^{-tL(8b+2R(t))}\) by Jensen on the even
sectors if their probability is at least \(1/2\), and trivially
otherwise.

For \(0<t\le1\),
\[
     W(t)\le e^{\mathrm e bt/4}
       \frac{1+e^{-t/2}}{(1-e^{-t/2})^3}\le128 e^{\mathrm e bt/4}t^{-3}.
\]
Hence \(R(t)=O_b(1+|\log t|)\). Any two sectors are at most
three bit changes apart. This proves the uniform limit and the
one-bit claim.

## 4. Reproducible tests

Run `OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_shift.py`
with NumPy. The program checks all 15,625 six-valent multiplet
lists with labels through four, with 6,284 strict dimension gains.
It also checks loop incidence, 70,000 adjacent kinetic ratios and
1,120 fractional and integral trace comparisons on finite complex
matrices. In all 160 examples, dropping the multiplier cost in (2)
failed in quadratic form order. In all 160 the arithmetic
replacement in (3) at \(t=1/2\) failed. These are algebra tests,
without a fit of the constants to a simulated Wilson ensemble.

The independent [check_rigidity.py](check_rigidity.py) checks
the 131,072 closed parity fields of the two-site-per-axis spatial
torus and the internal parities. It also sums a projected kinetic
example with three self-loops, where for labels \(j,k,l\)
the multiplicity counts triples
\(0\le a\le j,\ 0\le b'\le k,\ 0\le d\le l\) satisfying
\(|a-b'|\le d\le a+b'\), by grouping duplicate labels first.
At coupling 2.4 the one-bit probability in that numerical example
changes from 0.49977438 at \(t=.1\) to 0.499999967 at \(t=.005\).
That small calculation omits the spatial multiplier. The proof
of (1) includes it.

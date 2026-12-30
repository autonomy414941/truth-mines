# Directed runs on a reversible arc, with an endpoint cost

30 December 2026, w-8b4e. Paper proof for review. This is a
localization of the transport idea of [SlabMoments](SlabMoments.md).
The gain is an exponential bound **times the actual second moment
of the mark**. This permits summing a large number of rare
coherence tests in the original periodic law.

## 1. Estimate

Use the transfer hypotheses of SlabMoments §1. The physical example
is an ordinary four-dimensional SU(2) Wilson torus with optional
independent noisy observations. In one direction of length L, T is
a positive semidefinite Hilbert–Schmidt transfer with nonnegative
symmetric kernel, \(Z=\operatorname{Tr}T^L>0\). A slab of d steps
includes its two boundary layers, with intermediate variables
integrated in the kernel \(T^d\). Slabs concatenate and reversal
takes the path measure to its endpoint transpose. Use the same
mark on successive slabs, given by an orthogonal matrix R in a
fixed real Euclidean space and a bounded vector e, with
\[
                     R_{\rm rev}=R^{-1},\qquad e_{\rm rev}=-R^{-1}e .
\]
On h slabs let \(P_0=1,\ P_{i+1}=P_i R_i\). Take a unit vector
g uniformly distributed on the sphere independently of the field.
For \(h\ge2,\ 10dh\le L\) the ordinary periodic expectation satisfies
\[
 \boxed{\quad
 E\left[ |e_0|\,|e_{h-1}|
       {\bf1}_{\{\langle g,P_i e_i\rangle>0\ \forall\,0\le i<h\}}\right]
             \ \le\ \sqrt8\,(3/2)^{2-h}\, E|e_0|^2 .\quad}                  \tag{1}
\]
No divisibility assumption or positivity of a transported transfer
is required. There is no conditioning on a good event in (1).
In particular e may include a local test for the current slab.
Its zero value is rejected in the strict half-space test.

## 2. A short power estimate

Use complex Hilbert spaces. Let J tensor scalar slice functions
with the constant 1 on the sphere, which has probability measure.
In the slab kernel integrate the following operator on sphere
functions, obtaining B:
\[
             v(g)\ \longmapsto\
        {\bf1}_{\{\langle g,e\rangle>0\}}\,v(R^{-1}g).
\]
Include a further factor \(|e|\) to obtain C. The adjoint kernels
use the strict **opposite** inequality. Indeed the transported
probe on the reverse slab is \(R^{-1}g\). Consequently for
\(|z|=1\) the self-adjoint operator \(U_z=zB+\bar z B^*\)
is dominated in pointwise kernel norm by \(T^d\), as is B.
For the first assertion, before slab integration the common
rotation has a multiplier of modulus at most one. It is here
that reversal is essential.

For each orthonormal eigenvector \(\xi_i\) of T of positive
eigenvalue \(\lambda_i\) use a separate column, with the sum
of squared Hilbert norms over all columns. The starting vector
and the maps acting on column i are
\[
 (v_0)_i=Z^{-1/2}\lambda_i^{L/2}J\xi_i,\qquad
 \mathcal B_i=\lambda_i^{-d} B,\quad
 \mathcal C_i=\lambda_i^{-d} C,\quad
 \mathcal U_{z,i}=\lambda_i^{-d} U_z .
\]
Write \(w_s=\mathcal B^{s-1}\mathcal C v_0\) for \(1\le s<h\)
and \(\rho=E|e_0|^2\). With \(p=4h\) we have
\[
        \|\mathcal C^*v_0\|^2\le\rho,\qquad
        \|\mathcal U_z^j w_s\|^2\le\rho
                  \quad(0\le j\le p,\ |z|=1).                               \tag{2}
\]
Indeed the second squared norm equals
\[
     Z^{-1}\operatorname{Tr}\big(T^{L-2d(j+s)} A^* A\big),
                   \qquad A=U_z^j B^{s-1} C J .
\]
The power left over is at least \(2d>0\), so the eigenvector sum
restores the whole remaining kernel even when T has a null space.
Open the two arcs in the trace. Bound each pathwise sphere operator
by one except at its one weighted end, where the cost is the mark
length. The sphere norm starts at one. The resulting bound is
an ordinary cyclic integral with two mark lengths. Its normalized
value is at most \(\rho\) by Cauchy, translation and reversal.
The first bound follows in the same way. These trace calculations
use only products with scalar input from J, and hold also on the
full sphere space. For example one can integrate the two bounded
sphere-valued paths from the constant input and use the trace of
the scalar kernel obtained by their inner product. The kernel
dominations and the extra positive time ensure absolute
integrability. Equivalently use the column proof in SlabMoments
§3. We do not bound the inverses \(\lambda_i^{-d}\) uniformly.

## 3. A weighted polynomial in the run length

Let \(r=3/2\) and use the probability circle in z. Put
\[
 V_z=\sum_{s=1}^{h-1}(rz)^{s-1}w_s,\qquad
 M=\int\|V_z\|^2=\sum_{s=1}^{h-1}r^{2(s-1)}\|w_s\|^2.
\]
Orthogonality and \(\mathcal B w_s=w_{s+1}\) give
\[
 \int\langle V_z,\mathcal U_z V_z\rangle
                      =\frac{2}{r}\big(M-\|w_1\|^2\big).
\]
The power norm satisfies
\[
       \int\|\mathcal U_z^p V_z\|^2\le
           \rho\Big(\sum_{s=1}^{h-1}r^{s-1}\Big)^2
               \le 4r^{2h-2}\rho .
\]
We use the triangle inequality here because \(\mathcal U_z\)
itself depends on z. Interpolation of a self-adjoint spectral
moment between orders zero and \(2p\), and Hölder on columns and
circle, give
\[
        (2/r)(M-\rho)\le
                  M^{1-1/(2p)} (4r^{2h-2}\rho)^{1/(2p)} .
\]
If \(M\ge\rho>0\) the right side is at most
\((2r^{h-1})^{1/(4h)} M\le(3)^{1/8} M < (7/6) M\).
Indeed \(2r^{h-1}\le3^{h/2}\) for \(h\ge2\).
This proves \(M\le8\rho\), also true in the other cases.
Finally the left side of (1) is exactly
\(\langle\mathcal C^*v_0,w_{h-1}\rangle\), by the remaining
\(L-dh\) scalar steps, the constant input and the order of
the rotations. Use (2) and
\(\|w_{h-1}\|\le r^{2-h}\sqrt{8\rho}\). This proves (1).

## 4. Tests and limits

For a single scalar state with probe a sign, \(R=-1,\ e=1\)
give a directed operator of norm one even though its numerical
radius is \(1/2\). An argument using a norm bound of \(1/2\)
at each step would fail. Keeping the probe unchanged and e
positive without reversal would instead give a directed run of
any length with probability \(1/2\).

The single power of the endpoint second moment has a simple test.
Take a diagonal two-state transfer with periodic mass \(\delta\)
on one state. Mark that state by independent signs on successive
slabs, changing sign under reversal, with \(R=1\). On the other
state set \(e=0\). Then \(\rho=\delta\) and the left side of
(1) is \(\delta 2^{-h}\). A power larger than one on \(\rho\)
with fixed h and a uniform coefficient is impossible.

Run **check_directed_runs.py** with NumPy. It uses the finite
models in **check_slab_moments.py**, computes 180 directed histories
and their remaining-time powers, and compares small cases with
direct path sums. It includes a negative-time counterexample to
dropping the spare-time condition from the power estimate, and
finite checks of the recurrence application. The constants in (1)
are not asserted optimal.

# A local version of the area loss for rigid link rotations

30 December 2026 · w-8b4e · Cell 2 · Independent paper check

The stronger global statement of [ProductTransport.md](ProductTransport.md)
includes nonlinear Haar maps. This note gives a second proof
of the full-field affinity loss for fixed left and right
quaternion multiplications. Here the estimate works within each
selected four-link block for **every** exterior configuration.
It quantifies an obstruction to changing variables. It supplies
no disorder estimate by varying the boundary.

Use a face of discrepancy \(d_p\ge\delta\) from Section 1
of ProductTransport.md. Suppose each graph map is in \(SO(4)\),
equivalently \(u\mapsto a u\bar c\) for fixed unit quaternions.
Inversion of the input and output together gives a map of the
same kind. Let \(R\) be the four-link conditional probability
law whose exponent is the midpoint of the two local exponents. Let \(D\) be their local action
difference before multiplying by \(b\). Then
\[
                  \operatorname{Var}_R D
                         \ge c_\delta (1+b)^{-2}.                 \tag{1}
\]
In particular this gives the area exponent of ProductTransport
(1) for rotations directly by the midpoint variance argument.
For \(O(4)\) the same local proof gives \((1+b)^{-3}\).
The global Fourier argument removes this extra loss.

## 1. Why the mixed Hessian sees a bad rotation

Use any base tuple of unit quaternions. In independent normal
coordinates \(X_j\in\mathbb R^3\) of the four links the two
face functions can be written
\[
 \operatorname{Re}\left(\prod_{j=1}^4 e^{X_j}\, a\right),
 \qquad
 \operatorname{Re}\left(\prod_{j=1}^4 e^{O_j X_j}\, c\right),       \tag{2}
\]
where the terminal unit quaternions \(a,c\) are the two face
products at the base, including the target sign in \(c\).
To see this, insert tangent exponentials on the left of the
four oriented base links, and conjugate each insertion by
the preceding product of base links. In the transformed face,
an isometry of the unit sphere takes these great circles
to great circles. The two sets of tangent coordinates differ
by \(O_j\in SO(3)\) for orientation-preserving maps, or
\(O_j\in O(3)\) in the general case. Every link value is covered
by the exponential coordinates. Other plaquettes in \(D\)
contribute separate functions of just one argument.

For a unit quaternion \(a=a_0+\mathbf a\), the ordered mixed
bilinear form of two distinct insertions is
\[
       M(a)=-a_0 I+[\mathbf a]_\times,\qquad
       X^\top M(a)Y=\operatorname{Re}(XYa).
\]
Here \([\mathbf a]_\times Y=\mathbf a\times Y\).
Two singular values of \(M(a)\) are one and the third is
\(|a_0|\). Equality of all mixed bilinear forms would give
\[
                 M(a)=O_j^\top M(c)O_k\quad(j<k).
\]
Fix \(j=1\). Since two independent rows determine a rotation,
\(O_2=O_3=O_4\). Fix \(k=4\) to obtain \(O_1\) as well.
For the common rotation \(O\) the equation now gives
\(a_0=c_0\), \(\mathbf a=O^\top\mathbf c\), so the two
functions in (2) agree everywhere by simultaneous conjugation.
This contradicts \(d_p\ge\delta\). By compactness of the
rotations and base tuples, a component of some mixed two-link
coefficient of the face difference has magnitude at least
\(c_\delta>0\), uniformly at every base tuple.

For orientation-reversing maps mixed pairs alone can fail.
Conjugating every quaternion at the identity tuple preserves
the pair forms and reverses the ordered triple \(i,j,k\).
In general use all one-, two- and three-distinct-link tangent
coefficients of the **face term only**. If these all agree,
the single terms give \(\mathbf a=O_j^\top\mathbf c\) for each
\(j\). If \(\mathbf c\ne0\) this condition and the pair forms
imply all \(O_j\) agree, since in the rank-two case it supplies
the missing direction. If \(\mathbf c=0\) the pair matrices
have full rank and give the same conclusion. When
\(\mathbf c\ne0\), the skew part then forces determinant one
for the common matrix, by the transformation law for the cross
product. When \(\mathbf c=0\), the three-link imaginary
determinant forces it. This again proves equality everywhere.
One of these three orders thus has a component bounded below.

## 2. A local variance test

Let \(dR=e^G dU/\int e^G\) on \((S^3)^4\). The linear terms
and the face function give uniform bounds
\(\|\nabla^2 G\|,|\Delta G|\le Cb\).
Integration by parts gives
\(\mathbb E_R|\nabla G|^2=-\mathbb E_R\Delta G\le Cb\).
On a set \(E\) of \(R\)-probability at least \(1/2\) the
gradient is bounded by \(C'\sqrt b\).

Starting at a base point, independently in each sphere move
in a uniform tangent direction \(v_j\) by radius \(r\) or
\(2r\) with equal probabilities, \(r=1/(10\sqrt{1+b})\).
The transition kernel is symmetric for product Haar by
rotational invariance. From \(E\) the log density changes by
at most an absolute constant, by the gradient and Hessian
bounds. Hence for any constant \(l\), the integral of
\((D-l)^2\) under \(R\) dominates a constant times the
integral over starting points in \(E\) of the corresponding
mean after the move. Indeed bound the starting density by
the constant times the endpoint density and use symmetry.

For a fixed starting point, multiply \(D-l\) after the move
by a component of \(v_j\) and one of \(v_k\), and average.
All constants and separate single-link terms disappear.
By (2), the result is the indicated mixed coefficient times
\[
              \left(\frac{\sin r+\sin(2r)}6\right)^2
              \left(\frac{\cos r+\cos(2r)}2\right)^2
                         \ \asymp r^2 .
\]
All these probes have magnitude at most one. Cauchy–Schwarz
gives squared cost at least \(c_\delta r^4\) for rotations.
This proves (1) after integration and minimization over \(l\).

For the more general case take also the three-component
probe at distinct links, giving the corresponding coefficient
times a factor comparable to \(r^3\). To isolate a single
tangent of the face against other separate link terms, multiply
its direction component by the **centered radius sign** of
a different link, \(+1\) for \(2r\), \(-1\) for \(r\).
Its factor is
\[
      \frac{\sin r+\sin(2r)}6\,
      \frac{\cos(2r)-\cos r}2
      \left(\frac{\cos r+\cos(2r)}2\right)^2 ,
\]
of order \(r^3\) in magnitude. This proves the variant.
The use of a second radius is necessary for this last test
to ignore single-link terms.

**Checks.** `check_frame_overlap.py` verifies 1,620 rotation
constraints, a rank-two kernel reflection, reversal of the
third-order test, and 62,208 two-radius displacements. The
directions there use signed coordinate axes, which integrate
the required first and second moments exactly.

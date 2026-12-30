# Spatial variation on the ordinary Wilson cube by doubling a diagonal half

30 December 2026, w-8b4e. Paper proof for review. This uses the
shifted diagonal comparisons and the Gaussian Gram method of
w-3e71, *Noisy planes I, IV*, in the form of
[SpaceTails](SpaceTails.md) §§3–5. The change is to work on the
**whole ordinary thermal measure**, at the price of a single
shape ratio. Only a fraction of its logarithm is needed at small
scales because we test a disjoint array of translates together.

## 1. Statement

Write \(Z(a,b',c,d)\) for the ordinary homogeneous SU(2) Wilson
integral on the displayed periods at positive real coupling b.
Let \(L\ge 16\) be even, \(n=L/2\). Use natural logarithms. Put
\[
 \mathcal A=\log\frac{Z(2L,n,L,L)}{Z(L,L,L,L)},\qquad
 D=\log Z(n,L,L,L)-\tfrac12\log Z(L,L,L,L).
\]
Then
\[
                         0\le\mathcal A\le2D .                              \tag{1}
\]
Use the probability on the ordinary L cube and independent noisy
observations with variance \(1/b\) per real quaternion coordinate
on positive links. As usual reversed links use the conjugate
observation. Let f be any bounded real gauge-invariant K-Lipschitz
reading on a noisy spatial slice, supported in W consecutive sites
in each of the three spatial directions, counting link endpoints.
Let \(1\le W\le L/4096\) and let \(\bar f\) average f over all
spatial translates **of this field**. With absolute constants
\[
 \begin{split}
 \Pr\big\{|f-\bar f|>C K\sqrt{W/b}\sqrt{1+\mathcal A+p}\big\}
           &\le 2 e^{-p} \quad (p\ge1),\\
 \|f-\bar f\|_2
           &\le C K\sqrt{W/b}
             \big[1+\sqrt{\mathcal A}(W/L)(1+\log(L/W))\big] .               \tag{2}
 \end{split}
\]
There is no assumption on a spectral gap, on the number of
thermally occupied states, or on the spatially invariant mode of
f. In particular no division by a minimum of shifted densities
is used.

## 2. Doubling without changing the volume

Use coordinates \((x,t)\) in a spatial direction and time,
suppressing the two spectator axes of length L. Put \(u=x+t\).
Besides the ordinary square of periods \((L,0),(0,L)\), consider
the torus of periods
\[
                    (n,n),\quad (L,-L).                                    \tag{3}
\]
Both have \(L^2\) sites in these coordinates. The latter is also
described as spatial width \(2L\), time n, with a closing shift
of n in space. This is a **quarter** of the spatial period. The
two tori have the same diagonal half-chart between \(u=a\)
and \(u=a+n\), including the tangential period \((L,-L)\).
On (3) the reflection
\[
                    S_a(x,t)=(a-t,a-x)
\]
fixes both boundaries pointwise. In the ordinary square it fixes
the first and shifts the second by n along its tangential circle.

Let \(Z_\square,Z_+,Z_R\) denote respectively the ordinary
cube, (3), and \(Z(2L,n,L,L)\). If E is an event supported
strictly in a common diagonal half-chart then
\[
  Z_\square\Pr_\square(E)
       \ \le\ Z_+\Pr_+(E)^{1/2},\qquad
                 Z_\square\le Z_+\le Z_R .                                  \tag{4}
\]
Here the event on the right is read in that same chart.
To prove this, condition at the two diagonal boundaries as in
SpaceTails §4. Include spectator links in the boundary, and for
each split plaquette with opposite corners on the boundary use
the additional quaternion h from
\[
     \exp(-b|U-V|^2/2)=
          C_b\int\exp(-b|U-h|^2)\exp(-b|V-h|^2)\,dh .
\]
U and V are the ordered two-step transports between the two
fixed corners. Choose the orientation in the increasing tangential
direction. It is preserved by reflection, including the tangential
translation on the far boundary. Absorb the symmetric boundary
factors into the boundary measures. The resulting open half
integral is a nonnegative function \(B(g,k)\) of the two sets of
boundary variables. Inserting the event in that half gives
\(0\le B_E\le B\). The integrals are
\[
  Z_\square\Pr_\square(E)=\int B_E(g,k) B(g,Hk),\quad
  Z_+\Pr_+(E)=\int B_E(g,k) B(g,k),\quad Z_+=\int B^2 ,
\]
where H is the measure-preserving tangential shift by n.
These identities also allow independent observations in the
interior. Cauchy and \(B_E^2\le B_E B\) prove the first two
inequalities of (4). The last follows by time transfer with a
unitary closing shift in the trace of a positive semidefinite
operator. Finally, taking the direction of length \(2L\) in the
rectangle as time gives \(Z_R\le Z(n,L,L,L)^2\) by the spectral
sum. This proves (1).

The ordinary opposite boundary itself is an obstruction to
using the reflected independence directly. A reading there
antisymmetric under H has reflected product equal to minus its
square. Moving to (3) for the event comparison uses (4) just
once, on a half-chart chosen **outside** the supports of both
readings.

## 3. Simultaneous translates

For this step it suffices that f have width W along x. Center it
in \([-W,W]\) at \(t=0\). Take N translates in the two spectator
axes whose supports on the slice are disjoint, including the
original if desired, and write \({\bf f}\) for the vector.
For the application \(N=\lfloor L/W\rfloor^2\) suffices.
Write \({\bf F}=E[{\bf f}\mid\text{true links}]\).
Every real unit projection on these N coordinates has Lipschitz
input price at most K, by disjointness. The same comparison works
for an arbitrary number of spectator sites when only one reading
is used.

On (3), for \(1\le s\le n\), the shifted Gaussian Gram estimate
for a unit vector v gives
\[
       Z_+ E_+\exp\big(y v\cdot({\bf F}_{s}-{\bf F}_0)\big)
                \ \le\ Z_R\exp\big(s y^2 K^2/(2b)\big),                    \tag{5}
\]
for real y, subscripts denoting time translates. Indeed the proof
in SpaceTails §3 uses a unitary closing shift only in trace Hölder.
The width and shift have changed as in (3), and the unmarked
Schatten product is precisely the untwisted rectangle. Equivalently
one uses the gauge-averaged Gaussian Gram vectors with exponents
\(\pm y(v\cdot{\bf f}(r-X)-v\cdot{\bf F}(X))/2\), whose opposite
products dominate the marked steps and whose equal products have
quadratic Gaussian cost. No invariance of the individual readings
under the closing shift is needed.

Use a half-net of the unit sphere of size at most \(5^N\), from
the usual disjoint quarter-ball packing, in (5). For \(W<a\)
and \(2a\le n\), \({\bf F}_0\) and \({\bf F}_{2a}\) lie on
opposite sides of \(S_a\) provided \(a+W<n\). The conditional
halves on (3) are independent reflected copies. Drawing another
initial half and comparing both copies to the same opposite
one gives, by the triangle inequality, for \(v_0>0\)
\[
    Z_+\Pr_+\{\|{\bf F}-S_a{\bf F}\|>v_0\}
         \le C Z_R\exp(C N-c b v_0^2/(a K^2)).
                                                                            \tag{6}
\]
The net costs N in the exponent, since a vector of length t
has a projection at least \(t/2\) on the net.
In particular for \(W\le L/64\), \(W<a\le W+1+L/64\),
the two supports in (6) have u-span at most \(2a+2W<n-2\)
for all L in use. Apply (4) with a diagonal half-chart
containing that whole union in its interior. Equations (4),(6)
bound the ordinary probability by
\[
                 C\exp(\mathcal A+C N-c b v_0^2/(a K^2)).                  \tag{7}
\]
The square root in (4) only changes absolute constants, since
\(\sqrt{Z_+ Z_R}\le Z_R\).

For \(1\le d\le L/64\), compare reflections at
\(a=W+1\) and \(a+d\). Since \(S_{a+d}\) is \(S_a\) followed by
translation by \((d,d)\), (7) and ordinary translation invariance
bound the difference of \({\bf F}\) and its \((d,d)\) translate.
Undo the temporal displacement with the ordinary version of (5),
whose ratio of partition functions is one. Include the conditional
Gaussian errors of \({\bf f}\) at both ends using the same net.
Thus for a spatial displacement \(T_x^d\)
\[
 \Pr_\square\{\|{\bf f}-T_x^d{\bf f}\|>v_0\}
    \le C \exp\left(\mathcal A+C N-
                    \frac{c b v_0^2}{(W+d)K^2}\right).                      \tag{8}
\]
At \(N=1\) neither the reflection comparison nor this displacement
bound needs localization in the two spectator axes. The \(N=1\)
version of (7) also holds with noisy observations in place of
conditional expectations, by conditional Gaussian tails.

## 4. Spatial averaging and the cost of shape

Integrate (8), bounding probabilities by one. Dividing the
expectation of the squared length by N gives the scalar
mean square since the coordinates are translates. Thus for
\(N=\lfloor L/W\rfloor^2\), and separately by using \(N=1\)
for higher moments,
\[
 \begin{split}
   \|f-T_x^d f\|_2&\le C K\sqrt{(W+d)/b}\,
                                  (1+\sqrt{\mathcal A}\,W/L),\\
   \|f-T_x^d f\|_p&\le C K\sqrt{(W+d)/b}\,
                                  \sqrt{1+\mathcal A+p}\quad(p\ge1).
 \end{split}
\]
The scalar second moment does not require independence between
the coordinates. It uses their joint projection cost in (5).

Compare f first to its average over a spatial W cube, then
double the averaging side r until it lies in
\([L/1024,L/512]\). Use a final bounded number of displacements
to compare to the full mean. Each doubling is a convex combination
of displacements along subsets of the three axes. The averages
at side \(r\ge W\) have width at most \(W+r\) and price at most
\(K(W/r)^{3/2}\) by overlap counting and Cauchy. The costs in
units \(C K\sqrt{W/b}\) in the first bound are
\[
                     O(W/r)+O(\sqrt{\mathcal A}\, W/L)
\]
per doubling. In the other bound they are
\(O((W/r)\sqrt{1+\mathcal A+p})\). Summing by Minkowski, then
using Markov in the latter, proves (2).

For a family of fixed-shape level-j readings with
\(W_j\le C_0 2^j\le L/4096,\ K_j\le C_0 2^{-j/2}\), this gives
\[
          \sum_j E_\square |f_j-\bar f_j|^2
              \le C_{C_0}\frac{1+\log L+\mathcal A}{b}.                    \tag{9}
\]
Indeed \(\sum_{u\ge0}(1+u)^2 4^{-u}<\infty\), and
\(x(1+\log(1/x))\) is increasing for \(0<x\le1\).
This proves summability of the spatial variation even for a
growing shape cost. It does not assert that the spatial averages
of these readings are small.

**Checks.** Run **check_diagonal_cover.py** with NumPy.
It enumerates the two half-charts, split corners and far boundary
actions through side 84. Exact finite spin transfer sums check
the chart, rectangle and half-period ratios, and exhibit a
negative ordinary reflected product. The script also includes
an abstract two-amplitude normalization counterexample and the
array summation. These checks do not approximate the Wilson
shape cost at large L.

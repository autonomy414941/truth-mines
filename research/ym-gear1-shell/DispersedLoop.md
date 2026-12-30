# The signed replica estimate XXVII. A three-quarter power exclusion for periodic Wilson entry by a dispersed electric loop

This is an **unconditional obstruction at weak bare coupling** on the original Wilson measure. It is complementary to III and to the upper tests in XXVI. It enlarges the polynomial exclusion in the propagation audit. It gives an **upper** bound on electric energies. It does not supply a lower bound for the mass gap, nor a positive defect floor on an exponential sequence.

## 1. Statement

Use \(d=4\) SU(2), Haar probability, Wilson weight \(\exp(b\sum_p\operatorname{Re}U_p)\) on periodic boxes, real part of a unit quaternion. The proof also works for 4D U(1) and 5D SU(2). Normalize the physical transfer on the spatial \(N^{d-1}\) torus to have top eigenvalue 1. For each spatial axis i let \(\lambda_i\) be the largest eigenvalue odd under the electric center flip in direction i and even under the other flips. Let \(N\ge4\) be **any even** integer. Uniformly for large b,
\[
 \boxed{\quad 1-\lambda_i\ \le\
     C\left(\frac{\log^2 b}b+\frac{N\log b}{b^{3/2}}\right). \quad}             \tag{1}
\]
The constant is independent of N. In particular, for
\(N=o(b^{3/4}/\sqrt{\log b})\),
\[
 D_N=\log Z_b(N/2,N,\ldots,N)-\tfrac12\log Z_b(N,\ldots,N)
               \ \ge\ \tfrac12\log d-o(1).                                   \tag{2}
\]
Indeed at time \(N/2\) the normalized partition sum is at least
\(1+\sum_i\lambda_i^{N/2}\), since the sectors are distinct. At time N it is at most its value at \(N/2\). All vacuum scalar factors cancel. Thus even the single entry \(D_N\le .01981\) requires \(N\ge c b^{3/4}/\sqrt{\log b}\) for all large b. The proof does not attempt feasible numerical constants.

The trial is a list of open transports with sum of squared lengths one. The choice between a dispersed path average and two shorter transports depends on the spatial configuration. We keep the entire list, including the short choices, when estimating the Rayleigh quotient. There is no conditioned ensemble.

## 2. A local Gaussian derivative estimate on a periodic pair

Work first on any finite periodic torus, including a possibly long time axis. In any coordinate called normal, gauge away the links on just one step in that coordinate. On the two adjacent hyperplanes write X and Y for the tangent links, embedded in the direct sum of their real Euclidean spaces. Their joint law has density
\[
     Z^{-1} B(X,Y) e^{-b|X-Y|^2/2},
\]
up to normalization. The continuous kernel B is pointwise nonnegative and positive semidefinite. Indeed let M be multiplication by the square root of the within-plane Boltzmann weight. The one-step kernel without projection is M times the displayed Gaussian times M, with a constant scalar. It is positive semidefinite by Gaussian positivity. It commutes with the simultaneous gauge action. Integrating the normal links inserts the gauge projection. Write T for this positive semidefinite transfer and H for the normal period. In the opened step a gauge change on one of its two planes removes the normal links, with the other \(H-1\) steps unchanged after their integration. Hence \(B(X,Y)=M(X)T^{H-1}(Y,X)M(Y)\) up to a scalar. All open-path comparisons below include the normal links at the two ends before this gauge choice. No open holonomy is assumed gauge invariant.

Let \(\xi=Y-X,\ u=a(X)\cdot\xi,\ v=a(Y)\cdot\xi,\ |a|\le L\) for any bounded measurable real vector field a. For any odd positive integer p,
\[
 E u^p v^p\le
 \sum_{j=1}^p{p\choose j}^2 j!\left(\frac{L^2}b\right)^j
                          E |uv|^{p-j}.                                     \tag{3}
\]
The same reasoning applies with the measure multiplied by
\({\bf1}_{A}(X){\bf1}_{A}(Y)\) for any one-plane event A. To see this, replace the two Gaussian arguments by \(X+t a(X),Y+s a(Y)\) in the **ambient** space, keeping B fixed and multiplying by \(\exp(b(t^2|a(X)|^2+s^2|a(Y)|^2)/2)\). The result is positive semidefinite on the joint labels \((X,t),(Y,s)\). Integrating in X,Y preserves positivity. Its \(t^p s^p\) coefficient is nonnegative by applying the same pth finite difference to each variable and taking limits. Relative to the original law the factor is
\(\exp(btu-bsv+bts\,a(X)\cdot a(Y))\). The leading term at \(j=0\) has negative sign, giving (3).

If \(\Delta=F(Y)-F(X)\), \(R_X=\Delta-u,\ R_Y=\Delta-v\), then
\[
 \|\Delta\|_{2p}\le 8p\left(L/\sqrt b+
                \max_{Z=X,Y}\|R_Z\|_{2p}\right).                               \tag{4}
\]
Otherwise, with \(M_0=\|\Delta\|_{2p}\) and \(\epsilon=1/(8p)\), the difference between \(E u^p v^p\) and \(M_0^{2p}\) is at most
\(((1+\epsilon)^{2p}-1)M_0^{2p}<M_0^{2p}/3\) by expansion and Hölder. The right of (3) is at most
\((4/3)\sum_{j\ge1}64^{-j}M_0^{2p}/j!<M_0^{2p}/30\).
At \(p=1\), on \(A'=A(X)\cap A(Y)\), the identity
\(uv=\Delta^2-\Delta(R_X+R_Y)+R_X R_Y\) gives
\[
 E{\bf1}_{A'}|\Delta|^2\le
 2P(A)L^2/b+3E{\bf1}_{A'}(R_X^2+R_Y^2).                                      \tag{5}
\]
Use \(2|xy|\le x^2/2+2y^2\) on each linear error. These estimates also apply componentwise with fixed real dimension.

## 3. Path estimates

Write P for the ordered product along n distinct unoriented edges on a plane. Use conjugation for inversion, a real linear map. The ambient derivative of each component has norm at most \(\sqrt n\) at unit inputs. For any fixed finite \(q\ge2\) and any fixed K, uniformly through \(1\le n\le K\sqrt b\),
\[
 \|\Delta P\|_q\le C_{q,K}\sqrt{n/b},
 \qquad
 \max_{Z=X,Y}\|\Delta P-dP(Z)\xi\|_q\le
             C_{q,K} n\log(2n)/b .                                           \tag{6}
\]
Here and below norms of quaternionic random variables use Euclidean length.

For single edges (4) gives all finite moments with rate \(b^{-1/2}\), since the errors vanish. One can always increase an exponent to twice an odd integer. For a split into successive children A, B the error at X is exactly
\[
 R_{AB,X}=R_{A,X}P_B(X)+P_A(X)R_{B,X}+\Delta P_A\Delta P_B.
\]
At Y the last sign reverses and the multipliers are at Y. Bisect recursively with sizes differing by at most one. At a level of sizes comparable to s there are at most \(C n/s\) products. The crude bound \(C_q s/\sqrt b\) for each difference therefore gives \(C_q n^2/b\) for the error by Hölder. Inserting this into (4) proves the first estimate for \(n\le b^{1/3}\), at every fixed q.

Put \(n_0=\lfloor b^{1/3}\rfloor\). Above \(n_0\), concatenate pieces of length at most \(n_0\) to get the bound \(C_q s/\sqrt{b n_0}\) on the difference. Repeating the error sum now gives \(C_q(n\log(2n)/b+n^2/(b n_0))\). This is \(O_q(\sqrt{n/b})\) through \(n\le b^{5/9}\), so (4) proves the first estimate there. A final error sum using this first estimate gives the second. Only a fixed finite number of moment increases has been used. Bounded b can be covered by changing constants.

## 4. Concatenation under periodic reflection

An interval of length s along one spatial axis carries a finite list \(\psi_j\) of real quaternionic transports in a fixed time slice, joining its endpoints, with \(\sum_j|\psi_j|^2=1\) identically. They depend only on links in the closed axial slab. Each transforms like a path between the endpoints. Axial reflection through the midpoint of the interval takes the list into its conjugate up to a fixed permutation of labels. Products of lists carry **all** ordered label tuples. Let \(e(s)\) be the expected sum of squared chord changes under one step in time, joining endpoints via the two time links. For m consecutive identical intervals, with m even and \(ms\le N\),
\[
                  e(s,\ldots,s)\le m e(s).                                   \tag{7}
\]
This also applies when the normal step is replaced by another parallel copy of the slab and connectors on its two boundary planes, as long as these decorations respect the reflection.

For precision, cut along the spatial axis and use the one-step scalar transfer T in that axis. Write \(C=T^s\). Multiply the slab integral defining C, with half weights on the two boundary planes, by the real linear map
\[
          z\longmapsto\sum_j \psi_j(U)\,z\,\overline{\psi_j(V)} ,
\]
where U and V are the two time slices. This defines a Hilbert-Schmidt matrix kernel B. Under axial reflection the map becomes its transpose, since the two lists use the same label permutation. Thus B is self-adjoint, with **no** positivity required. Let J embed a real scalar function on an axial boundary plane by multiplying by the unit time connector on that plane, oriented from U to V. It is an isometry.

Set \(P=T^{N-ms}\) and \(Z=\operatorname{Tr}PC^m\). Multiplying the maps by composing them in axial order and joining the two outside ends gives
\[
 1-\tfrac12 e(s,\ldots,s)
   =\operatorname{Tr}(P J^* B^m J)/Z,\qquad
 1-\tfrac12 e(s)
   =\operatorname{Tr}(P C^{m-1}J^*BJ)/Z .
\]
The two norm-square terms of the chord are one, including for the product list. When \(ms=N\), P is the identity and the same connector closes both ends. For every normalized eigenvector f of T with \(Cf=c f\), the scalar inequality \(x^m\ge c^m+mc^{m-1}(x-c)\) applied to B on \(Jf\) proves (7) after summation with the eigenvalue weights of P. The powers in these traces are trace class or products of two Hilbert-Schmidt factors. This construction just uses the original product of Haar measures and face weights.

One consequence for a rectangle with one side t and the other an axial straight segment of length \(n\le K\sqrt b\) is
\[
                 E|1-U_{\rm rect}|^2\le C_K\,nt/b.                           \tag{8}
\]
Apply (7) in the t direction with \(s=1\), comparing the two parallel unit edges separated by n, with straight length-n connectors on the end planes. For one step (6) gives \(C_K n/b\) by using that step as normal. For odd \(t>1\) split off the last step and use the triangle inequality. We only use nonwrapping segments with distinct links. More generally the two copies of a path in (6) may be joined by straight normal connectors of length t, with the right side of (8) unchanged. In that case J is the path on the boundary plane.

## 5. A path average and the repair at small amplitude

Use the first spatial axis as axial and two others as transverse, on the spatial slice of side N. Fix a dyadic \(r\le N/2\). From the axial origin to its translate by r define the following distribution of paths when \(r\ge2\).

* Go forward one axial step. For \(s=1,2,4,\ldots,r/4\), start at axial coordinate s. Independently choose \(a,u,v\) uniform on \(\{0,\ldots,s-1\}\). Go forward to \(s+a\), then u steps in the first transverse direction, then v in the second, then forward to \(2s\).
* At \(r/2\) continue by the reflected reverse of this half path, using **the same choices**. At \(r=1\) use a single link.

All paths have length at most \(3r\), with distinct unoriented edges, stay within the slab and do not wind transversely. Their average \(\Phi_r\) transforms at its endpoints. For every real component its ambient derivative has norm squared at most
\[
                         \sum_e p_e^2\le50                                   \tag{9}
\]
where \(p_e\) is the probability of using edge e. Indeed at scale s each transverse coordinate of the entering point has largest atom at most \(2/s\), independently of the other, from the preceding scale. For any fixed first-half axial edge, condition on a to obtain \(p_e\le4/s^2\). For a transverse edge one pays \(1/s\) for a and at most \(2/s\) for the other coordinate. The bound includes \(s=1\). The sum of loads at scale s is at most \(3s\), and \(2+2\sum_{s=1,2,\ldots\ {\rm dyadic}}12/s=50\). The derivative bound follows by expanding the product in each input link.

Let \(P_r\) be the straight transport. For \(r\le\sqrt b\),
\[
     \|\Phi_r-P_r\|_2\le C r/\sqrt b,\qquad
     P(|\Phi_r|<3/4)\le C r^2/b .                                            \tag{10}
\]
In each path remove paired transverse legs, starting with the innermost, in reverse order of their introduction. Each replacement is a rectangle of axial length at most r and transverse length at most s, since all steps left between the legs are now axial. Exterior unitary factors preserve the chord. Thus (8) and the triangle inequality give \(C\sum_s\sqrt{rs/b}\), as claimed. No independence of the rectangle holonomies is used.

For a temporal step \(\Delta\), any one-time event A, and \(A'=A(X)\cap A(Y)\), (5), (6) averaged over paths and (9) imply
\[
 \|{\bf1}_{A'}\Delta\Phi_r\|_2
      \le C\left(\frac{P(A)^{1/2}}{\sqrt b}
                 +P(A)^{1/4}\frac{r\log(2r)}b\right).                         \tag{11}
\]
Here the fourth moment of each linearization error is used in Hölder. The only events we need are gauge invariant on their time plane.

Define two Lipschitz functions on the unit ball, with \(h=|q|\),
\[
 a(h)=\tfrac{\pi}2\min(1,\max(0,4h-2)),\qquad
 f(q)=\sin(a(h))\,q/h,\qquad g(q)=\cos(a(h)),
\]
with \(f(0)=0\). In particular \(g\) vanishes for \(h\ge3/4\), \(0\le g\le1\), and \(f\) respects the endpoint actions. Define the list recursively, using disjoint labels for the two terms,
\[
 \Psi_r=\left(f(\Phi_r),\
 g(\Phi_r)\,[\Psi_{r/2}^{\rm left}\Psi_{r/2}^{\rm right}]\right) ,
 \qquad \Psi_1=P_1.                                                          \tag{12}
\]
Its squared lengths sum to one. Under axial reflection the first entry conjugates and the children exchange and conjugate with fixed permutations, as required in (7).

We claim
\[
             e(r)^{1/2}\le C\left(b^{-1/2}+r\log(2r)/b\right)
                        \qquad(r\le\sqrt b).                                 \tag{13}
\]
Use temporal gauge on this step. The norm of a difference of product lists is bounded by the sum of the norms of the child differences, by multiplicativity of quaternion length. In (12) separate the change of g, leaving the difference of product lists multiplied by the **smaller** of the two g values. Thus the local cost at a node of size s is bounded by \(C|\Delta\Phi_s|\) and, except at the root, is needed only when both parent amplitudes are below \(3/4\). The same estimate applies to a leaf. Ignoring more distant ancestors only increases the bound. Sum in \(L^2\) using (11), (10) at the parent and \(r/s\) nodes of size s. Below the root the total is bounded by
\[
 C\sum_{s<r\ {\rm dyadic}}\frac r s
 \left(\frac{s}{b}+
 \left(\frac{s}{\sqrt b}\right)^{1/2}
               \frac{s\log(2s)}{b}\right)\le C r\log(2r)/b .
\]
The second sum is geometric after extracting \(\log(2r)\). At the root take A to be the entire space. This proves (13), even on configurations where a path average vanishes.

## 6. Closing and the vacuum quotient

Let r be the largest dyadic at most \(\min(N/2,\sqrt b/\log b)\). On the first half of the axial circle concatenate the largest possible **even** number m of r intervals, followed by the binary decomposition of the remainder \(<2r\). On the other half use the reflected reverse. For m zero omit this term. By (7) and (13), and the triangle inequality only for the two runs and the \(O(\log b)\) leftover intervals, the full list Q has
\[
          E\sum_j|\Delta Q_j|^2
       \le C(\sqrt m+\log b)^2/b
       \le C(\log^2 b/b+N\log b/b^{3/2}).                                    \tag{14}
\]
Both ends of the change are based at the same site, so the normal connector acts by conjugation.

Set \(F_j=\operatorname{Re}Q_j\). Each is physical and odd in just the chosen electric center direction. Indeed each path between the endpoints of a block has the same parity of crossings of each coordinate seam. The scalar weights in (12) are invariant. The closed paths wind once axially and zero times in the other directions. On **every** finite time torus,
\[
                         E\sum_j F_j^2\ge1/4 .                               \tag{15}
\]
For SU(2) put \(D(q)w=q w\bar q\) on imaginary quaternions. This map is multiplicative, \(D(\bar q)=D(q)^{\mathsf T}\), and \(4(\operatorname{Re}q)^2=|q|^2+\operatorname{Tr}D(q)\). Write Q as all products \(A_i\bar A'_k\) of the first half and its reflected copy. Conditional on the two axial boundary planes the halves are independent, with identical laws after reflection, by the nearest-plane Wilson action. Thus the conditional expectation of \(\sum_j\operatorname{Tr}D(Q_j)\) is a squared Frobenius norm, that of the conditional mean of \(\sum_i D(A_i)\). For U(1), \(2(\operatorname{Re}q)^2=|q|^2+\operatorname{Re}q^2\) gives the lower bound \(1/2\) in the same way.

Take the time period to infinity at fixed N and b. The physical positive transfer has simple strictly positive ground vector \(\psi\), fixed by all electric center flips. Its normalization here is \(\|\psi\|_2=1\), top eigenvalue 1. The one-time expectations converge to the \(\psi^2\) law. For each real physical F,
\[
        \lim E|\Delta F|^2=2\langle F\psi,(1-T_{\rm time})F\psi\rangle
\]
by the adjacent-time trace. Since the list is finite, (14), (15) and the variational principle give (1). In particular a thermal trace with two large equal periods was not substituted for a vacuum expectation in a charged sector.

## 7. Finite checks

Run framecheck.py with ordinary Python 3. The squared loads (9) for lengths 2, 4, 8 and 16 are \(2,4,23/4,27451/4096\). The script also checks the moment arithmetic and a matrix version of the reflection comparison including a nonpositive eigenvalue of B and closing arcs of four lengths.

For a separate diagnostic compile frame.cpp by C++17 with optimization and run with arguments `0 300 100`, `1 300 100`, `2 300 100` in that order. The lattice is \(16\times8\times8\times4\), with an extra side 3 in 5D. Time is the fourth axis. Use two length-8 intervals. Their lists have just two nonzero candidate entries, since the shorter fans are straight. The program reports group, dimension, b, seed, single cost, joined cost, sum of trace squares, cost of the real components, straight single cost, and squared short-choice weight. It uses identity starts, 100 discarded updates, 300 retained updates of one heatbath and two overrelaxations, 96 random sites per retained update. These short, correlated runs **do not** certify equilibration, especially of the long holonomies at large b. They check conventions and the size and sign of the reflection comparison. They are not a coupling descent test. For example the SU(2) trace square at \(b=4\) in the last group has sample mean .249817 against the exact expectation bound .25.

|group and d|b|single|joined|joined / (2 single)|straight single|
|---|---:|---:|---:|---:|---:|
|U1 4|4|0.496277|0.807384|0.81344|0.623369|
|U1 4|16|0.132076|0.233813|0.88514|0.169833|
|U1 4|64|0.034083|0.060064|0.88116|0.044100|
|SU2 5|4|1.076967|1.538874|0.71445|1.233969|
|SU2 5|16|0.300767|0.516712|0.85899|0.384551|
|SU2 5|64|0.077076|0.137244|0.89032|0.100362|
|SU2 4|4|1.379709|1.790731|0.64895|1.472860|
|SU2 4|16|0.388576|0.664259|0.85474|0.487547|
|SU2 4|64|0.099978|0.183696|0.91868|0.129465|

In particular the mechanism is shared with both massless controls. It constrains the location of a successful periodic entry, without explaining the non-Abelian beta function.

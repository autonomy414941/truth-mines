# The square-root test LI. A pointwise conservation law on the half mesh and the exact dual of the shared-edge relaxation

The weights in XLIX can be independent even on the sixteen corners at a given site. The price and force have to be shifted accordingly. Only the centered difference of the test multiplies the radial current. We keep the same nonnegative energy at both ends of each half edge, including in the scalar optimization. For the resulting relaxation we give a necessary and sufficient dual test on any finite periodic mesh. This equivalence is for the relaxation, not for the existence of stationary Wilson fields.

## 1. Point equation, with the force included

Use the conventions of XLIX and L. In particular take \(z=x+\sigma/4\), with \(F_i\) the sign change at fixed x and \(S_i\) the step from x to \(x+\sigma_i e_i\) and sign change there. For scalar data \(S_iF_j=F_j S_i\) when \(i\ne j\). In half-mesh notation write
\[
 z\pm i=z\pm e_i/2,\qquad
 \delta_i b(z)=b(z+i)-b(z-i)=\sigma_i(S_i-F_i)b(z).
\]
Use \(\int\) for the sum with measure \(1/16\). Thus \(\delta_i\) is skew-adjoint.

For the edge group j and its slot i, \(W_l=X_l=\sigma_i V_{ij}\),
\(G_l=X_l-\sigma_i F_i V_{ij}\), and the group sum is the force \(D_j\).
In the cyclic i slot of a triple, \(W_l=A_i,\ G_l=B_i=R_i-A_i\), with group sum zero. All symbols on a reflected corner use the reflected signs. Define
\[
 \begin{aligned}
 D(z)&=\sum_l|G_l|^2,\qquad
 J_i(z)=\sigma_i\sum_{l:\,i(l)=i} W_l\cdot G_l ,\\
 {\cal F}(z)&=\sum_{j,\ i\ne j}(1+S_i)(X_{j,i}\cdot D_j),\\
 C(z)&=\sum_{\rm triples}\sum_{(i,j,k)}
   (1+F_i)\big[y_i(y_j+S_j y_j)- S_k \tau\big].
 \end{aligned}                                                                 \tag{1}
\]
The last sum uses all **six** orders of the axes in each triple. Here \(y_i=y_{jk}=1-\Re P_{jk}\), and \(\tau\) is the triangle of length differences. In \(J_i\) the in-plane coefficient is the **unmodified** sine slot, without the factors \(\omega_l\) of L. Then, at each point,
\[
                     \boxed{C+{\cal F}=D-\sum_i\delta_i J_i .}                  \tag{2}
\]
This holds for arbitrary links in any real-part branches. The conclusion also holds locally wherever the terms are defined. The proof uses only finite support for the test functions.

To prove it, let \(\eta\) be an arbitrary real function of x and the signs and write
\(q_i=\eta+S_i\eta,\ p_i=\eta+F_i\eta\). Integrate
\[
    \sum_{\rm edges\ j}\sum_{i\ne j} q_i X_{j,i}\cdot G_{j,i}
                    -\sum_{\rm triples,cyc}p_i A_i\cdot B_i .                    \tag{3}
\]
The result is \(\int(\eta D+\sum_i(\delta_i\eta)J_i)\). In fact replacing q by p in plane gives just the weighted square by \(F_i\), and replacing p by q transversely gives the weighted square by \(S_i\). In the latter reflection the near and far norms exchange and their dot product is unchanged, as one sees in a gauge with identity i-links on the three-cube. Both remainders have coefficient \(S_i\eta-F_i\eta\).

On the other hand replace each in-plane G by the group sum minus the other entries, giving the integral of \(\eta{\cal F}\) and the cross products. For the edge k the product of slots i and j is \(-f_i\cdot f_j\), in the notation \(f_i=-\sigma_i V_{jk}\) with cyclic orientation in a chosen order of the triple. After \(F_j\) the coefficient of \(f_i\cdot f_j\) in the ordered contribution is \(q_i+F_j q_i\). In the transverse part \(B_i=\sum_{j\ne i}(A_j-R_j)\). The polarizations of XLV give
\[
 A_i\cdot(A_j-R_j)= S_k\tau-y_i(y_j+S_j y_j)
                     +f_i\cdot f_j+S_j(f_i\cdot f_j).
\]
For the pair of opposite orders the cross terms cancel exactly since
\(q_i+F_j q_i=p_j+S_i p_j\). The remaining terms give \(\int\eta C\). This proves (2) by skew-adjointness and arbitrary testing.

## 2. Another form with shared scalar edges

For each i let \(H=\sum_{j<k}\ell_{jk}^2\) and
\[
            H_i=\sum_{l:\,i(l)=i}|W_l|^2=H-\sum_{j\ne i}y_{ij}^2.
\]
On an undirected half edge e between z and \(S_i z\) take \(g_e\) to be the sum of \(|B_i|^2\) over the triples through i, and on an edge between z and \(F_i z\) take the sum of the in-plane \(|G_{j,i}|^2\) over \(j\ne i\). This is independent of which endpoint is used, by the same reflections as in §1. Let \(g_i(z)\) denote the edge going from z to \(z+i\). Then
\[
 \begin{split}
 D(z)&=\sum_i(g_i(z)+g_i(z-i)),\\
 2J_i(z)&=\delta_i H_i(z)-g_i(z)+g_i(z-i).                                      \tag{4}
 \end{split}
\]
Indeed the transverse difference of squares along \(S_i\) is \(2A_i\cdot B_i+|B_i|^2\). The in-plane difference at z minus the value at \(F_i z\) is \(2 X_{j,i}\cdot G_{j,i}-|G_{j,i}|^2\). The other components in each comparison have unchanged lengths. The sign \(\sigma_i\) selects the forward half edge. With \(L_{2,i}=-\delta_i^2\), the ordinary unit-step positive Laplacian in direction i, this gives
\[
 2(C+{\cal F})(z)=\sum_i\left[L_{2,i}H_i(z)
                    +g_i(z-2i)+g_i(z-i)+g_i(z)+g_i(z+i)\right].                 \tag{5}
\]
In particular the positive edge terms are not independent at successive sites. Replacing them by the sum at the central site alone is not justified.

At stationarity with chords bounded by m we also have
\[
               |J(z)|^2\le K H(z)D(z),\qquad
               K=\tfrac23(1+m/2+m^2/8).                                      \tag{6}
\]
Use the projected map proof in L §2 with \(w=1\), since the correction to W has already gone into \(H_i\). The full projection removes one third of the diagonal cost before the triangle estimate. There are further elementary bounds \(g_i(z)\ge l_i(z)\ge0\). A choice requiring only lengths is the sum of squared differences of the respective endpoint chords on \(S_i\) edges or sines on \(F_i\) edges. Here sine lengths are \(\ell\sqrt{1-\ell^2/4}\).

In particular one can use the purely scalar upper price
\[
 C^+(z)=\sum_{\rm triples}\sum_{(i,j,k)}(1+F_i)
       [y_i(y_j+S_j y_j)+ S_k(\ell_i\ell_j\ell_k)] .                            \tag{7}
\]
With \(C\le C^+\), this leaves only prescribed chord lengths. The superscript means an upper bound, not the positive part.

## 3. Dual with no duality gap

Fix finite periodic data \(H\ge0,H_i,C^+\) and edge lower bounds \(l_i\ge0\). Consider the following relaxation, using (4) to define D and J in terms of the edges:
\[
       g\ge l,\qquad D-\sum_i\delta_iJ_i\le C^+,\qquad |J|^2\le K H D.           \tag{8}
\]
It is a second-order cone problem. It imposes no equality of the unknown orientations of the group vectors. There is a useful *exact* dual criterion.

Choose two nonnegative scalar tests \(\eta,\chi\) and one arbitrary real four-vector test a on the half mesh. Require on every forward edge
\[
      p_i(z)=\eta(z)+\eta(z+i)-\chi(z)-\chi(z+i)
                         +\tfrac12(a_i(z+i)-a_i(z))\ge0.                        \tag{9}
\]
Then (8) is feasible **if and only if**, for every such choice,
\[
 \boxed{\quad \int\eta C^+
   \ \ge\ \int\left[-\tfrac12\sum_i H_i\delta_i a_i
        -\frac{K H}{4\chi}\sum_i|\delta_i\eta-a_i|^2
                             +\sum_i p_i l_i\right].\quad}                      \tag{10}
\]
Set the fraction term to zero where its numerator vanishes and to negative infinity when subtracting a strictly positive numerator divided by zero. The forward implication continues to hold for finitely supported tests on the full lattice. It also works with the signed C itself at stationarity.

For necessity use the exact identity
\[
 \int\eta(D-\sum_i\delta_i J_i)=
 \int\left[-\tfrac12\sum_i H_i\delta_i a_i+\chi D
           +\sum_i(\delta_i\eta-a_i)J_i + \sum_i p_i g_i\right].                 \tag{11}
\]
Indeed move the part \(a_i J_i\) using (4) and shift one endpoint on the edge contribution. Then use (6) and complete the scalar square.

For sufficiency take the following convex set of triples, where g ranges over \(g\ge l\), D is its incidence sum and J is now independent, fixed to zero on \(H=0\):
\[
 \left(D-\sum_i\delta_i J_i+u,\quad
        J_i-\tfrac12\delta_i H_i+\tfrac12(g_i-g_i({\cdot}-i)),\quad
        |J|^2/(K H)-D+v\right),\qquad u,v\ge0 ,
\]
where \(0/0=0\). Convexity follows by increasing the last slack if necessary. The set is closed. For a bounded sequence of output triples, summing the first coordinate bounds \(\int D\) and hence every g and u on this finite graph. The second then bounds J and the last bounds v. Take a convergent subsequence. If \((C^+,0,0)\) is not in this set, strictly separate it below the set by a linear functional. Write its coefficients as \((\eta,-a,\chi)\). The two independent slacks force \(\eta,\chi\ge0\). The linear coefficients of g are the \(p_i\) of (9), hence must be nonnegative. Minimizing over J yields exactly the negative fraction in (10), while minimizing over g gives the last term. The remaining term is obtained by skew-adjointness. Strict separation therefore violates (10). This proof includes zero sites without a strictly feasible starting point.

## 4. A scalar family and interpretation

For example let \(\eta>0,\ a_i=-2\delta_i\eta\) and
\[
 \chi(z)=\eta(z)+\min_i\big(2\eta(z)-\eta(z+i)-\eta(z-i)\big).
\]
Where this choice is positive, the edge comparison follows by summing the two one-direction expressions in place of the minima. Thus if positive everywhere it gives the sufficient obstruction
\[
 \int\left[-\sum_i H_i L_{2,i}\eta-
        \frac{9 K H}{4\chi}\sum_i|\delta_i\eta|^2+\sum_i p_i l_i-\eta C^+\right]>0
                       \quad\Longrightarrow\quad\text{no such stationary field}.
\]
The example requires summability or a finite graph. The full dual (9)–(10) avoids imposing positivity of this particular choice. It includes the freedom to reduce or change the vector correction for rough profiles.

On the full lattice one can price a test with finite support and all incident half edges, even when no bound is available for the reaction outside. To conclude the middle-amplitude gap from (8) alone would require a violating test for every possible nonflat stationary profile below the action threshold. We have not shown this. Exact duality distinguishes that task from an additional independent estimate of the signs of the mixed terms.

Run halfdiv.py beside sharpforce.py and jacobiedge.py with standard Python. It checks (2), (4), (5), and (11) by fractions at 768 off-shell corners with nonzero force terms, including mixed plaquette real-part signs. In (11) the random tests need not obey (9), since its sign is only used for the bound.

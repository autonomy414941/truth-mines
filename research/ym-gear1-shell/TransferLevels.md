# The signed replica estimate VIII. A family of physical transfer levels by creation on four links and simultaneous rotation in the loop

This replaces the 74 in VI by 8.073, supplies a stronger 6.415 throughout the proposed scaling window and gives extensive heat even in the neutral sector. The immediate application will be to the **relative** spatial replication test. This is an unconditional result at the cutoff. The energy bounds in this note are **upper** bounds and cannot alone give a mass gap.

## 1. Result

Take the ordinary isotropic four-dimensional SU(2) Wilson action with face weight \(\exp(b\operatorname{Re}P)\) in unit quaternion convention, \(b>0\). Consider physical transfer on a periodic spatial box of integer lengths \(v_i\ge3\), normalized to simple top eigenvalue 1. Set
\[
 H=9b/4,\quad U=(H+5)(2H+4)/3,\quad
 C_0=U(4/b+24/b^2+64/b^3+64/b^4),
\]
\[
 C_1=4(2H+4)/b+U(48/b^2+160/b^3+624/b^4+1152/b^5+768/b^6),
 \qquad R=1+\min(C_0,C_1).
\]
One may take \(k=\lfloor v_1/3\rfloor\lfloor v_2/3\rfloor\lfloor v_3/2\rfloor\). For **each** \(0\le d\le k\), in zero electric flux, there are at least
\[
                    \boxed{\quad \sum_{j=0}^d {k\choose j}
                                 \ \text{eigenvalues}\ \ge R^{-d} .\quad}        \tag{1}
\]
Count multiplicities including the vacuum. In particular the log gap is at most \(\log R\) and the log of the neutral heat trace at time t is at least \(k\log(1+R^{-t})\), also for the unprojected physical trace. For \(b\ge 1,1.1965,2.48,4,12\) the respective upper bounds on \(\log R\) are
\[
                         8.073,\quad7.667,\quad6.415,\quad5.956,\quad5.722 .
\]
For asymptotically weak coupling and large boxes the mesoscopic comparison of broad probes III has a vanishing upper bound. The constants here are explicit at finite b and work down to a three-site spatial period.

## 2. Local laws and curvature

Take k spatial plaquettes, all in plane 12 with starts spaced by 3,3,2 in the three coordinates, starting at zero. No other plaquette uses links from two distinct selected loops. No other plaquette uses two links of any one of them. The spacing includes the last step around each period.

The full symmetric transfer, up to a scalar, acts on ungauged spatial configurations as \(MKM\), with M the half spatial multiplier, \(K(X,Y)=\exp(b X\cdot Y)\) on the list of unit quaternions. Restrict it to gauge-invariant functions. Indeed the temporal gauge averaging gives the orthogonal gauge projection there and commutes with the operator. By strict positivity the full top vector \(\psi\) is simple, positive and invariant under gauge and electric center symmetries. Normalize its square to probability. Put \(W=M\psi,\ D=\langle W,KW\rangle\). The pair law with density \(W(X) K(X,Y) W(Y)/D\) has each marginal \(\psi^2\). The same one-slice law is obtained at the middle of three consecutive slices of the stationary process with these transitions. Condition there on the adjacent slices and on all unselected links of the middle slice.

The k loop laws are now independent. For one of them orient four variables \(u_i\) along the loop, using inversion as needed, put \(Q=u_1u_2u_3u_4,\ f=\operatorname{Re}Q\). Its density relative to four Haar probabilities is proportional to
\[
             \exp\left(b f+\sum_{i=1}^4 h_i\cdot u_i\right),\qquad |h_i|\le5b .
\]
Each edge is in three other spatial and two temporal faces. Let \(\rho\) be the induced density of Q with respect to Haar on the unit three-sphere. Then
\[
                           \nabla^2\log\rho\ge-H\,g_{S^3}.                       \tag{2}
\]
In the integral at \(\exp(t\xi)Q\), \(\xi\) unit imaginary, change the partial products \(q_i=u_1\cdots u_i\) to \(\exp(it\xi/4)q_i\), where i is an integer index. The partial products are independent Haar in the reference law. Each edge \(q_{i-1}^{-1}q_i\) travels on a geodesic at speed \(1/4\). The lower second derivative of the exponent is therefore \(-b-4\cdot5b/16\), and differentiation of the logarithm adds a nonnegative variance. This proves (2) in every direction.

Let \(J=\mathbb E(1-f^2),\ V=\operatorname{Var} f\) in this conditional law. We claim
\[
                 J>3/(H+5),\qquad J\le(2H+4)V,\qquad V\ge 1/U.               \tag{3}
\]
Integrating the trace in (2) gives \(\mathbb E|\nabla\log\rho|^2\le3H\). Integrate by parts using \(-\Delta f=3f\). Then \(3-4J\le\sqrt{3HJ(1-J)}\). To use this when \(J\le3/(H+5)\), square and note that \((3-4J)^2/(J(1-J))\) decreases up to \(3/4\), and exceeds \(3H\) at \(3/(H+5)\). This proves the first bound. For the symmetric generator \(B=\Delta+\nabla\log\rho\cdot\nabla\), the integrated Bochner identity and \(\nabla^2 f=-f g_{S^3}\) give
\[
            \mathbb E(Bf)^2\le 3(1-J)+(2+H)J\le(2H+4)J .
\]
Apply Cauchy to \(J=-\mathbb E[(f-\mathbb E f)Bf]\). This proves (3).

## 3. A polynomial estimate in the exponential kernel

Let \(g=g(f_1,\ldots,f_k)\) be a real multi-affine polynomial of total degree at most d. The trial \(g\psi\) is gauge invariant and electrically neutral. Write \(G=\mathbb E_{\psi^2}g^2\) and \(N=\langle gW,K(gW)\rangle/D\). Its Rayleigh ratio relative to the top is \(N/G\).

On the Euclidean coordinates of all links, extend g to a real polynomial P by using one of the following two extensions of each \(f_i\), the same choice for all i,
\[
  F_0(u)=\operatorname{Re}(u_1\cdots u_4),\qquad
  F_1(u)=F_0(u)\left(1-\tfrac12\sum_{a=1}^4(|u_a|^2-1)\right).
\]
Link reversal uses the linear quaternion conjugation. These extensions agree on the product of spheres. Set
\[
             {\cal A}(P,X)=\sum_{\alpha}\frac{b^{-|\alpha|}}{\alpha!}
                                                  |\partial^\alpha P(X)|^2 .
\]
We have
\[
                G^2\le N\,\mathbb E_{\psi^2}{\cal A}(P,X).                    \tag{4}
\]
Here is the kernel calculation. In the space of entire functions with kernel \(e^{b z\cdot\bar w}\) take \(k_X(z)=e^{b z\cdot X}\), \(\Phi=\int W(X)k_X\,dX\) and \(\Phi_g=\int g(X)W(X)k_X\,dX\). Then \(DG=\langle\Phi_g,P\Phi\rangle\), \(DN=\|\Phi_g\|^2\). Also
\[
 \langle P k_X,P k_Y\rangle
   =K(X,Y)\sum_{\alpha}\frac{b^{-|\alpha|}}{\alpha!}
                                      \partial^\alpha P(X)\partial^\alpha P(Y).
\]
This follows by differentiating the kernel with shifted arguments \(X+s/b,Y+t/b\) by \(P(\partial_s)P(\partial_t)\), using the mixed factor \(e^{s\cdot t/b}\). All integrations are over compact real points and the polynomial times each exponential vector has uniformly bounded norm there. Use \(2ab\le a^2+b^2\) on the derivatives and the two common marginals to bound \(\|P\Phi\|^2\) by \(D\,\mathbb E{\cal A}\), proving (4).

Put \(c_i={\cal A}(F,u^{(i)})-f_i^2\) for a selected loop. By exact polynomial multiplication, the coefficients of \(b^{-j}\), \(j=1,\ldots,6\), in \(c_i\) are
\[
\begin{array}{c|rrrrrr}
 F_0&4&24&64&64&0&0\\
 F_1&4(1-f_i^2)&16+32f_i^2&160&624&1152&768 .
\end{array}
\]
To verify, apply fixed orthogonal changes in the four edge coordinates taking their base points to 1. The product at the varied point then has real part \(\operatorname{Re}[(1+Y_1)\cdots(1+Y_4)Q]\), by inserting the original partial products. A simultaneous conjugation makes Q lie in a fixed complex plane. The two product components involved have zero mixed norm by a conjugation flipping that imaginary direction. Sum the squared coefficients of each component times the multi-index factorial, as in the code below. Thus (3) gives \(\mathbb E c_i\le C_a V_i\) on every conditional law when \(F=F_a\).

## 4. Counting the levels

Write \(\partial_S g\) for the derivative once in each of the formal variables indexed by S. By multi-affinity and disjoint edge supports,
\[
              {\cal A}(P,X)=\sum_{S\subseteq[1,k]}(\partial_Sg)^2
                                                         \prod_{i\in S} c_i .
\]
In particular \(\partial_S g\) is independent of the variables in S conditionally. For a fixed exterior expand \(g=\sum_{|B|\le d} a_B\prod_{i\in B}(f_i-\mathbb E f_i)\). These are orthogonal terms. Conditional expectation and the bound on \(c_i\) give
\[
 \mathbb E {\cal A}(P,X)
   \ \le\ \sum_B a_B^2\left(\prod_{i\in B}V_i\right)
                 \sum_{S\subseteq B} C_a^{|S|}
   \ \le\ (1+C_a)^d\mathbb E g^2 .
\]
Use the better of the two choices, then average over the exterior. By (4) every nonzero trial has \(N/G\ge R^{-d}\). The conditional variances are positive, so the dimension is the full sum in (1). The min-max principle proves the claim.

Finally \(C_0\) is convex in b by expansion in powers, and \(C_1\) decreases. Use \(C_0\) up to 12 and \(C_1\) from 12 onward. The following rational checks verify the table and constants.

Reproduce with `python3 shellglevels.py`.

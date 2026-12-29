# The square-root test V. An internal force formula, a closed hexagon, and coercivity from the first shell

Paper proof with arithmetic and numerical audits. Use unit quaternions and the real part of a Wilson plaquette as its normalized trace. The central test data P are restated in OneShell.md §4. The scalar amplitudes and all terms of the facet identity are defined below. No absorption on isolated cubes. This note gives a universal lower bound on the neighboring amplitudes, and an alternative expression for the **combined** remainder. The additional shell equations and their use on P's example are addressed separately.

## 1. Intrinsic forces

Let \(\Gamma\) be one elementary three-cube. Write \(g_p=|\operatorname{Im}P_p|\), \(t_p^2=2(1-\operatorname{Re}P_p)\) for its six plaquettes in unit quaternions. Define
\[
 A=\sum_{p\subset\Gamma}g_p^2,\quad H=\sum_{p\subset\Gamma}t_p^2,\qquad
 K_\Gamma=\sum_{e\subset\Gamma}\left|\sum_{\Gamma\supset p\ni e} p_e\right|^2 ,
\]
where \(p_e\) is the imaginary part computed starting along the oriented edge e. There are two summands inside each norm. The reversed edge gives a common orthogonal change and we count the edge just once. Define \(K_C\) by the same rule on an elementary four-cube C, with three summands in each of 32 squares. These are **internal forces**, not the full Wilson stationarity residual. With \(m\) an upper bound on \(g_p\) we have
\[
 \boxed{\quad K_\Gamma\ge(4-2m) A-\tfrac12 H^2 .\quad}                        \tag{1}
\]
No stationarity, smallness, or sign of the real parts needed in (1). There is also an exact formula in the notation of IV, \(B_C=\mathbf E_C|WG|^2,\ O_C=\sum_i O_{C,i}\):
\[
 \boxed{\quad Y_C= \mathcal R_C+\tfrac23 B_C
             =8u_C^2-\tfrac12 K_C+O_C-\tfrac13 B_C .\quad}                    \tag{2}
\]
In particular the coefficient of the Bianchi square has **changed sign** when using internal forces. The \(O_C\) must be kept. For \(c_p=\operatorname{Re}P_p\ge0,\ m\le .3195\), writing \(u_C^2=\frac14\sum_{p\subset C}g_p^2\), we get
\[
                K_\Gamma\ge3.038 A,\qquad K_C\ge8.304 u_C^2 .                  \tag{3}
\]

On \(\mathbb Z^4\) assume the full link equations on C, including the exterior plaquettes. Write \(M_C\) in **this note only** for the sum of \(g_p^2\) on the 96 mixed plaquettes between C and its eight neighboring parallel facets. Then
\[
              M_C\ge K_C/3\ge2.768u_C^2,\qquad
              \sum_{D\sim C}u_D^2\ge2.692u_C^2 .                              \tag{4}
\]
The second bound is stronger with the opposite tangential amplitudes included, see §4. Neither estimate follows just from the improved facet upper in P. Do not apply these estimates on period-two quotients with repeated incidences.

## 2. Three-cube calculation

Work on the eight vertices in \(\Gamma\) with the mean inner product. Let i run through its three directions in cyclic order. Use the signs \(\sigma_i\) of links pointing into the cube, \(S_i\) the involution moving along that edge with adjoint transport back. Take \(f_i=-\sigma_i V_{jk}\) cyclically, with \(V_{jk}=\sigma_j\sigma_k p_{jk}\) the imaginary face vector in the convention of IV. Thus up to the common orientation sign, \(f_i\) is the near face and \(h_i=S_i f_i\) the outward opposite face. We have \(S_j f_i=f_i\) for \(j\ne i\) because the same plaquette seen from the adjacent corner is inverted and transported. Set
\[
 b=\sum_i(f_i+h_i),\quad B=\|b\|^2,\quad
 O=\sum_i\|f_i+h_i\|^2,\quad
 \mathcal R=\sum_i\langle f_i,(1-S_i)b\rangle .
\]
These are exactly the triple terms of \(WG,B_C,O_C,\mathcal R_C\), prior to averaging between the two opposite three-cubes (for b the orientation is the chosen cyclic one). Define
\[
 c_{ij}=\langle f_i,f_j\rangle,\qquad
 d_{ij}=\langle h_i,h_j\rangle-c_{ij}.
\]
For \(i\ne j\) each mixed near-far pairing equals \(c_{ij}\). Therefore
\[
 K_\Gamma=4A-8\sum_{i<j} c_{ij},\qquad
 B-O=8\sum_{i<j}c_{ij}+2\sum_{i<j}d_{ij},\qquad
 \mathcal R=-2\sum_{i<j}d_{ij}.
\]
For the first identity the two faces incident to an edge are subtracted in the oriented convention, and each edge is seen at two vertices. For the last, pair \(\sum(f_i-h_i)\) against \(\sum(f_i+h_i)\). In particular
\[
                 K_\Gamma=4A+O-B-\mathcal R .                                 \tag{5}
\]
Moreover \(d_{ij}=\langle f_i,[S_i,S_j] f_j\rangle\) since \(S_i f_j=f_j,\ S_j f_i=f_i\). The two transports differ by the adjoint plaquette, whose displacement operator has norm \(2g_p\). Thus \(|\mathcal R|\le4m\sum_{i<j}\|f_i\|\|f_j\|\le2m A\), using \(\sum_i\|f_i\|^2=A/2\).

## 3. Bianchi as an area bound

At each corner, b up to a common sign is the sum of imaginary parts of six unit quaternions \(r_a\) with product 1 in a suitable order. In detail, let \(q_i\) be the oriented near plaquette in the local outgoing coordinates of that corner, and \(q_i'\) the similarly oriented far plaquette transported back along i. The order can be taken as
\[
             q_i,\ \overline{q_k'},\ q_j,\ \overline{q_i'},\ q_k,\ \overline{q_j'} .
\]
Their product is one by cancellation of the twelve links, equivalently \(q_i\overline{q_k'}q_j=q_j'\overline{q_k}q_i'\). This is the corner identity used in Half mesh III. The six edges joining successive partial products \(x_0=1,x_a=x_{a-1}r_a,x_6=x_0\) in \(\mathbb R^4\) have squared lengths summing to H. For any unit imaginary quaternion v,
\[
 \left|\sum_a\langle v,\operatorname{Im}r_a\rangle\right|
  =\left|\sum_a\langle x_{a-1}v,x_a\rangle\right|
  \le\frac{\sqrt3}{2}\sum_a |x_a-x_{a-1}|^2 .
\]
Indeed right multiplication by v is skew and isometric. In the periodic Fourier sum only the skew part of the one-step shift contributes. On the nonconstant modes its absolute multiplier divided by that of the difference energy is \(|\sin\theta|/(2-2\cos\theta)\le\sqrt3/2\) at \(\theta=2\pi j/6\). This proves \(B\le3H^2/4\). Since \(O\ge B/3\), (5) proves (1).

## 4. One surrounding layer

Sum (5) over the eight three-cubes of C. At each edge the three two-face force squares sum to the three-face force square plus the sum of the individual squared amplitudes. Thus
\[
 \sum_\Gamma K_\Gamma=K_C+16u_C^2,\qquad
 \sum_\Gamma A_\Gamma=8u_C^2,\qquad
 \sum_\Gamma (O_\Gamma-B_\Gamma-\mathcal R_\Gamma)
                   =2(O_C-B_C-\mathcal R_C).
\]
This proves (2). Under the sign and amplitude hypotheses \(H\le r A,\ r=1.02692\), and \(A\le6m^2\). Hence \(K_\Gamma\ge(4-2m-3r^2m^2)A\), giving (3).

At any internal link e of C denote the three interior contributions by \(p_i\) and their three exterior counterparts by \(q_i\). Stationarity at e says \(\sum q_i=-\sum p_i\). Each mixed face in (4) is used just once, giving \(M_C\ge K_C/3\) by Cauchy. With T the sum of squared amplitudes on the eight opposite parallel three-cubes of the neighbors, the exact formula is
\[
           4\sum_{D\sim C}u_D^2=8u_C^2+M_C+T .
\]
In particular the first-shell cost \(M_C\) tracks the internal force that occurs with a **minus** sign in (2). Replacing the negative force by \(-3 M_C/2\) in an upper bound would have the wrong direction.

There is a useful way to keep the information at every scale of the amplitudes. Write \(F_{C,e}=\sum_{p\subset C,p\ni e}p_e,\ \mathcal C_e\) the eight incident cubes. Each of the three neighbors \(C^i\) of C in \(\mathcal C_e\) changes exactly one term \(p_i\) to \(q_i\). On shell
\[
 \sum_i F_{C^i,e}=F_{C,e},\qquad
 \sum_i |F_{C^i,e}|^2+|F_{C,e}|^2=\sum_i|p_i-q_i|^2 .                          \tag{6}
\]
The first equality is an exact first harmonic, since on \(\mathcal C_e\) the function is the sum of three one-bit functions with zero total mean. Expansion gives the second. In particular for any positive cube weights and fixed e,
\[
 \sum_{D\in\mathcal C_e}\eta_D|F_{D,e}|^2
 \ \ge\ 2\min_{D\in\mathcal C_e}\tfrac{\eta_D+\eta_{D^{\rm opp}}}{2}
                   \sum_{i=1}^3 |p_i-q_i|^2 ,
\]
using opposite sign reversal and Parseval. Here \(D^{\rm opp}\) flips all three choices at that link. An exact formula uses the smallest eigenvalue of the three by three matrix
\(\frac18\sum_D\eta_D s_Ds_D^t\) in place of the minimum in the inequality (that is, the optimal constant for arbitrary three color differences). Here \(s_D\) is the three-sign vector. Its off-diagonal entries are mixed second differences of the weights. No first differences enter.

Thus P's remainder for arbitrary weights has the representation
\[
 \mathfrak D_\eta =
 2E(\sqrt u)-\mathcal L_\eta/16-\mathcal S_{\rm avg}
 +\sum_C\eta_C(8u_C^2+O_C-B_C/3)
 -\tfrac12\sum_e\sum_{D\in\mathcal C_e}\eta_D|F_{D,e}|^2-2cR .
\]
It is valid off shell before applying (6), under the same summability or finite-period convention as in IV. For the use of (6) require stationarity on the links under consideration. There is no claim here that (3) alone supplies the desired cancellation. At P's central cube the numbers are \(K_C=5.44852528,\ O_C=.22147361,\ B_C=.50923863,\ Y_C=1.53157377\). In particular \(Y_C/u_C^3\) still exceeds four.

## 5. Checks

The script facetconstants.py uses only rational arithmetic. The second script facetproof.py independently compares the force, Hodge and area expressions at both facets of each triple and on the full four-cube, on random configurations including rough links, then on the exact central ansatz in floating point. These audits are separate from the algebraic proof.

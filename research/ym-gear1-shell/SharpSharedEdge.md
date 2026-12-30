# The square-root test LIII. The sharp small-amplitude cost of the shared-edge problem on the full lattice is two pi squared

We compute the limiting nonzero action threshold of the length-and-edge conditions of LI. The lower bound applies to genuine stationary Wilson fields. It needs no topology, decay rate, regularity of a rescaled profile, or concentration hypothesis. The matching upper bound is for the **scalar relaxation**, not an existence claim for stationary links. The proof uses the same positive weight for all sixteen corners at a site. The angular cost from replacing the two sign-dependent squared lengths by their mean is paid with a vanishing fraction of the incident edge energy.

## 1. Statement and conventions

On \(\mathbb Z^4\) assign lengths \(0\le\ell_p\le m\) to unoriented geometric plaquettes. Use half-mesh points \(z=x+\sigma/4\), where \(x\in\mathbb Z^4,\ \sigma\in\{-1,1\}^4\), and \(\int=\sum_x\mathbf E_\sigma\). Use LI (4), (6), (7) and (8) with the lower costs l of its §2. In particular, an \(S_i\) edge changes the three transverse face centers by one unit and an \(F_i\) edge changes the three in-plane centers by one unit. We require on this same half mesh
\[
 \begin{gathered}
 g\ge l,\qquad D=\sum_i(g_i(z)+g_i(z-i)),\qquad
 2J_i=\delta_i H_i-g_i(z)+g_i(z-i),\\
 D-\sum_i\delta_i J_i\le C^+,\qquad |J|^2\le K H D,\qquad
 K=\tfrac23(1+m/2+m^2/8).                                                    \tag{1}
 \end{gathered}
\]
Here \(\delta_i u=u(z+i)-u(z-i)\) with step \(1/2\), \(H=\sum\ell_{jk}^2\) over the six inward faces, \(H_i=H-\sum_{j\ne i}\ell_{ij}^4/4\). The upper price is the sum, over the four triples with all six orders, of
\[
             (1+F_i)\left[y_i(y_j+S_j y_j)+S_k(\ell_i\ell_j\ell_k)\right],
 \qquad y_i=\ell_i^2/2,\quad\ell_i=\ell_{jk}.
\]
Write \(U_x^2=\mathbf E_\sigma H(z)\), \(N^2=\sum_x U_x^2=\sum_p\ell_p^2\), and take the infimum \(I(m)\) of \(N^2/2\) over \(0<N<\infty\) satisfying (1). Then
\[
                            \boxed{\lim_{m\downarrow0} I(m)=2\pi^2.}           \tag{2}
\]
This is unchanged if one imposes all the extra scalar face inequalities (9) of LII with weak sign. In particular any family of nonflat finite-action stationary Wilson fields with maximum chord tending to zero has \(\liminf S_{\rm def}\ge 2\pi^2\). The limiting action exceeds \(12\pi^2/11\) by a factor \(11/6\). Equation (2) does not assert that the same bound holds at a fixed nonzero cap.

## 2. A positive comparison function

Fix \(N_0<2\pi\). Work uniformly for \(N\le N_0\), writing \(o(1)\) for quantities tending uniformly to zero with m. Put
\[
     c=4/\sqrt6,\qquad \mathfrak s=3/(4\pi\sqrt6),\qquad
     c<k<1/(\mathfrak s N_0),\qquad 0<p<2,\qquad pk>2c .
\]
Such choices exist since \(2\pi c\mathfrak s=1\). Use \(L\) for the unit-step positive Laplacian and \(E(v)=\langle v,Lv\rangle\) for its energy. For all sufficiently small m, uniformly for \(0\le W\le U\),
\[
                      k\sum W_x v_x^2\le(1-\epsilon)E(v)                     \tag{3}
\]
with \(\epsilon>0\) independent of m.

Indeed let F be the multilinear interpolation of a finitely supported v, with vertex weights \(w_x(y)\). By Jensen, \(\int_{\mathbb R^4}|\nabla F|^2\le E(v)\). Use the sharp Euclidean Sobolev inequality \(\|F\|_4^2\le\mathfrak s\|\nabla F\|_2^2\) (Aubin–Talenti). We have
\[
 \int_{\mathbb R^4}\sum w_x(v_x-F)^2
        \le E(v)/6,\qquad
 \left\|\sum w_x W_x\right\|_2\le N .
\]
For the first bound use the variance inequality for the product of the four Bernoulli coordinates of the vertex. The conditional variance in a coordinate is \(t(1-t)\) times a squared edge difference, and the integral of the factor is \(1/6\). Each edge receives total transverse weight one. Thus the triangle inequality applied to \(v_x=F+(v_x-F)\) gives
\[
        \big(\sum W_x v_x^2\big)^{1/2}\le
        \big((\mathfrak s N)^{1/2}+(\sqrt6 m/6)^{1/2}\big)E(v)^{1/2}.
\]
This proves (3). The same interpolation, or finite dimensional norm equivalence on one cube, also gives the unsharp bound \(\|v\|_{\ell^4}\le C E(v)^{1/2}\). Both estimates extend to the energy completion.

For \(0<t<1\) use the **amplitude** cutoff \(W=U\,{\bf1}_{U\ge t}\), of finite support. Solve
\[
         L\Phi=k W\Phi,\qquad \Phi=1+v,\qquad v\in\dot H^1 .
\]
Coercivity gives the unique v by solving \((L-kW)v=kW\); testing by its negative part gives \(v\ge0\). Moreover
\[
      1\le\Phi_x\le 1+C\|W\|_{4/3}\le C' t^{-1/2} .                          \tag{4}
\]
Indeed \(\sum W^{4/3}\le t^{-2/3} N^2\). No uniform bound on the full Newtonian potential of U is needed.

Uniformly in t and in the field,
\[
             \rho=\sup_{x,\ y\sim x}|\Phi_y/\Phi_x-1|=o(1).                  \tag{5}
\]
Otherwise translate a failing pair to a fixed edge, divide by the first value and take a pointwise subsequential limit. Neighbor ratios are at most eight in either direction by positivity and \(L\Phi\ge0\). The limit is positive harmonic on the whole lattice and takes value one at zero, hence is constant. One elementary proof of the last fact maximizes a fixed oriented neighbor ratio in the compact set of normalized positive harmonic functions. At a maximizer the ratio is its positive weighted average at adjacent sites, so it is maximal everywhere by propagation. To get all directions at once, restrict to the compact set attaining this ratio everywhere and repeat for the other axes. This set is invariant under translations followed by normalization. The final function has constant ratios \(r_i\) on positive edges, hence \(\sum_i(r_i+r_i^{-1})=8\), forcing all of them to equal one. In particular the original maximum was one.

## 3. Use of the same edges

In (1), \(D\) is summable. Indeed (5) of LI bounds \(D/2\) by \(C^+-\sum_i L_{2,i}H_i/2\), an absolutely summable quantity. Here \(L_{2,i}=-\delta_i^2\) shifts by one full unit without changing the signs. Thus \(g,J\) are summable as well, by (1). All the following operations use bounded weights for fixed t.

Set \(\eta(z)=\Phi_x^{-p}\), \(a_i=-2\delta_i\eta\) and
\(\lambda=(m+\rho)^{1/2}\). For sufficiently small m, multiplying the divergence inequality in (1) by \(\eta\) gives
\[
 \int\eta C^+\ge
 \int\left[-\sum_i H_i L_{2,i}\eta
      -\frac{9K H}{4(1-2\lambda)\eta}\sum_i|\delta_i\eta|^2
      +\lambda\eta D\right].                                                \tag{6}
\]
To check the constants, in \(\int(\eta D+\sum_i\delta_i\eta\,J_i)\) use the exact edge identity for the part \(a_iJ_i\). Its first term is \(-\int\sum_i H_i L_{2,i}\eta\) by skew-adjointness. The edge correction has absolute value at most \(C_p\rho\int\eta D\), since each \(|a_i(z)|\le C_p\rho\eta(z)\). Pay it with \(\lambda\int\eta D\). Complete the square between \((1-2\lambda)\eta D\) and \(3\sum\delta_i\eta\,J_i\) using (1). This gives (6).

Let \(y=x\pm e_i\) and \(d_{xy}=\Phi_y/\Phi_x-1\). Since \(H_i=H+O(H^2)\) and \(H\le4U_x^2\), the first term of (6) is
\[
  \ge pk\sum_x\eta_x U_x^2 W_x+
  \left(\frac{p(p+1)}2-o(1)\right)
     \sum_x\eta_x U_x^2\sum_{y\sim x}d_{xy}^2
                          -o(1)\sum_x\eta_x U_x^3 .                         \tag{7}
\]
In fact \(-L\eta/\eta=\sum_{y\sim x}[(1+d_{xy})^{-p}-1]\) and \(-\sum d_{xy}=kW_x\). The price of replacing \(H_i\) by H is at most \(C_p\rho\sum\eta U^4\).

There is an important factor \(1/2\) in the second term. Precisely,
\[
 \int H\,\frac{\sum_i|\delta_i\eta|^2}{\eta}
 \le \left(\frac{p^2}2+o(1)\right)
       \sum_x\eta_x U_x^2\sum_{y\sim x} d_{xy}^2
        +o(\lambda)\int\eta D .                                             \tag{8}
\]
Here \(|\delta_i\eta|=|\eta_{x+\sigma_i e_i}-\eta_x|\). Pair \(z,F_i z\) at fixed x. For \(b(z)=\sqrt H\),
\[
 (b(z)-b(F_i z))^2\le C\, g_{\{z,F_i z\}},
\]
since only the three in-plane lengths change and their sine-length inverse is uniformly Lipschitz at small cap. For \(0<\lambda<1\),
\[
 H(z)\le (1+\lambda)\tfrac12(H(z)+H(F_i z))
                  + C\lambda^{-1} g_{\{z,F_i z\}} .
\]
Use \(b(z)\) equal to the pair mean plus half its difference and apply weighted Cauchy. The first term now averages the two possible squared weight increments **equally**. The second costs at most \(C_p\rho^2/\lambda=o(\lambda)\) times \(\int\eta D\). This proves (8).

Combining (6)–(8), the coefficient remaining in front of the sum with \(d_{xy}^2\) is
\[
             \frac{p(p+1)}2-\frac{9(2/3)}4\frac{p^2}2-o(1)
                         =\frac{p(2-p)}4-o(1)>0 .                           \tag{9}
\]
The shared lower costs in (8) are essential to this particular proof.

## 4. Price and removal of the cutoff

On moving each \(S_k\) or \(S_j\) in the integrated price, \(\eta\) changes by a relative \(O(\rho)\), and \(S_j y_i=y_i\) for \(i\ne j\) in a triple. The quartic terms cost \(O(\sum\eta U^4)\). At fixed x let \(q_{jk}=(\mathbf E_\sigma\ell_{jk}^2)^{1/2}\). Independence of the signs gives
\[
  \mathbf E_\sigma\ell_{jk}\ell_{ki}\ell_{ij}\le q_{jk}q_{ki}q_{ij}.
\]
For instance take the trace of the product of three two-by-two matrices of lengths divided by two, with the signs as row and column indices, and use Frobenius norms. For the symmetric zero-diagonal four-by-four matrix of q the trace of its cube is at most \(4 U_x^3/\sqrt6\). Indeed its four eigenvalues have sum zero and squared norm \(2U_x^2\); the maximum of their cubic sum has two distinct values by Lagrange multipliers, and the multiplicities \(1+3\) give the upper bound. The trace is six times the sum of triple products. Since the price has coefficient twelve per triple,
\[
                        \int\eta C^+\le(2c+o(1))\sum_x\eta_x U_x^3 .         \tag{10}
\]
It follows from (6)–(10), uniformly in t, that
\[
           (pk-2c-o(1))\sum_x\eta_x U_x^3
                     \le pk\sum_{U_x<t}\eta_x U_x^3\le pk\,t N_0^2 .
\]
For sufficiently small m the coefficient on the left is positive. At any point with \(U_x>0\), (4) bounds the left side from below by a fixed positive multiple of \(t^{p/2} U_x^3\). Let \(t\downarrow0\). This is impossible since \(p<2\). We have proved the lower bound in (2).

## 5. A matching scalar construction

Write \(s=|y|^2\). Fix \(2<q<5/2\) and take
\[
  f(y)=A(1+s)^{-q},\qquad A=q(1+3/(q-1))^{q-2}(1+q-2).
\]
There is a constant \(a_q>0\) with
\[
        8f^2+\Delta f-\frac{|\nabla f|^2}{2f}
                        \ \ge\ a_q\,f/(1+s).                               \tag{11}
\]
Indeed after multiplying by \((1+s)^2/f\) the expression on the left is
\(8A(1+s)^{2-q}-8q+2q(q-2)s\). The maximum of
\((1-(q-2)s/4)(1+s)^{q-2}\) on \(s\ge0\) occurs at \(3/(q-1)\). This proves strict positivity, and division by \(1+s\) leaves a positive limit at infinity.

Use lengths \(\ell_P=h^2 f(hP)\) at face centers P and cap \(m_h=A h^2\), with h small. On each **undirected** half edge e of midpoint w use
\[
 g_e=l_e+\frac{h^6}{8}\left(3|\nabla f(hw)|^2+
                             \mu\,\frac{f(hw)^2}{1+|hw|^2}\right),
                     \qquad 0<\mu<6a_q .                                    \tag{12}
\]
These same costs work at both endpoints. Here are the expansions, uniform even in the far tail. Evaluate the functions below at \(y=hz\), put \(R=(1+s)^{1/2}\), \(G=|\nabla f|^2\) and allow constants depending on q and \(\mu\).
\[
 \begin{aligned}
 H/h^4&=6 f^2+O(h f^2/R),&
 J/h^5&=6 f\nabla f+O(h f^2/R^2),\\
 D/h^6&=9G+\mu f^2/R^2+O(h f^2/R^3),\\
 (D-\sum_i\delta_i J_i)/h^6
       &=-6 f\Delta f+3G+\mu f^2/R^2+O(h f^2/R^3),\\
 C^+/h^6&=48 f^3+O(h f^2/R^3).
 \end{aligned}                                                               \tag{13}
\]
In detail, derivatives through order four are bounded by constants times \(f R^{-j}\). Each of the three changed faces on a half edge has displacement one, so each lower cost in direction i divided by \(h^6\) is \(3(\partial_i f)^2+O(h f^2/R^3)\). The sine correction is of relative derivative size \(O(h^4 f^2)\). For \(\delta_i H_i\) each of six lengths has endpoints one unit apart. The added term in J from g is \(O(h^6 f^2/R^2)\). To compute the divergence use LI (5) directly. The unit Laplacian term there contributes \(-3\Delta(f^2)\) after scaling, the sixteen outer and inner edge terms together contribute \(9G+\mu f^2/R^2\), with the indicated errors. Equivalently for \(g=l\) one can use the exact six-face identity of LII §1. The price estimate follows by finite shifts and \(f=O(R^{-4})\).

The margin in \(K H D-|J|^2\) divided by \(h^{10}\) is at least
\(4\mu f^4/R^2-O(h f^4/R^3)\), using just \(K\ge2/3\). The margin in the price inequality divided by \(h^6\) is at least
\((6a_q-\mu) f^2/R^2-O(h f^2/R^3)\) by (11). Thus (1) holds everywhere for small h. The individual inequalities of LII also hold, since their right minus left after scaling is \(8 f^3+f\Delta f+O(h f^2/R^3)\). Larger allowed caps only increase K.

Finally Riemann sums and the radial integral give
\[
      \lim_{h\to0}\tfrac12\sum_P\ell_P^2=3\int f^2
             =\frac{3\pi^2 A^2}{(2q-1)(2q-2)}\ \longrightarrow\ 2\pi^2
                             \quad(q\downarrow2).
\]
For each fixed cap one can take h arbitrarily small, then let q approach two. This proves (2) and sharpness even with the extra face tests.

## 6. Scope

The construction uses free nonnegative edge costs. Quaternion orientations, simultaneous attainment of the price, and link stationarity are additional restrictions. Conversely the lower bound needed only (1). The near-harmonic comparison (5) here is qualitative. In particular the proof does **not** show \(I(.324)>12\pi^2/11\), or improve the largest previously certified fixed cap. The main finite-amplitude losses in this argument are the changes of sign weights in (6) and (8), the prescribed K, and the shift of the price in (10). The strict powers \(p<2\) account both for the positive margin in (9) and for removal of the amplitude cutoff.

Run edgelimit.py with standard Python. It checks the leading coefficients of (13) and of the radial margin by rational second-order Taylor data with mixed terms on 96 half-mesh corners. The uniform error estimates and the lower bound are analytic arguments.

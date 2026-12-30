# The square-root test LXIV. A full-lattice stationary exclusion through chord .071 without topology

We transfer the site-star chord bound using four successive changes of the fourth-moment coefficient in the first refinement. One more certificate suffices for **all** subsequent refinements. This makes the final moment, rather than the initial one, available for use in the obstacle problem. We use the joint color bound of LXIII and the method and checker of LXII. No smooth interpolation of the gauge links, charge estimate, or chiral imbalance assumption is used.

## 1. Result and constants

For stationary Wilson SU(2) links on the full unit lattice \(\mathbb Z^4\), with one copy of each plaquette, we obtain
\[
 \boxed{\quad S_{\rm def}=\sum_p(1-\operatorname{Re}P_p)\le 12\pi^2/11,
              \qquad \sup_p |1-P_p|\le .071
               \quad\Longrightarrow\quad P_p=1\quad\text{for every p}.\quad}   \tag{1}
\]
Here \(\operatorname{Re}\) is the normalized trace and the cap is a **chord**, not a bound on the sine without control of the cosine. It allows a sine through .07095 on the positive branch. This improves the direct .05 cutoff of LIX. It does not settle the intermediate range through .3195. This is an infinite-lattice result. No version for a periodic torus is intended.

At site x let H be one quarter of the sum of the 24 incident squared chords. Then, with \(m=.071,\ M=\sqrt6 m\),
\[
 \sum H\le24\pi^2/11,\quad 0\le H\le M^2,\quad
 J(H)=\sum H^{3/2},\quad I(H)=\sum_{\{x,y\}}
                 \frac{(H_y-H_x)^2}{2(H_x+H_y)} ,
\]
using nearest neighbors once and \(0/0=0\). The two estimates in the proof are
\[
 \begin{array}{lll}
    J(H)>.39585 I(H)&\text{on every nonflat stationary candidate},\\
    J(H)\le M\frac{.375}{.1648}\,I(H),\qquad M\frac{.375}{.1648}<.39574
                    &\text{for all such scalar data}.
 \end{array}                                                                  \tag{2}
\]
The first uses (3) of LXIII at its original coefficient .069. For the excess \(m-.069\) use \(|V_{ik}\times V_{jk}|\le\ell_{ik}\ell_{jk}\) and the same \(1/2\) graph bound as there. Thus in the site inequality take
\[
       K_*=\left[\sqrt{\tfrac23(1+.1085+(m-.069)/2+7m^2/8)}
                                  +m^2/(2-m^2)\right]^2<.74697.
\]
Combine \(I\le K_*\sum D_x\) with \(\sum D_x\le(8/\sqrt6)(1+m/2)J\) as in LVII. The price \(\sqrt6/[8(1+m/2)K_*]\) exceeds .39585. A nonzero summable H has \(I>0\).

For the rest of the proof rescale the scalar density by \(M^{-2}\), still writing H, so that \(H\le1\). Put \(Q(H)=\sum H^2,\ \mu=3/8,\ T=\mu/.1648\). We prove \(J(H)\le T I(H)\). The continuous bound we need is
\[
    \int (u^3+\tfrac14 u^4)\le .0852\|u\|_2\int|\nabla u|^2
       \quad(0\le u\le1,\ u\in H^1(\mathbb R^4)).                               \tag{3}
\]
For (3) run the interval proof in LXII with arguments 250 and 85200. It passes with 10061 parameter boxes including parents, 1660438 segment steps, maximum depth 28. This is one additional certified row. We have \(.0852\sqrt{24\pi^2/11}/M<T\).

## 2. The tensor iteration

In one dimension use the binomial refinement
\[
        Y_j=2\sum_i p_8(j-2i)H_i,\qquad p_k(j)=2^{-k}\binom{k}{j}
\]
with zero off the range. For coefficients \(0\le c_0\le c_1\le o\), a row with parameters \((l,o,B)\) supplies
\[
 \frac{\lambda}{\mu}
   \left[J(H)+c_0Q(H)-\tfrac12(J(Y)+c_1 Q(Y))\right]
       \le I(H)-2 I(Y),\qquad c_1-c_0=\mu\lambda B .                            \tag{4}
\]
Use \(\lambda=l\) for the first four rows, and \(0<\lambda\le l\) in the last row. The ancillary coefficients of the certificate are in mixcascade.py.

| row | l | o | B | accumulated coefficient after use |
|---:|---:|---:|---:|---:|
| 1 | .1648 | .034 | .55 | .03399000 |
| 2 | .1648 | .074 | .6408 | .07359144 |
| 3 | .1648 | .122 | .766 | .12093024 |
| 4 | .1648 | .180 | .9555 | .17998014 |
| 5 | .0412 | .250 | .837 | limit .24894894 |

Start with \(c_0=0\) and refine each coordinate once in turn using the first four rows. Then do likewise at every new dyadic level, using row 5. For initial spacing h in the direction being refined, take \(\lambda=\mu h^2/T\). The sum of all values of \(\lambda\) beginning with the second level is \(4\cdot.0412\cdot4/3\), giving the stated limit. Each step weights the sums by current cell volume and each direction of I by the inverse square of its current spacing. Thus (4) says that \(J+cQ-TI\) cannot decrease, including the factor two on the new I. Indeed the other directional energies do not increase, by joint convexity of \((b-a)^2/(a+b)\) and the column sums of the mask. H stays between zero and one and its weighted mass is unchanged.

For initially finitely supported data the refined densities converge, after centering, to F synthesized with the tensor cardinal spline of order 8, by the binary-fraction construction in LIX §5. All supports stay bounded after centering. As there, \(\int|\nabla\sqrt F|^2\le\liminf I_{\rm refined}\). For detail, replace \(\sqrt H\) at each stage by \(\sqrt{H+\epsilon}-\sqrt\epsilon\) at fixed \(\epsilon>0\). Its squared differences are bounded by the corresponding edge costs for \(H+\epsilon\) times a factor tending uniformly to one, since neighboring differences converge uniformly to zero. Those edge costs are at most the original ones. Weak lower semicontinuity of the difference quotients and then \(\epsilon\downarrow0\) give the assertion. The I's are bounded by monotonicity and the mass and cap. The limit of \(J+cQ\) is at most \(\int(F^{3/2}+F^2/4)\). Apply (3) to \(\sqrt F\) and use \(\int F=\sum H\). This proves the scalar estimate. Pass to summable initial data by truncating, using domination of each edge cost by half the endpoint sum. Scaling back gives (2).


## 3. Directional estimate

Here are details to reproduce (4) independently. Write \(\phi(A,B)=(A^{3/2}+B^{3/2})/2-((A+B)/2)^{3/2}\). For a coarse edge with densities \(A_0,A_1\), let \(A_*=(A_0+A_1)/2,\ \Delta=A_1-A_0\) and put
\[
     \mathcal A=\{\phi(A_0,A_1)+6[\phi(A_0,A_*)+\phi(A_*,A_1)]\}/(2\mu).
\]
The mask inserts midpoints and then averages neighbors six times. The loss of J under the first operation is half the sum of \(\phi\). Each subsequent loss is bounded by half the sum of \(\phi\) immediately after inserting midpoints, since \(\phi\) is jointly convex by its Hessian (the reciprocal second derivative of the power is concave). This proves \(J-J'/2\le\mu\sum\mathcal A\), prime denoting the unweighted sum for Y. Repeating this with the square, whose edge loss function is \(\Delta^2/4\), gives \(Q-Q'/2\le\sum\Delta^2/2\). In particular it suffices to show
\[
   \lambda\sum_{\rm edges}(\mathcal A+\tfrac43 o\Delta^2)
      \le I-2 I'+ B\lambda^2 Q.                                              \tag{5}
\]
Indeed subtracting \((\lambda/\mu)(c_1-c_0)Q\) on both sides after using the losses with coefficient \(c_1\) gives (4).

Use \(R_j=2(Y_{j+1}-Y_j)/(Y_{j+1}+Y_j)\). The identity in LIX §3 follows by collecting the coefficients of H in
\(2I'=\sum_j[R_j(Y_{j+1}-Y_j)-R_j^2(Y_j+Y_{j+1})/4]\).
These coefficients are \(G_{i-1}-G_i-W_i\), where
\[
       G_i=\sum_j p_7(j-2i-1)R_j,\qquad W_i=\sum_j p_9(j-2i+1)R_j^2 .
\]
Let \(X,y,z,w\) be expectations of \(R_{2i-1+K}\) times the product of respectively the first zero, one, two and three signs, K the number of plus signs of nine independent fair signs. Then \(W_i\ge X^2+9 y^2+36z^2+84w^2\) by orthogonality. Put \(d=X+z,\ a=d+2y=G_i,\ b=d-2y=G_{i-1}\). Conditioning on two plus signs gives a, on two minus signs b. For the fixed constant \(c=.06\), write
\[
   f=(y+w)/2+z+ca^2,\qquad g=(y+w)/2-z+cb^2 .
\]
Twice the first two terms in each are the corresponding conditional expectations with one extra sign factor. Thus f on the right edge equals g at the next site on the same edge. Write \(\tau_i=f,\ r_i=G_i(1-\tau_i),\ s_i=\Delta/(A_0+A_1)\) there. Completing the square,
\[
 \begin{split}
 I-2I'&\ge\sum_i H_i D_i + \sum_{\rm edges}\tfrac12(A_0+A_1)(s_i-r_i)^2,\\
 D_i&=7 y^2+37 z^2+84 w^2+2yw+c(a^3-b^3)+a^2 f+b^2 g-(a^2 f^2+b^2 g^2)/2 .
 \end{split}                                                                 \tag{6}
\]
In fact before applying the orthogonality bound the site term is \(W_i+af-bg-(r_i^2+r_{i-1}^2)/2\).

Use \(L(u,G,t)=-\alpha(u)G-\beta(u)G^3-k(u)G^2+h(u)G^4+pG^2t+qG^2t^2\) with \((\alpha,\beta,k,h)(u)=L_0+uL_1\); the columns of the checker are \(l,o,c,p,q,B,L_0,L_1\). The two verified inequalities are
\[
\begin{split}
 \mathcal A+\tfrac43 o\Delta^2&\le
  A_0^{3/2}L(\sqrt{A_0},G,\tau)+A_1^{3/2}L(\sqrt{A_1},-G,\tau)
  +\tfrac{A_0+A_1}{2l}(s-G(1-\tau))^2,                                        \tag{7}\\
 D-x[L(u,a,f)+L(u,-b,g)]+Bx^2&\ge0 .                                         \tag{8}
\end{split}
\]
Here (7) holds for endpoint densities between zero and one, \(|G|\le2,\ \tau\in\mathbb R\); (8) for \(x=\lambda u,\ 0\le u\le1,\ |d|+2|y|\le2,\ z,w\in\mathbb R\), with the row's allowed \(\lambda\). Apply (7) with the actual edge data and multiply by \(\lambda\le l\). At each site (8) with \(u=\sqrt{H_i}\) bounds the resulting two L terms by \(H_iD_i+B\lambda^2H_i^2\). Now (6) gives (5).

## 4. Integer certificate

For (7) exchange endpoints and negate G if necessary, so \(0\le A_0\le A_1=u^2\) (the all-zero case is immediate). Parameterize
\[
 \sqrt{A_0}=uX/Y,\quad X=1-2t-t^2,\ Y=1+2t-t^2,\ S=1+t^2,\quad
 0\le t\le\sqrt2-1,\qquad s=4t(1-t^2)/S^2 .
\]
Divide (7) by \(u^3\). With \(N=X^3+Y^3\), the term \(2\mu\mathcal A/u^3\) equals
\[
    (S/Y)^3\left[7 N/(2 S^3)+5-6((1+s/2)^{3/2}+(1-s/2)^{3/2})\right].
\]
Truncating the sum of the two binomials at degree eight gives an upper bound for the entire expression, by positivity of all omitted even coefficients in that sum. Put \(D_1=S^2Y,\ D_2=l u N\). Minimize the terms involving \(p,q\) and the residual square over the free variable \(G\tau\), relaxing it also for \(G=0\). This gives
\[
  \frac{N}{Y^3}
   \frac{D_1[q(s-G)^2-pG(s-G)]-D_2p^2 G^2/4}{D_1+qD_2}.
\]
Multiply the resulting lower bound on right minus left by \(Y^4 S^{13}(D_1+qD_2)\). For this polynomial alone enlarge the interval of t to \([0,.414214]\). Treat both signs of G, split by which of \(t/.414214,\ |G|/2\) is larger, express the smaller as a fraction of the larger and divide by the square of the larger. Every exponent is checked to remain nonnegative. At their common zero the original polynomial vanishes.

For (8), fixed x leaves only affine dependence on u. The first four rows use \(u=x/l\); for row 5 also check \(u=1\), covering \(x/l\le u\le1\). Write the polynomial as \(F+rz+s'w+A'z^2+2Czw+D'w^2\). Its quadratic part is positive definite since the loss from the diagonal \(37,84\) is at most \(8(1/2+l q)(5/4)<37\) times \(z^2+w^2\). It suffices to check \(4(A'D'-C^2)F-D'r^2-A'(s')^2+2Crs'\ge0\). This is even in d. Substitute \(y=\pm v,\ d^2=4(1-v)^2t,\ x=l w_0\), and divide out the square of the largest of \(t,v,w_0\) in the corresponding three charts. The origin again contributes zero.

All 56 chart polynomials pass using 2849 terminal boxes in total. The helper bernscore.py from LIX clears denominators, changes power coefficients to Bernstein coefficients and uses midpoint de Casteljau subdivision with integer rescaling on any unresolved box. Acceptance requires all coefficients nonnegative on every leaf. No search or optimizer enters the proof.

For reproduction put mixcascade.py next to bernscore.py (LIX). Run python3 mixcascade.py and, separately, compile capode.cpp of LXII with g++ -O3 -std=c++17 and run it with arguments 250 85200. The input to the angular step uses starangle.py of LXIII. These checks certify the indicated inequalities only. In particular they do not supply an infinite-volume Gibbs gap.

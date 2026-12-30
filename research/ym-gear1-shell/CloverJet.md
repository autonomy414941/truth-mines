# The square-root test LXI. A sharp four-fifths estimate on the chiral clover and a three-quarters estimate after summing the next shell

Use the sign conventions of LX. We estimate radial derivatives of the two **clover** chiralities. These fields are obtained by averaging the oriented sines in the vertex frame before taking either norm. This is a different scalar from the corner norms on the half mesh. At a single site the factor \(4/5\) is forced even at arbitrarily small curvature, with arbitrarily many neighboring layers of stationary links. The summed comparison replaces it by \(3/4\) with a signed commutator cost. In particular we do not assume that cost vanishes on SU(2).

## 1. Data and estimates

Identify the axes with \(0,1,2,3\). For site data X let \(T_i\) translate one positive step with adjoint transport, and set
\[
 C_i=(T_i-T_i^{-1})/2,\qquad Q_i=1-(T_i+T_i^{-1})/2,\qquad
 e_i(X)=|C_i X|^2+|Q_i X|^2
       =\tfrac12\sum_{r=\pm1}|T_i^r X-X|^2.
\]
All such operators preserve the **labels** of the signs. Use the stationary expansion
\[
 V_{ij}=A_{ij}+\sigma_i u_{ij}-\sigma_j u_{ji}+\sigma_i\sigma_j f_{ij},
 \qquad \sum_{i\ne j}u_{ij}=\sum_{i\ne j}f_{ij}=0 .
\]
Let \(b\) be the Bianchi residual in LX (1), \(B_j\) the **squared** sign-mean norm of its sign-degree j part. Write \(A_s=P_s A,\ P_s=(1+s*)/2,\ H_s=|A_s|^2,\ n_s=A_s/|A_s|\) with value zero at a zero. The pointwise energies are
\[
 \begin{split}
 R&=\tfrac12\sum_{s,i,r=\pm1}\langle n_s,T_i^r A_s-A_s\rangle^2,
 &D&=\sum_i\mathbf E_\sigma e_i(V),\\
 D_f&=\sum_{i<j,k}e_k(f_{ij}),\qquad
 Z_p=\sum_{i\ne j}e_j(u_{ij}),\qquad
 L_c=\sum_{i\ne j}|C_i u_{ij}|^2,\qquad D_*=D-D_f-Z_p .
 \end{split}
\]
Here the r and s sums use both signs and i runs through all four axes. D is the symmetric site energy, equal to the positive terms in LX (4). At every site
\[
                 \boxed{ R\le \tfrac45 D_*+\tfrac25(B_0+B_1)-\tfrac35 L_c.}    \tag{1}
\]

For the summed estimate take a periodic lattice or finite action on the full lattice. Inner products in the next display include the spatial sum, and primes indicate that the three indices are distinct and ordered:
\[
 \begin{split}
 \mathcal R&=\sum_{i,j,k}'\langle u_{ij},[Q_i,Q_k]u_{kj}\rangle,\\
 \mathcal S&=\tfrac12\sum_{i,j,k}'\|Q_k u_{ij}-Q_i u_{kj}\|^2 .
 \end{split}
\]
Then for \(3/4\le a\le4/5,\ c=a(1-a)/(3a-2)\),
\[
 \boxed{\quad \sum R\le
  \sum\left[aD_*+c(B_0+B_1)-(2a-1)L_c\right]+(2c-a)(\mathcal R-\mathcal S).\quad}   \tag{2}
\]
At \(a=3/4\), \(c=3/4\). For a uniform sine cap m,
\[
         \mathcal R\le 4m\sum_{x,i\ne j}|u_{ij}|^2
                      \le m\sum_x I_x
\]
where \(I_x\) is the in-plane energy in LX. Indeed \(\|[Q_i,Q_k]\|\le 2m\) by expanding the four commutators of shifts. Each is a unitary shift times the difference of a plaquette rotation and the identity, of norm at most \(2m\). Count the two possible k's. The estimate with \(\mathcal R-\mathcal S\) can be better.

For the application to scalar tests, each \(\sum R\) bounds from above \(\sum_s I(H_s)\) in the notation of LIX. On an edge,
\[
 H_s(y)-H_s(x)
   =\langle A_s(x),T_{xy} A_s(y)-A_s(x)\rangle
       -\langle A_s(y),T_{yx} A_s(x)-A_s(y)\rangle .
\]
Divide the square by \(2(H_s(x)+H_s(y))\) and use Cauchy. The pointwise estimate also works under an arbitrary nonnegative site weight with the corresponding reciprocal weights in the edge denominator. We have not replaced the cubic reaction of V by the one for A.

## 2. Derivative and sign decompositions

On each ij face \(S_i V_{ij}=V_{ij}\) implies
\[
                    C_i A_{ij}=2u_{ij}-Q_i u_{ij},\qquad
                    Q_i A_{ij}=-C_i u_{ij}.                                   \tag{3}
\]
Indeed \(T_i(A_{ij}-u_{ij})=A_{ij}+u_{ij}\) after averaging the j sign. Use also the backward translate. Write
\[
 \begin{gathered}
 J_0=\sum_{i<j,k}|C_k A_{ij}|^2,\qquad
 S=\sum_{i,j,k}'|Q_i A_{jk}|^2/2,\qquad
 \nu=\sum_{i\ne j}|Q_i u_{ij}|^2,\\
 Z_c=\sum_{i,j,k}'|C_k u_{ij}|^2,\qquad
 Z_n=\sum_{i,j,k}'|Q_k u_{ij}|^2,\qquad
 K=\sum_j|\sum_{i\ne j} C_i A_{ij}|^2 .
 \end{gathered}
\]
By sign orthogonality and (3),
\[
 D_*=J_0+S+2L_c+\nu+Z_c+Z_n,\qquad
 K=\sum_j|\sum_{i\ne j} Q_i u_{ij}|^2\le3\nu,\qquad Z_n\ge\nu/2 .                \tag{4}
\]
For the last inequality apply \(Q_i\) to the vanishing j-column sum. The other two entries must sum to \(-Q_i u_{ij}\).

For the exterior operator \(W G=\sum e_i\wedge G_i\) on jets use \(G_i=C_i A\). Then
\[
 B_0=|WG|^2,\qquad
 B_1=\tfrac12\sum_{i,j,k}'|-Q_i A_{jk}+C_k u_{ij}-C_j u_{ik}|^2,
                     \qquad \sqrt S\le\sqrt{B_1}+\sqrt{2 Z_c}.                 \tag{5}
\]
Indeed in each transverse direction \(\sigma_i(S_i-1)V_{jk}=C_i V_{jk}-\sigma_i Q_i V_{jk}\) since the face does not depend on the i sign. Read the first two degrees. In particular with c as above
\[
                  (1-a) S\le c B_1 + a Z_c                                    \tag{6}
\]
by Cauchy and \((1-a)(1/c+2/a)=1\).

## 3. Radial projection and a spatial commutator

For the centered part of R use
\[
 R_0=\sum_{i,s}\langle n_s,C_i A\rangle^2
                         \le a J_0+c(B_0+K).                                   \tag{7}
\]
For completeness let \(P\) be the projection of two-form jets onto the simultaneous kernel of exterior multiplication W and contraction \(K_0\). Their adjoint images are orthogonal and both products with their adjoints are three times the identity, so \(1-P=(W^* W+K_0^* K_0)/3\). This projection commutes with the Hodge star on the form indices, which interchanges the two images. A radial test jet \(\sum_s v_s\otimes n_s\) has squared P norm at most \(2\sum|v_s|^2/3\) and complementary norm at most \(\sum|v_s|^2/3\) by the contraction-wedge identity on each simple tensor and orthogonality between the star sectors. Thus (7) follows from weighted Cauchy and \(2/(3a)+1/(3(a+3c))=1\).

The even part \(R-R_0\) is at most \(S+L_c\), by (3) and orthogonality. Add (7), insert (4) and (6) and obtain
\[
 R\le aD_*+c(B_0+B_1)-(2a-1)L_c + cK-a(\nu+Z_n) .                            \tag{8}
\]
At \(a=4/5\) the last two terms sum to at most zero by (4). This proves (1). For the next improvement the **same fields at neighboring sites** are needed. Since \(Q_i\) is self-adjoint,
\[
                \sum K=\sum(\nu+Z_n)+\mathcal R-\mathcal S .                   \tag{9}
\]
Expand the cross terms in the square in (4). In \(\langle u_{ij},Q_i Q_k u_{kj}\rangle\) exchange the two operators, accounting for the commutator. Pair the remaining \(\langle Q_k u_{ij},Q_i u_{kj}\rangle\) by the difference of squares. Since \(0\le2c-a\le c\) in the specified interval, use (9) for coefficient \(2c-a\) of K and \(K\le2(\nu+Z_n)\) for the rest. This proves (2).

## 4. Sharpness of the pointwise coefficient, with arbitrary stationary neighborhoods

Use three integer coordinates \(x=(x_0,x_1,x_2)\), write \(r=(1,-1/4,-1/4)\), \(u=(5/12,-5/24,-5/24)\), and take
\[
 h(x)=x_0+\sum_{i=0}^2 u_i x_i^2
       +\frac1{36}\sum_{i=0}^2(x_i^4-x_i^2)
       -\frac1{12}\sum_{i<j}x_i^2 x_j^2 .
\]
This is lattice harmonic. The positive-neighbor second difference of \(x_i^4-x_i^2\) is \(12x_i^2\), which cancels the corresponding terms from the two mixed products. The quadratic coefficients sum to zero. At the linearized level take only the 3-direction potential h, independent of the fourth coordinate, in one fixed color. The only nonzero planes are
\[
 V_{i3}(x,\sigma)=\sigma_i(h(x+\sigma_i e_i)-h(x)).
\]
The force vanishes by harmonicity and \(b=0\) by commuting differences. At the origin the clover components are \((1,0,0)\). Their increments to \(\pm e_j\) are \(\pm r_j e_j\) in the three-component notation. The sign-odd components \(u_{i3}\) have increments \(1/6\) for \(i=j\) and \(-1/12\) otherwise in either direction. Hence
\[
 R=1,\qquad D=|r|^2+3[(1/6)^2+2(1/12)^2]=5/4,\qquad D_f=Z_p=L_c=0 .
\]
In particular equality holds in (1).

For actual links on any fixed finite neighborhood take a larger three-dimensional box with boundary values \(\epsilon h\) and solve
\[
             \sum_{y\sim x}\sin(H(y)-H(x))=0
\]
in its interior. The derivative at zero in the unknowns is the invertible Dirichlet difference Laplacian up to sign. The implicit function theorem and oddness give \(H=\epsilon h+O(\epsilon^3)\). Put the link \(\exp(H\,\mathbf i)\) in direction 3, with fixed imaginary unit \(\mathbf i\), and identity on the other three directions. Use the same field at every fourth-coordinate level. The 3-link force is the equation displayed above and the transverse forces cancel between adjacent levels. Thus the links are stationary throughout the prescribed neighborhood. For each fixed box they can be restricted to a larger finite four-dimensional block and extended by identity, with total action tending to zero, at the cost of losing stationarity outside. The centered \(R,D\) scale as \(\epsilon^2(1,5/4)+O(\epsilon^4)\) and \(B_0+B_1=O(\epsilon^6)\). Consequently no pointwise replacement of \(4/5\) by a smaller fixed coefficient with a bounded multiple of \(B_0+B_1\), or of all B, is valid, even under arbitrarily many fixed neighboring force equations. This does not contradict the summed bound or provide a global nonflat stationary field.

Run cloverjet.py with standard Python. The quadratic and quartic coefficients of the sharp example are tested in fractions. Two additional linear face arrays are generated as boundaries of transported three-cell data on tori with noncommuting transports. The three-cell data are supported on triples flat in their own axes. These are fixtures for the hypotheses of sharing and vanishing contraction, not claimed to be Wilson plaquettes. The first fixture gives \(\mathcal R=311/4\), so the commutator is tested nontrivially.

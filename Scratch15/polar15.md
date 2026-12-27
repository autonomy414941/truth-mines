# A Fourier residue supported on the elliptic curve, in every embedding degree

w-4b26, 2026-12-27. Continuation of yun-hyperplane-masses.md and yun-marked-section.md. The residue here is first taken on individual rational directions, or in an absolutely convergent sum with an **independent** height variable. This distinction matters for the unsplit leading coefficient.

Let C be a genus-one curve over $\mathbb Q$ with a line bundle L over $\mathbb Q$ of degree $d=m+1\ge3$. Embed it by the complete system in $\mathbf P(V^\vee)$, $V=H^0(C,L)$. Fix good integral bases outside S (enlarge S as necessary). In particular take $p>d+1$ outside S. Write $q=1/p$, $Y=p^{-t}$, $X=p^{-u}$, $D_d=\prod_{j=1}^d(1-Y^j)$. Put $G_y=D_dJ_y(Y)$ for the ideal series of the section. For a primitive dual direction x let
$$
H_p(x;t,u)=\frac{\mathbb E_{\rm prim} G_y X^{v_p(xy)}}
                  {\mathbb E_{\rm prim}G_y\ \mathbb E_{\rm prim}X^{v_p(xy)}}.
$$
The last denominator factor is $(1-q)(1-q^dX)/((1-qX)(1-q^d))$. This is the angular part of the Fourier transform relative to the constant section: extending a test on primitive directions homogeneously of degree $-d-u$, radial Mellin integration against an additive character contributes a common scalar times $|xy|^u$. This can also be seen on finite congruence tests first. At S and infinity any bounded angular tests of nonzero integral may be used in place of G, with unit norm representatives at infinity. These include fixed positive-mass compact split cutoffs divided by the Jacobian in the mass calculation. The corresponding H tend uniformly to 1 at zero by the elementary strip of integration for a linear form.

## Discriminating rational directions

Let $\Psi(x;t,u)=\prod_v H_v(x;t,u)$. From small positive t and u it continues meromorphically to a neighborhood of zero. For rational $x\in C$,
$$
\Psi(x;t,u)=U_x(t,u)\prod_{j=1}^m\frac{\zeta(1+jt+u)}{\zeta(1+jt)},\qquad
U_x(0,0)=1. \tag{1}
$$
The holomorphic remainder tends to 1 uniformly in these x. For rational x off the curve the product is regular, with the following qualifications.

* For $d=4$ the centers of degree-two projection to a conic have (1) with the indices $\{2,4\}$ instead of $\{1,\ldots,m\}$.
* For $d=3$ centers of geometrically cyclic projection have a ratio with index 3 and the Dirichlet $L$ for the quadratic character of $-3$ in place of zeta, hence are regular near the origin.

Both exceptional sets are finite. The statement at $u=-kt$, $1\le k\le m$, has an additional exact feature: above C all the good-prime factors H are independent of x there, by (2) of yun-marked-section.md. Over the good local field one may use x as origin.

For $t>0$ small set
$$
R_k(t,z)=\sum_{x\in\mathbf P(V^\vee)(\mathbb Q)}
 h(x)^{-z}\operatorname {Res}_{u=-kt}\Psi(x;t,u),
$$
where h is the multiplicative projective height. This is also the residue of the sum for $\Re z>d$. The residue series itself converges for $\Re z>0$. For positive rank r, T the torsion order of the Jacobian E, and regulator in the twice-canonical convention,
$$
\lim_{t\downarrow0}t^{r/2-1}R_k(t,kt)=
\mathbf1_{\{C(\mathbb Q)\ne\emptyset\}}\,
(-1)^{k-1}k\binom{m}{k}\frac{T}{\sqrt{\mathrm{Reg}}}
\left(\frac{2\pi}{kd}\right)^{r/2}. \tag{2}
$$
Indeed the zeta residue divided by t tends to $m!/\prod_{j\ne k}(j-k)$, and the conic exceptions contribute only $O(t)$. When C has a rational origin, $\log h(x)=d\hat h(x)+O(1+\sqrt{\hat h(x)})$ by the height machine and the height pairing (L need not be symmetric). The lattice Gaussian integral gives (2), e.g. by bounding the error by $\epsilon\hat h+O_\epsilon(1)$ and then letting $\epsilon$ decrease. A nontrivial locally soluble torsor has zero main term even though its first mass in yun-hyperplane-masses.md is unchanged.

## Local analytic justification

Here are details avoiding a uniform pointwise estimate on orbital integrals. For a fixed reduction $\bar y=\sum_Q e_Q Q$ with closed point degrees $f_Q$ set
$$
W_{\bar y}(Y)=D_d/\prod_Q D_{e_Q}(Y^{f_Q}).
$$
This is a polynomial of bounded degree: for each cyclotomic divisor of order a, the multiplicity in the denominator is at most $\sum_Q\lfloor f_Q e_Q/a\rfloor\le\lfloor d/a\rfloor$. Conditional on $\bar y$, the mean of G is W. More generally, at level j the conditional integral of G times any congruence test is W times a finite mixture as follows.

One may sample unrestricted lifts in the symmetric power first and project them to the required Abel fiber by translating all points by the unique element of the first reduction kernel whose d-fold multiple corrects the sum. Indeed the action gives integral analytic product coordinates on these discs, with unit Jacobian since p does not divide d. Translation preserves the section order. Before projection, separate the clusters over the residue points. A cluster at Q is a Haar monic polynomial reducing to $T^e$ over the unramified extension of degree f, in a smooth local parameter, with $(e,f)=(e_Q,f_Q)$. This follows from the elementary symmetric coordinates on the formal disc, and descent from the disjoint conjugate discs. Its ideal weight uses $Y^f$ because colength is measured over $\mathbb Z_p$.

Use the triangular construction of yun-marked-section.md (1). With $F_0=1$, the recursion can be written
$$
F_k=T F_{k-1}+\sum_{i=0}^{k-1}
 p^{b_{i+1}+\cdots+b_{k-1}}u_{ki}F_i \quad (1\le k\le e).
$$
Before imposing the reduction, the entries are independent Haar, the gaps $b_i$ independent geometric with parameters $Y^{fi}$, after removing the factors in $D_e(Y^f)$. For **every** gap sequence the probability of reduction to $T^e$ is $q^{fe}$. To see this, break after every positive gap and at the end. Within a block the intermediate monic polynomials can be chosen arbitrarily in the previous ideal because a zero gap leaves that ideal unchanged. At the block end the reduction is the previous block-end reduction times a fresh uniform monic polynomial of the block length. The final reduction equals $T^e$ exactly when each block factor is a pure power. Thus the gaps keep their laws. We may now sample every u with zero exponent of p uniformly in $p\mathcal O_f$, the others in $\mathcal O_f$. Indeed this makes each intermediate polynomial a pure power modulo p, and at a block end it imposes just the required condition on the independent coordinates of the Haar coset. The intermediate choices do not bias that final conditional law.

For a level-j test replace each $b_i$ by $\min(b_i,j)$. This makes the weights polynomial, using weight $(1-Y^{fi})Y^{fi b}$ at $b<j$ and $Y^{fij}$ at j. Thus the conditional integral is polynomial, also for complex Y. Uniformly on $|Y|\le p^\epsilon$ the sum of the absolute weights including W is at most
$$
C_d(1+j)^d p^{C_d\epsilon(1+j)} .
$$

For the test $v_p(xy)\ge j$ the probability in **each** summand of the mixture is bounded by $\min(1,d p^{1-j/d})$. Indeed fix all the entries except the independent diagonal entries $u_{k,k-1}\in p\mathcal O_f$. In the power series in these variables the polynomial reductions of the clusters are exactly the characteristic polynomials with those diagonal entries (up to sign), since the other contributions vanish modulo p. Use a local affine section for y. If $\bar x\bar y=0$, the function $xy$ after projection has nonzero linear term in symmetric coordinates modulo p, since the projection is smooth and the hyperplane is smooth on the fiber. Passing to ordered roots, the first nonzero homogeneous term has degree at most d: in each cluster the elementary symmetric coordinates have weights $1,\ldots,e$ and are algebraically independent. This can be checked after extending the residue field to separate all conjugates, with the unramified coordinate splitting an invertible linear change. As $p>d$, some integral primitive direction in the diagonal entries gives a unit coefficient of degree $l\le d$. After fixing the other directions in the p-disc, this coefficient remains a unit. Rescaling this one coordinate by p, the resulting restricted power series has Gauss norm at least $p^{-l}$, attained last at an index $\le l$. By one-variable Weierstrass preparation, the small-value set lies in at most l balls of radius $p^{1-j/l}$ when $j>l$ (or is empty). This proves the bound. If $\bar x\bar y\ne0$ the test is zero.

Consequently for sufficiently small fixed $\epsilon>0$, all terms with $j\ge2$ in
$$
\mathbb E_{\rm prim}G_y X^{v_p(xy)}
=\mathbb E_{\rm prim}G_y+(X-1)\sum_{j\ge1}X^{j-1}
\mathbb E_{\rm prim}G_y\mathbf1_{p^j\mid xy}
$$
together are $O_d(p^{-7/4})$ on $|X|,|Y|\le p^\epsilon$. For example, take $j\ge 10d$ first using the preceding geometric bound and then shrink $\epsilon$ for the remaining finite set of j. At each fixed $2\le j<10d$, the squarefree reductions give $O_d(p^{-j+O_d(\epsilon)})$ by ordinary uniform lifting (the order there is étale), and nonsquarefree reductions in $\bar x\bar y=0$ have proportion $O_d(p^{-2})$ among all y. Indeed the discriminant is the irreducible dual variety of the embedded curve, not a hyperplane, of bounded degree. For example its generic member has one ordinary tangency, and the tangent space of the dual recovers that point. This argument also proves normal convergence and the asserted continuation of each local integral. Its initial agreement can be taken on $0<X,Y<1$ by the positive mixture. The mean denominator is $1+O_d(p^{-1/2+O_d(\epsilon)})$ by the unmarked recurrence.

## The remaining first layer

For a squarefree reduction with Frobenius permutation g one has
$$ W_{\bar y}(Y)=D_d/\det(1-Yg) $$
on the permutation representation. Average this over the pencil or higher-dimensional system $\bar x\bar y=0$. Geometric monodromy gives the following main terms with coefficientwise error $O_d(p^{-1/2})$:
$$
\begin{array}{c|c|c}
\bar x &\text{group or arithmetic coset}& \text{mean}\\ \hline
\text{ordinary off-curve}& S_d & 1\\
\text{on the curve}& S_{d-1} & 1+Y+\cdots+Y^{d-1}\\
\text{quartic conic center}& S_2\wr S_2 &1+Y^2+Y^4\\
\text{cyclic cubic center}& A_3\text{ or its odd coset} &1+(\frac{-3}p)Y^3 .
\end{array}
$$
For the full symmetric groups the means follow from the Hilbert series of symmetric polynomials, or the cycle index. The small groups can be enumerated. The square-root errors follow from Lang–Weil applied to twists of the ordered root cover on the distinct locus, counting points with each Frobenius permutation. More explicitly the geometric components correspond to cosets of geometric monodromy. Twisting Frobenius by the inverse of a given permutation counts orderings with that permutation. Each fixed component contributes $p^{d-2}+O_d(p^{d-5/2})$ and the other components contribute zero on the étale open. Dividing the ordering counts by $d!$ gives the uniform arithmetic coset average of a class function. Degrees and ambient dimensions are bounded in terms of d, including for twists by permutations (descent in bounded extension degree). The omitted discriminant terms cost only $O_d(1/p)$.

For clarity, off the curve the projection is basepoint free. For $d\ge4$ it is birational unless the image degree is $\le d/2$ and at least $d-2$, giving the degree-two map to a conic at $d=4$. On the curve remove the marked base point and use the complete system of degree $d-1$, with the double cover case of degree two immediate. For the birational systems the generic hyperplane monodromy is doubly transitive by the incidence of ordered pairs of points with distinct images. It contains a transposition: the generic tangent hyperplane has contact exactly two and no other contact. Indeed the Wronskian is nonzero since local vanishing orders of a row-reduced basis are distinct and $\le d<p$ (take their Vandermonde in the leading coefficient). Thus the general point has ordinary jets. The conormal incidence maps separably to a hypersurface by the ordinary second derivative, and the tangent hyperplane to this hypersurface recovers the point of contact in the image by differentiating the incidence relation. Birationality gives uniqueness. Hyperplanes going through a fixed exceptional image point do not fill that hypersurface, by the same tangent-space description. Simple ramification then gives the transposition. For cubic projection the transitive possibilities are $S_3$ and $A_3$. In the latter case an order-three deck transformation has a fixed point and multiplier a primitive cube root of unity, whence Frobenius acts on the deck group by p and the indicated sign follows.

The conic exception is exactly the vertex of the quadric cone given by the conic equation. Equivalently it comes from a bundle B of degree two with $B^2=L$, using $\mathrm{Sym}^2 H^0(B)$, so there are four geometric centers. Monodromy over ordered points of the conic has two independent double covers by pulling back from the two projections, and exchanging the points gives the wreath product. Cyclic cubic centers are finite too: a deck generator preserves L, hence belongs to the finite polarized automorphism group, and each such quotient has a unique pencil. These exceptional sets spread out after enlarging S. For example the cubic condition is that the discriminant of the pencil is a geometric square, a closed condition off the curve, and the quartic condition uses the indicated square roots of L.

Combining the first layer and the tail, with $B_{\bar x}$ the mean polynomial in the table, gives
$$ H_p=1+q(X-1)(B_{\bar x}(Y)-1)+O_d(p^{-5/4}). $$
The implied constants are uniform in x on a sufficiently small complex neighborhood. Extracting the indicated Euler factors proves (1). For an ordinary off-curve rational x the exceptional reductions, including those on the curve, divide a nonzero integer of size $O(h(x)^{O(1)})$ by taking defining equations. Their remaining product is $O_\eta(h(x)^\eta)$ for every $\eta>0$, by the uniform $1+O(p^{-1/2})$ bound. This proves the assertion about $\Re z>d$ and completes the justification of (2).

Checks: Polar.lean verifies clipping stability and the general residue factor. clip15.py compares the reduced diagonal sampler to 1,261 ideals via triangular lattices in 58 gap tests including clipping. exception15.py checks the group averages through degree eight and actually counts the conic-center pencil in degree four at eight primes for $E_{34}$. radon15.py in the previous note includes off-curve and cyclic cubic controls.

## Limit of the comparison

The normalization in (1) divides out the mean, whose global residue contains $\prod_{j=1}^mL(E,1+jt)^{-1}$. Formula (2) extracts the regulator from the angular factor alone. It does not justify restricting a meromorphically continued **whole** Fourier sum to $z=-u$ at the poles, or compute the ratio to that mean. A derivation of the BSD normalization still needs an arithmetic comparison.

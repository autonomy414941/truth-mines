# The square-root test XLVIII. Four stability thresholds, the complete transverse Hessian and sharp prices on all sufficiently small cubes

The reflected price of XL with a **separate** minimizing parameter on each facet is stable near the sharp family at sine .3195. Even the best common parameter fails there. We analyze all 96 link variables, including the limit at a flat field. This also proves four sharp RMS inequalities on arbitrary sufficiently small cubes, with an unspecified smallness threshold. All assertions concern an isolated four-cube, without an assumption of stationarity.

## 1. Results and notation

Use the units of XLVII, whose graph bound is equivalently IV (5) with ordered pairs. Write \(u^2=\sum_p m_p^2/4,\ U^2=\sum_p\ell_p^2/4,\ \lambda=U/\sqrt6\), where \(m_p,\ell_p\) are sine and chord lengths. Set
\[
 \begin{aligned}
 q&=\sqrt{(1-\sqrt{1-u^2/6})/2},&
 T&=16q u^2/(1-q),& T_\ell&=48\lambda^3(1+\lambda/2),\\
 C&=8u^2-K/2+\tfrac12\sum_\Gamma{\cal O}_\Gamma,&
 H_\Gamma(p)&=\frac{2r_\Gamma+8p^2 w_\Gamma}{(1+p)^2}.
 \end{aligned}
\]
For clarity, on a three-dimensional facet use inward signs s and its three cyclic indices \(i,j,k\). Put \(f_i(s)=-s_i s_j s_k\operatorname{Im}P_{jk}(s)\) for **inward** plaquettes, \(F=\sum f_i\), \(b=\sum_i(f_i+S_i f_i)\), where \(S_i\) transports the i-reflected value back by the edge. Use the eight-corner means \(r=\langle F,b\rangle,\ w=\|F\|^2\). The K and \({\cal O}\) in C are the internal force square and the fundamental Jacobi squares of XLIV. Thus C is \(C_0\) of XLVII. Use
\[
 H=\tfrac12\sum_\Gamma H_\Gamma(q),\qquad
 H_*=\tfrac12\sum_\Gamma\min_{0\le p\le1/2} H_\Gamma(p).
\]
At positive w the minimizing p is \((r)_+/(4w)\), since \(r\le2w\). At zero w use zero.

The family of XXXVII has inward links
\[
 E_i(s)=\left(x,\ \sum_{j\ne i}s_i s_j T_{ji}\right)/\sqrt d,\qquad d=x^2+3 .
\]
Use indices 0 to 3, with \(T_{i3}=T_{jk}=e_i\) for cyclic permutations of 0,1,2, and \(T_{ij}=-T_{ji}\). Take \(x\ge10\). At these links \(p=2(x-1)/d=q\), all chords equal \(2p\), all sines equal \(m=2p\sqrt{1-p^2}\), and \(T=T_\ell=C=H=H_*\).

Here are the stability thresholds. Each number in the two numerical columns is a **lower endpoint** of an interval of width \(10^{-7}\), not a rounded estimate.

| deficit | critical x | corresponding sine |
|---|---:|---:|
| \(T-H\) | 11.6942523 | .3024787 |
| \(T-H_*\) | 10.2260822 | .3379791 |
| \(T-C\) | 15.6779354 | .2343334 |
| \(T_\ell-C\) | 10.9881975 | .3186404 |

For each row **above** its critical x (smaller sine), the deficit is locally nonnegative with equality only on the family and its gauge orbit. The transverse Hessian is positive definite in 47 dimensions. **Below** its critical x in the stated range it has 43 positive and four negative directions after the same reduction. In particular taking \(x=10.98\) and an arbitrarily small tilt as in §2 gives, simultaneously,
\[
 \min_p \tfrac12\sum_\Gamma H_\Gamma(p)>T,\qquad C>T,\qquad C>T_\ell
\]
at strictly positive real parts, all sines below .3195, all chords below .324. This is why the extra allowance in XLVII (1) matters. In contrast \(H_*<T\) on this tilt. This does **not** give the sign of \(T-H_*\) everywhere at that cap.

For all four rows we also prove a uniform statement at the flat end. There is a \(\delta>0\) such that if every chord is at most \(\delta\), all four deficits are nonnegative. Apart from flat fields, equality requires the displayed family, up to gauge and cube symmetries. There is a constant \(c>0\) such that each deficit there is at least \(c U\sum_\Gamma{\cal O}_\Gamma\). Neither constant in this last statement is evaluated.

## 2. The four tilts

Tilt the links with \(i\ne3\) by replacing x **on those links** by \(x+2d t s_3\), including in their normalizations. This respects edge reversal. Permute the distinguished direction for the other three tilts. Let
\[
 K_0=768(x-3)^2(x-1)/d^4,\qquad J=x^4-2x^2+16x+1.
\]
In table order the coefficients of \(t^2\) in the deficits are
\[
 \boxed{\quad K_0\,P_j(x-3)/b_j,\quad
 (b_1,b_2,b_3,b_4)=((x+1)^4J,(x+1)^4J,J,1).\quad}                              \tag{1}
\]
The integer polynomials in descending coefficient order are in tiltprice.py. For example \(P_4(v)=3v^4+4v^3-140v^2-592v-592\). Each has just one sign change and the reported root brackets have strictly opposite signs. The sine is decreasing in x. All first derivatives of the deficits vanish, as will also follow by symmetry below.

Here is a direct way of verifying the formulas. Use square brackets for Taylor coefficients, so that the second coefficient is half the second derivative. Write \(W=\tfrac12\sum w_\Gamma,\ R=\tfrac12\sum r_\Gamma\). On the family \(w_\Gamma=48(x-1)^2(x+1)^4/d^4,\ r_\Gamma=4p w_\Gamma\). On the tilt, \(u^2,U^2,W,R\) have vanishing linear coefficients. Therefore
\[
 \begin{aligned}
 [2]T&=\frac{8p(3+4p)}{1-2p^2}[2]u^2,&
 [2]T_\ell&=8p(3+4p)[2]U^2,\\
 [2]H&=\frac{2[2]R+8p^2[2]W}{(1+p)^2},\\
 [2](H-H_*)&=\sum_\Gamma
       \frac{([1]r_\Gamma-4p[1]w_\Gamma)^2}{4 w_\Gamma(0)(1+p)^3}
     =6144(x-3)^2(x-1)^2/d^3 .
 \end{aligned}                                                                 \tag{2}
\]
Indeed for \(p_*=r/(4w)>0\) the loss in a single facet at parameter a equals \(8w(a-p_*)^2/[(1+a)^2(1+p_*)]\). Replacing q by the best common parameter \(R/(4W)\) changes H by \(O(t^4)\), which proves the strict obstruction even after this optimization. The dependence on the separate first variations in (2) is essential.

For a link with \(s=s_3{\bf1}_{i\ne3}\) the normalization after removing \(1/\sqrt d\) contributes the factor \(1-2xs t+(4x^2-6)s^2t^2\) to order two. Thus its coefficient of order j is polynomial in x of degree at most \(1+j\) after this removal. Use the quaternion definitions above, computing C by the corner triangle of XLV. After clearing \(d^4,d^2,d^4,d^4,d^5\) respectively, the order j terms of \(u^2,U^2,C,W,R\) have degree at most \(8+j,4+j,8+j,8+j,10+j\). This also works within individual facets for W and R. For C the triangle is a product of three two-edge differences, so its denominator before the final clearing is \(d^3\). Multiplication of the four expressions in (1) and their direct Taylor counterparts by
\[
                         D_*(x)=384 d^4 J(x-1)^2(x+1)^{10}                              \tag{3}
\]
gives polynomials of degree at most 28. The verifier checks 33 different integer x's, which suffices for these identities, including the aggregate first variations and (2).

## 3. All transverse directions

We explain the Hessian computation to specify both what is diagonalized and the completeness of the test. Use all 32 links, three real parameters on each. An independent coordinate on each of the three imaginary directions at link i multiplies \(s_i s_j T_{ji}\) by
\(1+2d t\,a_{ij}(s)\), where \(a_{ij}\) is independent of \(s_i\). Renormalize the quaternion. These are local coordinates since \(x>0\) and the three vectors are orthonormal.

The family is invariant up to constant gauge under orientation-preserving signed permutations of the four coordinates. Indeed the three arrays defined by the \(T_{ij}\) are an oriented basis up to a common scale of the self-dual two-forms for a suitable choice of orientation. Such rotations act by a proper orthogonal transformation of color space and hence a quaternion conjugation. In the indicated coordinates the action just permutes the labels and changes the arguments of a. All four deficits are invariant. For the \(H_\Gamma\) terms a permutation of the axes of a triple may introduce a common sign on F and b, which preserves r and w. Equivalently r is determined by \(2r=24c+O\) in XXXVII. This also gives invariance of the scalar tests under the full cube symmetry group.

Even sign flips act transitively on the eight edges in a fixed direction. Axis permutations (with a compensating sign flip when needed) act transitively on ordered pairs. Thus the first variation is proportional to the sum of all the coordinates. It vanishes along the common change in all of them, which simply changes the family parameter. All four gradients therefore vanish on the family. The 48 gauge directions are independent, since a stabilizer is determined at one vertex and commutes there with two nonparallel plaquette vectors. Nonparallelity follows from the dot products in XXXVII §5, or the identity \(-\operatorname{Im}P_{ij}\cdot\operatorname{Im}P_{ik}=32(x-1)^3(x+1)^2/d^4\) for pairwise distinct i,j,k and the given sine. The tangent changing x is independent by the change in u. The Hessian vanishes against all these 49 directions by differentiating the zero gradient along that orbit of equalities.

The even flips have eight characters, indexed by subsets S modulo complementation. Inside a character space use the twelve coordinates
\[
          a_{ij}(s)=A_{ij}\prod_{k\in S_i}s_k,\qquad
          S_i=S\text{ if }i\notin S,\quad S_i=S^c\text{ if }i\in S.
\]
The choice omits i and the normalization has no effect on the character. Distinct characters pair to zero in the Hessian. Up to symmetry the representatives are \(\varnothing,\{3\},\{2,3\}\), with multiplicities \(1,4,3\).

For each representative we use the following explicit columns. Number the twelve ordered pairs in lexicographic order starting at zero, and denote their unit columns by \(e_h\).

* For the empty character use \(e_h-e_{11}\) at \(h=9,10,3,7,1\). These are orthogonal to the common variation.
* For \(\{3\}\) start with \(h=9,3,1,11,6\). Keep \(e_h\) if \(i=3\). Otherwise let B be all ordered pairs with \(i\ne3\) and the same truth value of \(j=3\) as h. Use \(|B|e_h-\sum_{k\in B}e_k\).
* For \(\{2,3\}\) use \(e_h\) at \(h=0,3,8,9,2,5\).

In the singleton character, average over permutations of the other three axes, correcting odd permutations by flipping one of those three signs. This group with all such sign choices fixes the tilt. For \(i=3\) the factor \(\prod_{j\ne3}s_j\) acquires the sign of the permutation. This signed permutation representation on three letters has zero invariant space, since the stabilizer of a letter contains a transposition. For \(i\ne3\) the character factor is just \(s_3\). The columns used have zero group average. Thus the tilt is Hessian-orthogonal to them. Every chosen column has zero first variation of each of \(u^2,U^2,W,R\), by the same transitivity used for the gradient. Formula (2) up to the last numerical evaluation therefore applies to the columns and their sums.

## 4. Exact positivity certificate

For the three lists of columns, form the matrix of the Hessian of each deficit multiplied by (3). Its leading principal minors of size j are degree \(25j\) in \(x-10\), **all coefficients strictly positive**. cubeslice.py checks this as follows.

With \(l=\sum_{j\ne i}a_{ij}(s), n=\sum_{j\ne i}a_{ij}(s)^2\), the normalization factor for the perturbed link after taking out \(1/\sqrt d\) is \(1-2lt+(6l^2-2dn)t^2\) to order two. The degree bounds of §2 still apply. Evaluate the second coefficient for each column, then for each sum of two columns and polarize. For the quadratic terms it suffices to use the two corners \((1,1,1,\pm1)\), because the squares of all characters are trivial on the even flip group. For a facet normal to h, averaging the first variation over its corners kills every character except the trivial one and \(\{h\}\). To recover a singleton coefficient on the side \(s_h=1\), multiply the first variation by \(s_h\) and average over the same two representatives. The other side has opposite sign and contributes the same square. The two representatives include the two full parity orbits with equal weights, also within each facet.

Interpolate the entries from \(x=10,\ldots,38\) by forward differences using the degree bound 28. Expand determinants along the last row over subsets of columns, with integer coefficients in \(x-10\). The three sets of minors require 380, 380 and 531 strict coefficient tests per deficit. Sylvester's criterion proves the assertion on all \(x\ge10\).

There are \(5+4\cdot5+3\cdot6=43\) positive directions and the four orthogonal tilts. Away from the four respective roots these exhaust the possible rank 47. This proves the asserted inertias. A positive transverse Hessian gives the local result by Taylor expansion in a slice transverse to the gauge orbit and family. Reflection of a coordinate covers the other chirality.

## 5. Uniformity and rigidity at the flat end

Here are details for the statement on arbitrary small cubes. Put \(\epsilon=1/x\), and divide the deficits by \(\epsilon^3\). Near the family use link coordinates \((1,\epsilon A_e)\) normalized to unit length, with fixed oriented edges e. In this chart the family is the constant array \(A^0\) from the three imaginary coordinates of its numerator. Use a positive scale \(\rho\) near one, allowing \(A=\rho A^0\). This is again an equality for each small \(\epsilon>0\).

The rescaled deficits extend smoothly in this neighborhood to \(\epsilon=0\) from the right. To see this, each sine vector starts at order one with the linear curl of A. The first-order b vanishes by cubical closure. Hence r starts at order three and w at order two. Near \(A^0\) the leading coefficients of r and w are strictly positive on all facets, so the separate minimizing parameters are smooth there after factoring out \(\epsilon\). The RMS square roots are smooth there in the same sense. Both C and \(2R\) have the **same** leading term
\[
       -12\ \mathbf E_s\sum_{\rm triples}
                 \det(V_{jk},V_{ki},V_{ij}),                                  \tag{4}
\]
where the V's here are linear curls with physical orientation (inward curls multiplied by the product of the two inward signs). For C this follows by framing the three triangle factors at the shared vertex, giving the real part of the product of \(1-P\)'s. For \(2R\) use \(2r-\|b\|^2=2\sum_i\langle f_i,N_i b\rangle\) with \(N_i=(1-S_i)/2\). The commutator expansion of IV §1, or XL §2 before the weights, gives cubic (4) and terms of higher order. In detail \(N_i b=-\sum_{j\ne i}s_j[S_i,S_j]V_j/2\) on the actual sine array in cyclic notation. Reflection in j turns the directed contribution to \(2\langle f_i,N_i b\rangle\) into the mean of \(s_i s_j V_i\cdot(1-\operatorname{Ad}P_{ij}^{-1})V_j\). Its leading coefficient is \(-2\det(V_i,V_j,V_k)\). The six orders give the result. The estimate for \(H\) thus has the same leading term even at normalized fields with a zero facet. We can use \(H_*\le H\) outside the smooth neighborhood.

The transverse slice in §4 stays nondegenerate at \(\epsilon=0\). In the A chart the tested columns omit the factor \(2d\), and the deficits are multiplied by \(x^3\). Thus the rescaled Hessian matrices on them are the interpolated ones times \(x^3/[(2d)^2 D_*(x)]\). That factor is asymptotic to a positive constant times \(x^{-25}\). The top coefficients of the minors give positive limiting minors. The tilt changes the imaginary A components in directions \(i\ne3\) by the factor \(-2d s_3/x\) at first order. Hence for a unit change of that factor the multiplier on (1) is \(x^5/(4d^2)\). Each expression in (1) is asymptotic to a strictly positive constant divided by x. This gives 47 positive directions also at zero.

For the gauge slice use transformations \(\exp(\epsilon h_z)\) at the 15 nonroot vertices, together with one global conjugation. Their actions in A coordinates extend smoothly to zero, with 45 linear gauge directions and three rotations there. They are independent since the linear curls of \(A^0\) span the colors. The scale direction is independent by the curl norm. The inverse function theorem now gives coordinates consisting of these 48 gauge parameters, the scale and the 47 transverse variables v, uniformly near zero. The normalized deficits vanish with their first derivatives on \(v=0\). The limiting positive Hessian therefore bounds each below by a fixed positive multiple of \(|v|^2\) on a smaller neighborhood. Furthermore \(\sum{\cal O}_\Gamma/\epsilon^2\) is bounded by a constant times \(|v|^2\) there, since every fundamental difference vanishes on the equality family and after division by \(\epsilon\) is smooth. This proves the required uniform local claim.

It remains to show that all possible violations as the chords tend to zero would approach these neighborhoods. Use \(\epsilon=U/\sqrt{96}\) for a sequence of nonflat cubes. Gauge a spanning tree to one. Every remaining edge is \(O(\epsilon)\) from one, by filling the finitely many fundamental loops with plaquettes of the cube. Pass to a limit of the bounded A's. Its physical linear curls have RMS \(U/\epsilon=\sqrt{96}\) in the convention for U. If the normalized deficit has nonpositive limit, (4) and IV (3) must both be equalities, using \(H_*\le H\) if necessary.

For completeness, the following checks equality in IV (3) **with linear closure**. In its bit expansion of the face magnitudes the coefficients of the products of both bits vanish. Choose the star of largest mean norm, with central index i. Its three incident means are equal to a positive a by AM–GM. The other three means must be equal to some \(b\le a\) by equality in the Cauchy estimate on their pair products (also true if they vanish). The squared norm of the largest star is half the total squared RMS. If \(b=a\) there is no bit variation. If \(b<a\), only this largest star can carry first harmonics, since every other star has smaller norm. Equality in its pair-product Cauchy bound makes the three coefficients equal, of absolute value \(\sqrt{a^2-b^2}\). For \(b=0\) the nonzero faces of a single three-cube violate linear closure in each adjacent transverse triple. Otherwise all six faces at every corner have strictly positive lengths.

In the positive case the determinant bound forces the three vectors in every triangle to be mutually orthogonal, with prescribed sign of their determinant. Across an edge in direction i the three physical curls using i are unchanged. The direction of every other curl is determined by a triangle using two of them, so it too is unchanged. Thus all unit directions are constant on the cube. Linear closure in each three-cube is a sum of differences in three orthogonal directions. Each difference vanishes. This excludes bit variation, hence all lengths coincide. The three directions using a fixed axis form an orthogonal frame, and the other three are determined by their signed cross products. Up to rotation and coordinate reflection this is exactly the linear curl of \(A^0\), with length 4 on each face by normalization. Equal curls differ by a linear gauge on a contractible cube. Applying the corresponding gauges to the sequence puts it in the uniform neighborhood just proved.

This compactness argument gives the stated positive \(\delta\). For the quantitative remainder, a sequence with deficit \(<U\sum{\cal O}_\Gamma/n\) and chords tending to zero also has nonpositive limiting normalized deficit, since \(\sum{\cal O}_\Gamma=O(U^2)\) by chord lengths. The uniform local estimate contradicts it. Equality in that neighborhood requires \(v=0\). This finishes the small-cube theorem. The argument neither evaluates \(\delta\) nor controls a shifted charge against a nonconstant weight on neighboring cubes.

Run tiltprice.py and cubeslice.py with standard Python beside sharpforce.py and jacobiedge.py. No floating eigenvalue or minimization enters the checks.

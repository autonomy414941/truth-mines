# A central degree projector over \(n-1\) parameters and the Lefschetz standard conjecture

*Proposed paper proof in arbitrary characteristic.*

## Abstract

For a smooth projective n-fold X, consider a family of hypersurfaces of \(X\times X\) for the sum of any very ample class with itself. The Lefschetz standard conjecture on X is equivalent to algebraicity of the single degree \(2n-2\) projector on the geometric generic member of a system of \(n-1\) parameters with smooth successive base cuts. If the inverses below i are already known, \(n-i+1\) parameters suffice. There is no positivity or Künneth assumption on X.

A commutator on the incidence of two points gives a skew identity for a single degree. It determines just a symmetric part, with no invertibility conclusion on its face. To recover the inverses we extract intervals in the degree grading by algebraic partial traces. An alternating scalar and then a centered numerical grading give two obstructions with negative square. Their squares must actually vanish by the skew identity alone. A final trace comparison on the square joins the intervals. In particular the argument applies without a rational or real form of the cohomology.

## 1. Results

Let \(X^n\) be smooth connected projective over an algebraically closed field k. Use geometric rational étale cohomology with coefficients \(K=\mathbf Q_\ell\) for an invertible prime, suppressing twists. Write L for a very ample divisor class and for cup product by that class. By an algebraic map of shift \(2a\) from the cohomology of a smooth projective M to that of a smooth projective N we mean a map induced by a rational cycle of codimension \(\dim M+a\) on \(M\times N\). We use transpose for the Poincaré adjoint. In particular \(L^t=L\). Write \(\pi_j(M)\) for the projector on cohomological degree j. Put
\[
               A=X\times X,\quad N=2n,\quad T=L_1+L_2,\quad m=N-1 .
\]
Products denote composition with the right operand applied first, except in integrals of cohomology classes, where products are cup products.

Write \(B(X,L)\) for algebraicity of the inverses of \(L^{n-j}\) between \(H^j(X)\) and \(H^{2n-j}(X)\), for \(j<n\). No condition on the other degrees of a representative inverse is imposed. Use \(B_{<i}\) for the assertion just for \(j<i\).

**Theorem 1.** Let \(2\le i<n\), assume \(B_{<i}\), and put \(d=n-i\). Take a projective linear system \(\mathbf P^h\) in T with
\[
                        d+1\le h\le N-2,
\]
having a smooth geometric generic member \(Y^m\) and smooth successive base cuts of expected dimensions. The following are equivalent.

1. \(B(X,L)\).
2. \(\pi_{N-2}(Y)\) is algebraic.
3. All degree projectors are algebraic on every smooth member of the full system of T, also over algebraically closed field extensions.

In particular for every \(n\ge3\) one can take \(i=2\), hence \(h=n-1\), by the classical degree-zero and Picard inverses. A net suffices for the last step. The hypotheses on the system hold for general choices by Bertini. No restriction on high multiples and no hypothesis about the characteristic or the algebraicity of degree projectors on X is used.

For a second formulation let R project away from the Lefschetz strings on X whose bottom degrees are strictly below i. This is an algebraic orthogonal projector under \(B_{<i}\), as recalled in Section 2. Write
\[
          V=RH^*(X),\qquad C=(V\otimes V)^{N-2},\qquad
          G(x,y)=\int_A (Tx)(Ty)\quad (x,y\in C).
\]
The grading on the tensor product is the total cohomological degree. The form G is nondegenerate by hard Lefschetz and the orthogonal splitting by \(R\boxtimes R\).

**Theorem 2.** Under the same assumption \(B_{<i}\), \(B(X,L)\) is equivalent to the conjunction of the two conditions below on the constant varieties, with no linear system required.

* The class of the map \(T\pi_{N-2}(A)\) is algebraic.
* For some algebraic b of shift \(-2\) on A, compressed to \(V\otimes V\), one has
\[
       G(x,y)=G(bTx,y)+G(x,bTy)\qquad(x,y\in C).                      \tag{1}
\]

If the degree projectors on X are already algebraic the first condition is automatic. In that case it suffices to test (1) on the diagonal on **one explicitly specified vector**, given in Section 6. A more general version of the proof with two tests and one trace equality is implicit below. Theorem 2 asks only for an adjoint sum in a single degree. We never deduce that the given \(bT\) itself is invertible.

## 2. Preliminaries and the easy implications

The string from a primitive space \(P^j=\ker L^{n-j+1}|_{H^j}\) consists of the levels \(L^a P^j\), \(0\le a\le n-j\). To remove a known string, work in order of increasing j, having removed all earlier strings. Compress the algebraic inverse of \(L^{n-j}\) to what remains. Its shift allows only the map from degree \(2n-j\) to degree j on this remainder. Denote it by \(v_j\). The maps
\[
                        L^a v_j L^{n-j-b}
                       \qquad(0\le a,b\le n-j)
\]
are the matrix units taking level b to level a and zero on the complementary strings. This follows from the primitive decomposition by ordinary hard Lefschetz. The sum of the diagonal units is a self-transpose projector commuting with L. This gives R over the rationals and shows that V lies in degrees i through \(2n-i\).

Under B the matrix units on all strings give all degree projectors, and the usual lowering \(\Lambda\), given by
\[
               \Lambda L^a p=a(n-j-a+1)L^{a-1}p\quad (p\in P^j)
\]
with value zero at \(a=0\). On A one uses the sum of the lowerings. The commutator of raising with lowering gives degree minus dimension, so its interpolation gives the degree projectors. In each degree raising times lowering separates the origins of the strings, since the displayed coefficients are distinct as the origin varies at fixed degree. Thus all inverses and in particular left inverses \(c_j\) of T in degrees \(j<N\) are algebraic. These elementary string assertions also follow from the tensor product of the two \(\mathfrak{sl}_2\) representations in characteristic zero. Taking half a compressed left inverse gives (1).

Write U and J for restriction and Gysin between A and a smooth Y as above, and \(l=T|_Y\). Then
\[
                     JU=T,\quad UJ=l,\quad lU=UT,\quad Jl=TJ .
\]
By weak Lefschetz, \(U\pi_j(A)c_j J=\pi_j(Y)\) for \(j<m\). Transposition and subtraction give all the other degrees. These constructions persist under field extensions. This proves the forward implications of both theorems.

## 3. From the family to a central identity

Assume \(\pi_{N-2}(Y)\) is algebraic. Then
\[
                J\pi_{N-2}(Y)U=T\pi_{N-2}(A)
\]
is algebraic, also over k. A representative of a constant cohomology class on a constant variety over an extension can be spread on a smooth connected parameter open and specialized to a k-point, by constancy of the family. The transpose projector on Y is \(\pi_N(Y)\). Put
\[
                     \Pi=(\pi_{N-2}(Y)-\pi_N(Y))/2 .
\]

Here is the needed incidence assertion. If Z is the base of the system there is a skew algebraic correspondence b on A over k of shift \(-2\) such that
\[
                 [l,\Pi-U b J]=\mathcal E,                              \tag{2}
\]
where the right side is represented by cycles supported on \(Z\times Y\) or \(Y\times Z\).

Indeed trace a representative of \(\Pi\) from a finite field of definition over the parameter field and divide by the degree. Its class is preserved by Galois invariance of degree projectors, and purely inseparable factors count with their lengths. Spread the cycle to the incidence of two points in the same member over the parameter space. On \(A-Z\), evaluation gives a morphism to the dual projective space pulling the hyperplane bundle back to the polarization. On the open of \(A^2\) of two independent evaluations, the two-point incidence is a projective bundle of fiber dimension \(h-2\). Its relative hyperplane class is pulled from the parameter space. The projective bundle formula writes the cycle of codimension \(N-1\) there as a sum of powers of this class times ambient classes. Positive powers vanish on the generic fiber. Close the constant coefficient on \(A^2\), obtaining b. Its restriction on \(Y^2\) acts by \(U b J\). On the open, this comparison uses compatibility of pullback from the smooth ambient variety with passage to the generic fiber.

Localization off the base leaves the locus of proportional evaluations. On it the two hyperplane bundles are isomorphic, so the difference of their divisor classes kills the supported cycle by projection formula. In the correspondence action this difference gives commutation with l up to order of the factors. Localize once more at the base. This gives (2), first for some b, then for \((b-b^t)/2\) by transposition. In particular the argument does not require that the chosen linear system separate all distinct points.

For \(x\in C\) the restriction to Z is zero. Indeed its Gysin back is \(T^{h+1}x\), zero by the upper degree \(N+2d\) of \(V\otimes V\), since \(N-2+2(h+1)>N+2d\). Gysin is injective in degree \(N-2>\dim Z=N-h-1\) by dual weak Lefschetz for the successive cuts. Thus pairing (2) on \(Ux,Uy\) annihilates both kinds of error by the projection formula. On this degree \([l,\Pi]Ux=lUx\). The resulting equality is
\[
     G(x,y)=\int_A T^2 y\,(bTx)-\int_A Ty\,(bT^2x).
\]
Skewness gives (1). We may compress b on both sides to \(V\otimes V\) since its projector commutes with T and is self-transpose. This proves the needed implication to Theorem 2.

In fact from now on we only need (1), with no skew requirement. It has two consequences. Put \(P=bT\) on \(V\otimes V\). Then
\[
       2\operatorname{Tr}(P|_C)=\dim C,\qquad
                  T^2 P+P^t T^2=T^2\quad\text{on C}.                  \tag{3}
\]
The first follows by tracing the adjoint identity for the nondegenerate G. Also,
\[
 \left.
 \begin{array}{l}
     z=Tx,\quad x\in C,\quad z\text{ an algebraic class},\\
     Tz\equiv_{\rm num}0
 \end{array}\right\}
            \quad\Longrightarrow\quad \int_A z^2=0 .                   \tag{4}
\]
Indeed the right side of (1) with \(y=x\) is \(2\int_A (Tz)(bz)\). The cycle z is on A in middle codimension n. There is no algebraicity condition on x.

## 4. Numerical passage and partial traces

First, algebraicity of \(T\pi_{N-2}(A)\) gives all even projectors on X. For even \(j\in[0,2n-2]\) set \(a=(N-2-j)/2\). Use on the second factor the map
\[
                   x\longmapsto \frac{L^a\,\int_X L^{n-1-a}x}{\int_X L^n}.
\]
It has shift \(-2\), and its composition after L has trace one in degree \(2a\), zero in the other degrees. Compose after \(T\pi_{N-2}\) and take the partial trace on that factor, using the ordinary algebraic diagonal and evaluation. The \(L_1\) term has zero trace on the second factor by its nonzero shift there. The \(L_2\) term gives \(\pi_j(X)\) since the traced degree is even. The top projector comes from a point. In particular both parity projectors are algebraic on X and A.

Write \(\mathcal R\subset{\rm End}_K(V)\) for the K-linear span of compressed algebraic actions in all shifts. Write \(\mathcal S\) for the corresponding algebra on \(V\otimes V\), using all correspondences on A, and write I and J for their respective Jacobson radicals in this and the remaining sections. Denote the associated graded representations by
\[
                 W={\rm gr}_{I^\bullet}V,\qquad
                 F={\rm gr}_{J^\bullet}(V\otimes V).
\]
Both carry the original cohomological grading. Indeed degree scaling preserves the algebras and radicals, so their filtrations are graded. On W and F let D and t be the images of L and T, respectively. The original ranks need not be preserved by this passage.

We record the elementary numerical algebra facts being used.

* For even-shift correspondences the categorical trace is the alternating sum of ordinary cohomological traces. It is the degree of intersection with the diagonal, and pairing by composition trace is intersection after transposing one factor. The test by all compressed correspondences suffices on a compressed summand by self-transposition and projection. The supertrace radical equals the ordinary trace radical here by the algebraic parity maps. This last radical is the Jacobson radical. In one direction elements of the radical ideal have nilpotent products with every element. Conversely if a pairs to zero with every element, all positive powers of \(ab\) have trace zero for every b, hence \(ab\) is nilpotent, giving the radical criterion. Thus the numerical kernels are precisely I and J, and testing on the associated graded is faithful modulo these ideals.
* The rational algebra of correspondences modulo numerical equivalence, compressed as above, is finite-dimensional with nondegenerate trace pairing. Finiteness follows by bounding the ranks of rational intersection matrices by the cohomology dimension of the product. After extension to K it is exactly the indicated semisimple quotient of the action algebra. Indeed a K-linear combination of rational correspondences acts as zero only if it pairs to zero against a numerical basis, and nondegeneracy checks the converse modulo the radical. Thus the rational numerical algebra is semisimple as well. Transposition preserves the ideals throughout.
* An element of a finite-dimensional semisimple algebra has an inner inverse v, meaning \(xvx=x\), as one sees in matrix algebras over division rings. If x is homogeneous, the opposite shift component of v suffices. The projections \(vx,xv\) then have ranks in the corresponding graded pieces equal to the rank of x between them. All degree-zero traces on the associated graded are unchanged from the original spaces.
* Exterior product carries numerical equivalence to numerical equivalence by projection formula, also against tests which need not be products. Hence
\[
               \mathcal D=(\mathcal R/I)\otimes_K(\mathcal R/I)
\]
acts on F. This tensor algebra is semisimple since the scalar field has characteristic zero. On a single X a numerical correspondence vanishes if and only if its action on W is zero.

In Sections 4–6, b with a degree argument denotes a length function, distinct from the correspondence in (1). Here and below a *degree function* on V means an operator acting by a rational scalar in each original degree and zero on the discarded strings. We use only degree functions represented by rational cycles. Extend their scalar values by zero off the support of V. Use the same letter for a function and its operator. Transpose reflects their values about n. A rational function of their finitely many joint values, defined there, is algebraic by interpolation, using R for the unit.

Call \(j\to j+2\) active if
\[
                            r_j={\rm rk}(D:W^j\to W^{j+2})>0.
\]
A rational homogeneous lift v of a numerical inner inverse of L on the remainder gives
\[
                   r_j=\operatorname{Tr}(vL|_{V^j})=r_{N-2-j}.
\]
Indeed the first equality uses the associated graded. Transposing the product, then using cyclicity and the inner inverse \(v^t\), gives the second one.

**Interval lemma.** For each degree j on V let \(a(j),b(j)\) count the consecutive active steps to the left and right, respectively. These two degree functions are algebraic.

To prove this, compose \(T\pi_{N-2}(A)\) on the second factor with v and trace on that factor. Compress the result to V. Its value at degree k is
\[
                       (-1)^{N-2-k} r_{N-2-k}.
\]
This is the same calculation as for even degrees, now with the categorical sign. Using parity, symmetry and interpolation gives the degree function \(e(k)={\bf1}_{r_k>0}\). For any algebraic degree function f, use \(f^t v\) in place of v. Correct for parity and divide by the ranks on their support, using zero elsewhere. This gives the degree function
\[
                                   e(k) f(k+2).
\]
In fact at the traced degree \(j=N-2-k\), \(f^t\) after v multiplies by \(f(N-j)=f(k+2)\) whenever the rank is nonzero. Starting with the constant one on V gives indicators of all successive rightward lengths by iteration. Their sum gives b, and transposition gives a. This proves the lemma. We have not distinguished individual degrees in different intervals of the same length and position.

## 5. Alternating functions

Use the usual identification of a cohomology class of degree \(N+2q\) on the square with a kernel of shift \(2q\) on X, by Poincaré duality and Künneth. The \(V\otimes V\) part corresponds to the operators compressed to V. In this notation T acts by \(z\mapsto Lz+zL\), the geometric exchange of factors by transpose, and
\[
                          \int_A z^2={\rm tr}_{\rm cat}(z^t z)
\]
for a middle class. We work on one parity \(p\in\{0,1\}\) of V at a time and put \(\sigma=(-1)^{n-p}\).

**Observation.** Any scalar degree function z on that parity with \(z^t=-\sigma z\) belongs to \(T C\), as a kernel. On an actual Lefschetz string with bottom j and \(n-j=q\), the diagonal values \(z_0,\ldots,z_q\) have alternating sum zero by reflection since \((-1)^q=\sigma\). A shift-down operator with coefficients \(x_1,\ldots,x_q\) solves \(Lx+xL=z\) precisely if
\[
                  x_k+x_{k+1}=z_k,\qquad x_0=x_{q+1}=0
\]
is solvable, equivalently the alternating sum vanishes. Use it independently on all the strings. No algebraicity of their splitting is needed.

The active edges cut the nonzero grades of this parity into intervals of step two. An isolated grade is an interval with no edges. On intervals with \((-1)^{a+b}\ne\sigma\) take z equal to \((-1)^a\), and take zero elsewhere. This is algebraic by the lemma. Since reflection interchanges a and b, \(z^t=-\sigma z\). Therefore \(z\in T C\). Moreover \(Tz\equiv_{\rm num}0\), since z anticommutes with D on W. Equivalently its signs alternate along each active edge on its support. Now
\[
                 (-1)^n\int_A z^2=-\sum_{\text{these grades }j}\dim V^j.
\]
By (4) no such grades occur. Thus
\[
                             (-1)^{a+b}=\sigma                            \tag{5}
\]
on the entire parity under consideration.

## 6. Centering the numerical strings

Still on one parity, write \(f=a-b,\ S=(-1)^a\). We have \(f^t=-f,\ S^t=\sigma S\), and f increases by two on every active edge.

Choose a symmetric algebraic u of shift \(-2\) on this parity such that for \(g=[L,u]\) we have
\[
                             [g,L]\equiv_{\rm num}2L.                     \tag{6}
\]
Here L is compressed to the same parity of V. Indeed in the rational numerical algebra this is a linear equation in u. After extension to a splitting field, in each matrix factor give the nilpotent L its Jordan lowering, with coefficient \(j(q-j)\) at position j starting at zero in a string of length q. This solves the equation, hence it is rationally solvable. Taking the shift \(-2\) component and averaging with its transpose preserves the equation. Lift by a rational algebraic correspondence, with the same symmetry and shift.

Replace u by \(e u e^t\), using the active source projector of Section 4. This changes neither \(Du\) nor \(uD\) on W. Indeed an edge removed from u in this way is reciprocal to a zero arrow of D. We use g for the actual commutator after this replacement. As kernels set
\[
                                    z=S(f-g).
\]
This is algebraic. Also \(Sf\in T C\) by the observation, while
\[
                               Sg=-T(Su)
\]
in actual cohomology: every output grade of u is an active source, so \(LSu=-SLu\). Thus \(z\in T C\). On W, \([f-g,D]=0\) by (6), and S anticommutes with D. Hence \(Tz\equiv_{\rm num}0\). Skewness of f and g under transpose and (5) now give
\[
      0=(-1)^n\int_A z^2=-{\rm Tr}_W (f-g)^2
                         =-{\rm Tr}_W f^2+{\rm Tr}_W g^2 .                \tag{7}
\]
The first equality uses (4). The square uses \(S^tS=\sigma\) and the categorical parity sign. Traces pass to W since the maps are algebraic. Finally \({\rm Tr}((f-g)[D,u])=0\) by cyclicity.

Take a homogeneous Jordan basis of D, which exists by the graded string decomposition for a homogeneous nilpotent (one can take homogeneous complements in its kernel and image filtrations). Every string lies within an interval. Write \(u_0\) for the ordinary Jordan lowering in this basis and \(g_0=[D,u_0]\). Then \([g_0,D]=2D\) and \(g-g_0\) commutes with D. Consequently
\[
            \operatorname{Tr}_W(g^2-g_0^2)
             =\operatorname{Tr}_W((g-g_0)[D,u+u_0])=0 .
\]
Thus no diagonalizability of the chosen commutator lift is needed. On a length-q string \(g_0\) has weights \(2j-q+1\) for \(0\le j<q\). The values of f on that string are these weights plus a constant c. Its contribution to \(\operatorname{Tr}(f^2-g_0^2)\) is \(q c^2\), a nonnegative integer. Therefore (7) forces every c to vanish.

We have proved that D satisfies hard Lefschetz **on each interval separately**, relative to the center of that interval. When all degree projectors on X are supplied in advance, this argument works directly with \(f(j)=j-n\) and \(S(j)=(-1)^{\lfloor j/2\rfloor}\) on all grades, omitting the compression to active edges. Then \(S^t S\) acts on parity p by \((-1)^{n-p}\). One can add the two parity tests before taking the square since the parities are orthogonal. This gives the single test stated in Theorem 2 and global hard Lefschetz on W immediately. Explicitly \(Sf=-T(S\Lambda)\) and \(z=T(-S(\Lambda-u))\). In this version we need only (4) for that single z.

## 7. A trace identity joins the intervals

We must exclude a break between two consecutive nonzero grades of the same parity. We give the comparison needed for this step in detail since the radical filtration of the square need not equal a tensor product filtration.

View \(W^\vee\) as the graded dual, \((W^\vee)^j=(W^{2n-j})^*\), with action dual to the transposed action. Compare F with \(W\otimes W^\vee\) as graded representations of \(\mathcal D\). Any homogeneous element of \(\mathcal D\) of total shift zero has equal ordinary traces in each total degree on these spaces. In fact lift it to a sum of homogeneous exterior products of algebraic maps with K coefficients on \(V\otimes V\). For F use its radical filtration. For the tensor product use the filtration \(I^\bullet V\) on the first factor and its dual filtration, via Poincaré duality, on the second. The latter is stable since the ideal is stable by transpose. These filtrations are graded in original degree. For the tensor product one can pass to the two gradeds successively. Each passage preserves ordinary traces in every total degree. We use no compatibility of the second filtration with arbitrary algebraic maps on the square.

In particular the ranks in each total degree of the operator \(t=D\otimes1+1\otimes D\), or any power of it, agree on both representations. Here t denotes the action of the same element of \(\mathcal D\) in both places. To see this take a homogeneous inner inverse of that power in \(\mathcal D\). The product in one order is a degree-zero idempotent of trace equal to the desired rank on each input degree. Equivalently, the dual action on the second factor uses the transpose matrix of D, since L is self-transpose.

Under \(W\otimes W^\vee={\rm End}(W)\), total degree \(N-2\) means shift \(-2\). The action of t is \(x\mapsto Dx+xD\). On a block from \(W^{j+2}\) to \(W^j\) crossing a missing edge, both terms are zero. For blocks internal to one interval, the direct sum at shift \(-2\) maps injectively by \(t^2\) to shift 2. Indeed D has centered Lefschetz strings there, and their tensor products with the reflected dual strings have centered Lefschetz decomposition by the elementary tensor rule for \(\mathfrak{sl}_2\) over a characteristic-zero coefficient field. In this statement one grades the interval by its own center and the dual by the reflected center, so their tensor grading is exactly the shift. In degree \(N+2\) the dual equality of images follows by the same calculation or by the trace pairing between opposite shifts of endomorphisms. The rank comparison hence gives on F
\[
  \begin{split}
   \ker(t|_{F^{N-2}})&=\ker(t^2|_{F^{N-2}}),\\
   t F^N&=t^2 F^{N-2}\subset F^{N+2}.                                  \tag{8}
  \end{split}
\]

Now use (3) with the original \(P=bT\). Write \(P_0,P_1\) for the actions of \(P,P^t\) on \(F^{N-2},F^{N+2}\), respectively. By (8), \(P_0\) kills the kernel of \(t^2\), and the image of \(P_1\) lies in its image, since \(P^t=T b^t\). The equality
\[
                          t^2 P_0+P_1 t^2=t^2
\]
follows by passing to the graded in the indicated degrees. Hence \(P_0\) on the quotient by the kernel and \(P_1\) on the image have traces adding up to the rank of \(t^2\) there. These traces are their full traces on the two indicated degrees. By invariance of trace under passage to the graded and ordinary Poincaré duality **before** this passage, we get
\[
    {\rm rk}(t^2|_{F^{N-2}})
       ={\rm Tr}(P_0)+{\rm Tr}(P_1)=2{\rm Tr}(P|_C)=\dim C .
\]
No metric on F is needed. The map \(t^2\) from this degree is injective also on \(W\otimes W^\vee\). Thus no nonzero block \({\rm Hom}(W^{j+2},W^j)\) can cross a missing edge.

The nonzero degrees of each parity in V, hence W, form one interval if nonempty, symmetric about n. This is true by the original hard Lefschetz theorem and the definition of the remainder using whole strings. There are no breaks, so the interval result of Section 6 gives the usual hard Lefschetz property for D on all of W.

## 8. Lifting and conclusion

For each \(q>0\), the ranks of \(L^q\) between each pair of degrees on V are unchanged on passing to W. Indeed both actions now satisfy hard Lefschetz with the same graded dimensions and thus attain the minimum of the two dimensions. Let \(v_q\) be a rational homogeneous algebraic lift of an inner inverse of \(D^q\) in the numerical algebra. On W the endomorphism \(v_q D^q\) is the identity in degree \(n-q\), by injectivity there. Thus \(v_q L^q\) equals the identity plus a nilpotent operator in that degree on V, by the finite filtration. A finite geometric sum in \(1-v_q L^q\), followed on the right by \(v_q\), gives a rational algebraic inverse of the complementary power on this pair of degrees. Restore the removed strings using the matrix units of Section 2. This proves B and completes both theorems.

## 9. Further forms and scope

In the presence of the algebraicity of all degree projectors on X, let \(z=T(-S(\Lambda-u))\) be the class at the end of Section 6. For systems with \(2\le h\le N-2\), the condition
\[
                              T^h z=0
                      \quad\text{in cohomology}
\]
suffices in place of \(h\ge d+1\) in Theorem 1. Indeed this is precisely the vanishing of the Gysin back of the restriction of the one input vector to the base. Thus (4) holds for z. Since \(Tz\) is numerically zero, comparison of numerical and homological equivalence for cycles of dimension \(n-h\) on A suffices when \(2\le h\le n\). In particular a net suffices under that comparison in dimension \(n-2\). For the bound \(h=d+1\) no comparison is needed.

For context see H. Wang, *The standard sign conjecture and Lefschetz inverses on the square*, DOI 10.5281/zenodo.25234082, Theorem 1.1 and Sections 3–4, on the even projector for very general high hypersurfaces over the complex numbers and the comparison of total numerical ranks on tensor squares. The use of the associated graded and an inner inverse to measure these ranks is related to that argument. The present proof needs instead a skew sum on a single central degree, partial traces of \(T\pi_{N-2}\) giving intervals, and a comparison of the kernels of two consecutive powers on that degree. For comparison with tests on algebraic classes see *The Lefschetz standard conjecture is equivalent to critical surjectivity on algebraic classes of the Segre square*, hexagon:2612.04457v2. Our map b is a correspondence on the square acting on an entire cohomological degree, and in the family application comes from open incidence and localization.

Classical inputs are the ordinary hard and weak Lefschetz theorems for étale cohomology, the Picard and degree cases of the standard conjecture (see S. Kleiman, *The standard conjectures*, 1994), Poincaré duality and standard correspondence operations, including projective bundles and localization (W. Fulton, *Intersection Theory*). The proof of numerical semisimplicity used here is the trace-radical argument, compare U. Jannsen, *Motives, numerical equivalence, and semi-simplicity* (1992). No assertion of algebraicity of the required projector for every geometric generic member is made. In particular equivalence with B is distinct from a proof of B for all X.

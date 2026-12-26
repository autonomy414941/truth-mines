# A Lefschetz inverse as a transfer between two middle cohomologies

Paper proof. All varieties are over an algebraically closed field k of arbitrary characteristic, or a specified geometric extension. Use geometric rational etale cohomology at a fixed invertible prime \(\ell\), suppressing twists. An algebraic operator is induced by a cycle with **rational** coefficients.

## 1. One fixed and one moving section

Let \(X^n\) be smooth connected projective, L a very ample class, \(2\le i<n,\ d=n-i\). Take a fixed smooth complete intersection \(S^i\) of d members of L with smooth intermediate cuts. Let \(T^i\) be the geometric generic intersection given by
\[
                   \sum_{b=0}^d t_b s_{ab}(x)=0,\quad 1\le a\le d ,
\]
where \(s_{ab}\) are general sections of L and the t's are projective coordinates. In particular for \(i=n-1\) this is a **pencil** and one can take S to be a fixed smooth member. No characteristic-zero restriction on that pencil is imposed.

Use
\[
     P=P^i(X)=\ker L^{d+1}|_{H^i(X)},\quad
     U=P^i(S),\quad V=P^i(T)
\]
for the primitive spaces, with the alternating or symmetric perfect pairings given by \(\int_X xy L^d\), and ordinary middle cup product on S and T. Restriction gives isometric injections
\[
                A:P\to U,\qquad C:P\to V.
\]
Indeed restriction followed by Gysin gives \(L^d\) and Gysin in degree \(i+2\) is injective by dual weak Lefschetz. Write \(\dagger\) for the adjoint for these pairings. The **transfer**
\[
                        J=C A^\dagger:U\longrightarrow V                \tag{1}
\]
identifies the two copies of P and kills the orthogonal complement of the fixed copy. We extend it by zero off the primitive middle. This prescription defines a single Kunneth class on \(S\times T\) of codimension i. It is fixed over the parameter field. It uses a cohomological inverse in its definition and is not assumed algebraic.

**Theorem 1.** Suppose the Lefschetz inverses on X at L in degrees strictly below i are algebraic. Then
\[
       B_i(X,L)\quad\Longleftrightarrow\quad
           J\text{ is a rational algebraic correspondence on }S\times T.
\]
Here \(B_i\) asks that the inverse to \(L^d:H^i(X)\to H^{2n-i}(X)\) be algebraic. There is no lower hypothesis to add for \(i=2\), by the classical degree and Picard inverses. In particular **B on a threefold is equivalent to algebraicity of (1) for two surfaces, one fixed and one over a geometric generic point of a pencil**, in every characteristic. In characteristic zero the analogous rational Betti class is a Hodge class by its construction. Neither full Hodge nor full Tate on products of surfaces is used to prove the equivalence.

### 1a. An ambient projection on cross correspondences

First recall the projectors available from the lower inverses. Remove lower Lefschetz strings in order of increasing bottom degree. On the remaining cohomology the compressed inverse in degree j is supported from degree \(2n-j\) to j by the degree range and has primitive image. If this compressed inverse is \(v_j\), the projectors onto each of the levels of that string are \(L^a v_j L^{n-j-a}\). This follows by applying the right power on degree \(j+2a\), where it kills the shorter strings and takes the prescribed level to the top. Their sum is removed for the next step. Hence there is a self-transpose algebraic projector Q on X acting in degree i as the primitive projector, with no support below i or above \(2n-i\). On S and T the lower inverses exist by restriction and Gysin. In lower degree j use restriction composed with the X inverse to \(L^{n-j}\) composed with Gysin, since the required middle adjustment is \(L^d\) by the projection formula. More explicitly this composite inverts the restricted \(L^{i-j}\) by testing on restrictions, which fill degree j by weak Lefschetz. Thus the entire primitive middle projectors on S and T are algebraic.

Let z be any rational correspondence of codimension i on \(S\times T\), compressed by those two primitive middle projectors, so that its class is in \(U\otimes V\) and its map is \(z:U\to V\). We claim that
\[
                           C^\dagger z: U\longrightarrow P              \tag{2}
\]
is algebraic on \(S\times X\), supported only in these degrees. Consequently **the ambient component \(CC^\dagger z\) on T is itself algebraic**. Here S could be any constant smooth i-fold equipped with an algebraic primitive middle projector.

To see this, first trace z down from a finite extension of the parameter field and divide by its degree. On geometric cohomology this averages conjugates, with inseparable multiplicities. Since (2) is between two constant spaces and C is invariant, its value is unchanged. All Tate twists in this assertion are constant since k is algebraically closed. Take closure to a rational cycle on \(S\times I\), where \(I\subset X\times\mathbf P^d\) is the total incidence of the d equations. It is a smooth connected complete intersection of dimension n for a general choice since the system \(L\boxtimes\mathcal O(1)\) is very ample, and Bertini and weak Lefschetz apply to all partial intersections. Smoothness of the geometric generic fiber and its partial sections follows as well, by general choice at one parameter and openness. Write \(t=c_1(\mathcal O(1))\).

After projection on S only the component with degree i on I is used. Since \(i<n\), weak Lefschetz on I writes this component as the restriction of
\[
                    \sum_{a\ge0} b_a t^a,\qquad
             b_a\in U\otimes H^{i-2a}(X).
\]
On the geometric generic fiber only \(b_0\) survives, restricted to T. The part of \(b_0\) in \(U\otimes P\) is thus precisely the tensor of (2), by the isometry and orthogonal string decompositions. In particular the averaged primitive tensor has no vanishing component on the second factor. This comes from weak Lefschetz on the total incidence and requires no computation of the monodromy group. No algebraicity of the individual \(b_a\) has been used.

Push the cycle instead from \(S\times I\) to \(S\times X\), along the proper projection of relative dimension zero in the dimension formula. As \([I]=(L+t)^d\), integration on the parameter projective space gives in this Kunneth component
\[
                        \sum_{a=0}^d {d\choose a}L^a b_a.
\]
Apply the primitive projector on S and Q on X. The total codimension i now forces degree i on X, and every term with \(a>0\) dies. The coefficient of \(b_0\) is exactly one. This is (2), from a rational cycle over k. The number of parameters d makes the pushforward have the desired codimension.

### 1b. Proof of the equivalence

If \(B_i\) holds, let F be the inverse to \(L^d\) compressed by Q. Its tensor is in \(P\otimes P\). Restricting the tensor to \(S\times T\) realizes J by the projection formula. In the other direction if J is algebraic, apply (2) to get the algebraic map \(b=C^\dagger J=A^\dagger\) from S to X, supported in the asserted pair of degrees. Its geometric transpose satisfies \({}^t b\,L^d=A\) on P. Thus \(b\,{}^t b\) inverts \(L^d\) there because \(A^\dagger A=1\). The use of geometric transpose includes the odd Kunneth sign. Equivalently test the defining equality for the adjoint by integration in the same order on both sides. Restore the lower string levels by the known inverses. On the level \(L^a P^{i-2a}\) the required inverse is \(L^a v_{i-2a}L^a\) for \(a>0\). This proves Theorem 1.

## 2. An exact intersection bound

This section uses the independent primitive inequality and the trace construction of *Defect.md*, Sections 1–4. It is separate from the proof of Theorem 1.

For z as in Section 1a put
\[
       a(z)=\operatorname{tr}_U(J^\dagger z),\qquad
       g(z)=\operatorname{tr}_U(z^\dagger z)
                        =(-1)^i\int_{S\times T} z^2 .
\]
The same convention is used for bilinear pairings. Indeed the geometric transpose acts by the adjoint of the middle pairings, and the supertrace is \((-1)^i\) times the ordinary trace in degree i. The compressed z is primitive for the sum of the two polarizations, since both individual Lefschetz operators kill it, so \(g(z)\ge0\) by the unconditional primitive inequality. Also \(a(z)\in\mathbf Q\) even without algebraicity of J, since it is the ordinary trace of \((C^\dagger z)A\) on P. This is an algebraic endomorphism supported on degree i and zero off P there, by (2) and the primitive projector on S. Use the supertrace formula. In particular its value can be computed by the ambient pushforward in Section 1a and algebraic intersections.

**Theorem 2.** Let \(h_i=\dim P\) and let \(\delta_i(X)\) be the Lefschetz defect. Then
\[
      h_i-\delta_i(X)
       =\max_{z\text{ as above}} (2a(z)-g(z))
       =\max_{g(z)>0}\frac{a(z)^2}{g(z)},                              \tag{3}
\]
with empty ratio maximum zero. Thus for \(h_i>0\) a **single** z with \(2a(z)-g(z)>h_i-1\) is necessary and sufficient for \(B_i(X)\). The second calculation is a trace inequality for cycles on a product of two i-folds. The first expresses the dimension missed by algebraic transfers even when all algebraic correspondences are allowed on that product over the geometric generic point.

Here are the specific inputs from the defect proof. There is a self-adjoint idempotent p on P of rank \(h_i-\delta_i(X)\). It is realized by \(F L^d\), where F is an algebraic tensor in \(P\otimes P\), with \(F={}^t F\) cohomologically. In particular it acts only on that primitive bottom. For every rational algebraic tensor \(b\in U\otimes P\) one has
\[
                         (1-p)b\equiv_{\rm num}0 .                       \tag{4}
\]
In fact the upper arrow \(L^d(1-p)\) on the primitive bottom, extended by zero on the other levels, is numerically zero by the construction of p as the unit in the numerical trace algebra. Hence the signed square of \((1-p)b\) with d copies of the sum polarization is zero, since only the term using all d on X contributes. This class is primitive since one further copy kills it by the separate primitive conditions. The equality assertion of *PrimitiveEquality.md* (equivalently Theorem A in *Primitive intersections of algebraic cycles in arbitrary characteristic*) proves (4).

Let \(J_p=Cp A^\dagger\), algebraic by restriction of F to \(S\times T\). Its squared norm is the rank of p. For any z,
\[
  \operatorname{tr}_U((J-J_p)^\dagger z)
    =\operatorname{tr}_{P}((1-p)(C^\dagger z) A)=0
\]
by (2), (4) and the signed trace formula. This computation uses (4) only on an actual rational algebraic correspondence from S to X. Thus
\[
           2a(z)-g(z)=\operatorname{rk}p-g(z-J_p).
\]
The maximum is attained at \(J_p\). Optimizing over rational multiples, including the zero-norm case by polarization, proves (3). The actual transfer J has trace norm \(h_i\), so (3) also recovers the obstruction to its algebraicity. It is not necessary to know an algebraic representative of p in order to test the strict inequality.

## 3. The primitive tensors of a net

We now use two moving points on the **same** section. Take a general net, i.e. a projective plane of sections of a sufficiently high very ample power M on a smooth connected projective \(X^n\), \(n\ge3\). Write \(L=c_1(M)\), let Y be the geometric generic member, and \(m=n-1\). For \(0\le j\le m\), denote by \(P_X^j,P_Y^j\) the primitive spaces for these classes. Write
\[
              U_j:P_X^j\longrightarrow P_Y^j
\]
for restriction. It is an isometry for the corresponding Lefschetz pairings and an isomorphism for \(j<m\), using weak Lefschetz and the same primitive check as before. For \(j=m\) write \(P_Y^m=U_m P_X^m\oplus E\), with E the vanishing space. Its dimension is positive for sufficiently high powers, since by adjunction and the Euler characteristic formula from the self-intersection of the diagonal, \(\Delta_Y^2=\int_Y c_m(T_Y)\), the middle Betti number has positive leading term of degree n in the power, while the others are bounded by weak Lefschetz and duality.

Write \(R_j(X)\) for the rational vector space of the projections of the classes of rational codimension-j cycles on \(X^2\) to \(P_X^j\otimes P_X^j\), using cohomological primitive projection in each factor. It can also be viewed as an operator space using the pairing of the primitive bottom. No lower inverse is required just to define the space. Use \(R_j(Y)\) in the same way. A superscript \(\Gamma\) means the invariant part for the absolute Galois group of the parameter function field over k.

**Theorem 3.** In these notations
\[
 \begin{split}
             R_j(Y)&=(U_j\otimes U_j)R_j(X) \qquad (j<m),\\
             R_m(Y)^\Gamma
                   &=(U_m\otimes U_m)R_m(X)\ \oplus\
                                    \mathbf Q\,1_{P_Y^m}.               \tag{5}
 \end{split}
\]
Here the last summand denotes the identity tensor on the whole primitive middle. This calculation is independent of the primitive sign theorem. Only the middle assertion takes invariants. Its reverse inclusion comes from ordinary restriction and the diagonal, as does the reverse inclusion in lower degrees.

### 3a. The identified-pair calculation

Write \(s_0,s_1,s_2\) for generators of the net, Z for their smooth common base of dimension \(n-3\), and \(f:X\setminus Z\to\mathbf P^2\) for their values. Consider
\[
 R=\{(x,y)\in(X\setminus Z)^2:x\ne y,\ f(x)=f(y)\}.
\]
For general choice it is smooth of dimension \(2n-2\) if nonempty. For \(0\le a\le n-2\) the cohomology classes of codimension-a cycles on R lift to classes in \(H^{2a}(X^2)\). This last assertion does **not** claim that the lifts are algebraic.

Here is a self-contained secant calculation. On the ordered distinct-pair open of \(X^2\), take the bundle W of points of the secant lines other than the two endpoints. It is a punctured line bundle whose Euler class is \(L_1-L_2\) up to sign. For high M its map to the embedding projective space is quasi-finite and immersive on tangent spaces. Indeed separation of schemes of length at most four excludes intersections of distinct secants away from their endpoints. Separation of first jets at two distinct points gives independent affine tangent spaces to the two cones, which proves the differential assertion since both coefficients are nonzero. Use relative Serre vanishing over the projective Hilbert schemes for lengths at most four for the first separation, and for length \(2(n+1)\) for the two first infinitesimal neighborhoods in the second. These are different length requirements.

Cut W by the three general hyperplanes specified by the net. These sections and all intermediate cuts are smooth of the expected dimensions by the incidence dimension count for the unramified map, in all characteristics. This count includes pairs over the square of the common base off its diagonal since the cuts take place on the full W. Away from pairs in \(Z^2\) the final section is isomorphic to R, by solving for the unique nonzero ratio of the two evaluations. Cases with exactly one evaluation zero do not occur. Deligne's quasi-finite weak Lefschetz theorem (Katz, *Affine cohomological transforms, perversity, and monodromy*, Appendix, Corollary A.5) gives an isomorphism from the cohomology of W in degrees below \(2n-2\) to that of the final section. Apply it successively to a general flag. The successive source dimensions are \(2n+1,2n,2n-1\), giving isomorphisms in degrees strictly below \(2n,2n-1,2n-2\) respectively. General choices may be taken over k by constructibility and generic base change. Moreover \(H^{2a}(X^2)\to H^{2a}(W)\) is surjective. In fact the degrees through \(2a+1\le2n-3\) are unchanged on deleting the diagonal, and the Gysin sequence of the punctured bundle reduces the claim to injectivity of \(L_1-L_2\) from degree \(2a-1\) to \(2a+1\). This follows by conjugating \(L_1+L_2\) by \((-1)^{\lfloor j/2\rfloor}\) on the second factor of degree j, then using hard Lefschetz. Close the cycles on R in the final smooth section and apply these facts. This proves the claim.

### 3b. Removing the extra terms

We use the stratified projective bundle procedure familiar, for example, from Fu–Laterveer–Vial (appendix jointly with Shen), *The generalized Franchetta conjecture for some hyper-Kähler varieties*, Proposition 5.2. The feature requiring a separate calculation here is the stratum of distinct points identified by the net. Below the middle the primitive tensor projected from any cycle is invariant, as all the cohomology concerned comes from X. At the middle take a cycle with invariant primitive projection. Normalized field trace of the cycle leaves its projected tensor unchanged. Spread the resulting cycle to the two-point incidence over the net. On the open of pairs with independent evaluations the incidence is isomorphic to that open in \(X^2\), as two independent equations in the parameter plane have one solution. Its cycle there extends to a cycle b of codimension j on \(X^2\). After subtracting the restriction of b, Chow localization leaves terms above coinciding evaluations, the diagonal and pairs with a base point. One can do the subtraction on the open of smooth members, where the total two-point family is smooth and pullback of b is defined. All assertions are on the geometric generic fiber.

Work first with distinct pairs avoiding Z. The residual incidence above R is the restriction of a projective line bundle over R, of codimension one in the total. By the projective bundle formula and localization its contribution comes from cycles of codimension \(j-1\) on R plus terms carrying a parameter hyperplane class. The latter restrict to zero on the geometric generic fiber. With \(a=j-1\) Section 3a shows that the remaining contribution on this open of \(Y^2\) is the restriction of
\[
                             (L_1+L_2)\psi,\qquad
               \psi\in H^{2j-2}(X^2).                                  \tag{6}
\]
For \(j=0\) the contribution is absent. To verify (6) without asserting smoothness of a geometric fiber of the incidence over R, work over the open of smooth members. On the indicated distinct-pair open the total incidence and the projective bundle stratum are smooth. The latter is the inverse image of the relative diagonal in the square of the universal hyperplane in the evaluation plane over the parameter plane. The diagonal is Cartier of class \(h_1+h_2-t\), with \(h_i\) the two evaluation hyperplanes and t the parameter hyperplane. Indeed the two evaluated lines in the rank-two evaluation kernel are proportional exactly where their wedge in its determinant \(\mathcal O(-1)\) vanishes. Scheme-theoretically equality of the two points inside the common line is equality inside the plane. Locally in plane coordinates the two differences have independent differentials along R since R is smooth of codimension two there. The common hyperplane equations on the incidence impose one independent linear combination of the differences, leaving the other as a local parameter transverse to the stratum. Equivalently the pullback diagonal is the smooth restricted projective bundle over R, so it has multiplicity one. On the geometric generic fiber its class is \(L_1+L_2\) under the evaluation map. The projection formula on the smooth total open applies to the lifted class \(\psi\). Restrict to the geometric generic point to obtain (6).

Now restore the diagonal on \((Y\setminus Z)^2\). Its codimension is m, so by purity this adds nothing below m and at most a coefficient-field scalar \(\lambda\) times the diagonal at m, since the open diagonal is connected. It would be premature to declare this scalar rational since the lifts in (6) were cohomological. We verify rationality below.

Finally terms supported over a base point give nothing in the primitive pair. Indeed Z has codimension two in Y, and the kernel of restriction in degree j is the Gysin image of \(H^{j-4}(Z)\) by purity. This latter space is all restricted from X by weak Lefschetz since \(j-4<n-3\), with negative degrees zero. Its Gysin image is in \(L^2 H^{j-4}(Y)\). On the product use Kunneth and the kernel of a tensor product of linear maps. This proves the assertion about those supports. Similarly (6) has zero doubly primitive projection since at least one factor carries L.

To finish the middle statement, let F be the actual rational algebraic correspondence on Y after normalized field trace. We have shown that the matrix of its action, compressed to the entire primitive middle, is a map supported on \(U_m P_X^m\) plus \(\lambda\) times the identity. In particular
\[
                       (F-\lambda)E\subset L H^{m-2}(Y).
\]
Here and in this inclusion F denotes the cohomology action, with no algebraicity assumption on the compression. Put \(e=\dim E\) and let B bound the sum of all other Betti dimensions, including the fixed middle. One B works for all high powers by weak Lefschetz and its dual. Take M high enough that \(e>4B\). The eigenspace in degree m at \(\lambda\) has dimension at least \(e-B\). If \(\lambda=0\) there is nothing to prove. Otherwise use the rational function
\[
        \prod_j\det(1-tF|H^j(Y))^{(-1)^j}.
\]
It belongs to \(\mathbf Q(t)\), since its Taylor coefficients are rational by all power supertraces and it is rational over \(\mathbf Q_\ell\). For the last descent, a linear recurrence for the rational sequence of coefficients over the larger field can be solved over the rationals with the same bounds on order and initial exceptions, by the finite rank of the coefficient equations. Thus its nonzero roots and poles occur in full rational conjugacy orbits with equal multiplicities. At \(t=1/\lambda\) the absolute order is at least \(e-2B\) after cancellations. At any distinct point not zero or infinity it is at most \(2B\), since the total dimension left outside that eigenspace is at most \(e+B-(e-B)=2B\). Hence \(\lambda\) is rational. This proves (5).

## 4. Reading the defect on one moving square

Here are consequences of Theorem 3. The two equivalences of inverse and projector conditions use (5) directly. Quantitative defect conservation and the residual numerical statement additionally use the inputs of Section 2.

* If \(j<m\) and \(B_{<j}(X)\) holds then \(B_{<j}(Y)\) holds, by restriction and Gysin as in Section 1. The primitive tests defining the defect are **exactly** the projected algebraic tensors in (5), since compression by the complementary string projector on both factors leaves only bidegree \((j,j)\) in codimension j. Via the isometry \(U_j\), their traces and squared norms are identical. Thus
\[
                              \delta_j(Y)=\delta_j(X).
\]
In particular for \(j\le n-2\), \(B_{\le j}(X)\) is equivalent to \(B_{\le j}(Y)\), without any sign theorem. Indeed induct on the degree, using the lower inverses to compress. On either side the inverse in the next degree is algebraic exactly when the primitive identity belongs to the projected space. Under (5) these identities correspond by the isometry. Iterating nets down to dimension \(j+1\) needs two independent parameters per step.
* For \(j=m\), under \(B_{<m}(X)\), the orthogonal projector onto the fixed primitive middle on Y, extended by zero elsewhere, is algebraic **if and only if** \(B_m(X)\) holds. Indeed it is invariant, and (5) forces the scalar to be zero by its action on E. Hence the full primitive inverse comes from X by algebraic compression. Conversely restrict that inverse. Equivalently one can ask for the vanishing projector since the whole primitive projector is algebraic.
* Still assume \(B_{<m}(X)\). There is an obstruction even at the level of invariant numerical endomorphisms. Let p be the primitive idempotent of Section 2 for \(i=m\), and let \(p_Y=U_m p U_m^\dagger\). This is algebraic and invariant by restriction of the partial inverse. On the residual projector \(R=1_{P_Y^m}-p_Y\), the invariant algebra of primitive endomorphisms induced by rational algebraic cycles, compressed by R and taken modulo numerical equivalence, consists exactly of rational scalars on R. Indeed each fixed tensor in (5) other than the identity comes by restriction of an algebraic primitive tensor on X. Applying \(1-p\) in one factor kills it numerically by the pure-tensor identity (11) of *Defect.md*. A numerical vanishing over k persists after extending algebraically closed fields. Spread any complementary test and specialize it to a k-point of an integral parameter open, where the intersection degree is the same. Pullback then preserves numerical equivalence by the projection formula. The projector R is numerically nonzero by its signed trace, since
\[
                     \operatorname{rk}R=\dim E+\delta_m(X).
\]
Here invariance refers to the cohomological action before passage to numerical classes. One obtains the same numerical invariant space by taking invariants afterwards, since each cycle is defined over a finite extension and averaging is possible. Consequently failure of the last inverse would force a numerical summand with only scalar endomorphisms over the parameter field to contain **both** the vanishing space and a positive-dimensional constant summand in its cohomological realization for the chosen lift. This is not a conclusion that any such failure occurs.

For comparison see Kleiman's classical inheritance of B by hyperplane sections, Ramón-Marí, *On the Lefschetz standard conjecture*, arXiv:math/0703005, §7.4 Proposition 7.9 for the forward vanishing-projector implication on pencils, and Wang, *The standard sign conjecture and Lefschetz inverses on the square*, DOI 10.5281/zenodo.25234082, on two-point spread for a section of the square. The transfer in Section 1 uses only a single moving point on X with d parameters, and Section 3 uses a net on X itself. Neither construction requires a sign projector on X. The theorems give tests for general inverses. They do not assert algebraicity of the transfer in all cases.

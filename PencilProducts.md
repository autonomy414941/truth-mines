# Lefschetz inverses on generic cuts with one parameter per equation

## 1. Main theorem

Let \(X^n\) be smooth projective connected over an algebraically closed field k of arbitrary characteristic. Take a very ample class L generating simultaneous first jets at any two distinct points. Any \(L=mL_0\) for \(L_0\) very ample and \(m\ge3\) suffices. Use rational algebraic cycles and geometric rational etale cohomology at an invertible prime, omitting Tate twists. Write \(B_{\le i}(X,L)\) for the existence of algebraic inverses to \(L^{n-j}\) from degrees \(2n-j\) to j for all \(j\le i\).

Fix \(1\le r<n\), \(P=\mathbf P^r\). Use r equations
\[
             \sum_{a=0}^r t_a s_{ba}(x)=0,\qquad 1\le b\le r,            \tag{1}
\]
where the \(s_{ba}\) are general sections of L over k. Let Y be the geometric generic complete intersection of dimension \(n-r\), over \(\overline{k(t_1,\ldots,t_r)}\) in affine coordinates. Put \(l=L|_Y\). Throughout,
\[
                              0\le i<n-r.
\]

**Theorem A.** For (1) one has
\[
                    B_{\le i}(Y,l)\quad\Longleftrightarrow\quad
                    B_{\le i}(X,L).                                     \tag{2}
\]
This includes a general **pencil** when \(r=1\). It holds on a nonempty open of choices of the coefficients over k, with no uncountability hypothesis. Lower-degree Lefschetz inverses are not assumed in (2).

**Theorem B.** Assume the lower inverses in degrees strictly below i on X. Identify the primitive spaces \(P_X^i,P_Y^i\) and their pairings by restriction. Let \(\mathcal R_i(X)\) be the rational algebra of endomorphisms of \(P_X^i\) corresponding, via the pairing, to primitive tensors in \(H^i(X)\otimes H^i(X)\) represented by rational algebraic cycles of codimension i on \(X^2\). Define \(\mathcal R_i(Y)\) likewise. No identity element is assumed. Put \(d=n-i,\ s=d-r>0\) and \(m=\lceil d/s\rceil\). Then
\[
            \mathcal R_i(Y)^m\ \subseteq\ \mathcal R_i(X)\
                                    \subseteq\ \mathcal R_i(Y),          \tag{3}
\]
where the power means the span of all products of the stated length. Here \(2\le m\le r+1\), and \(m=2\) whenever \(d\ge2r\). Consequently every idempotent over Y already occurs over X, the quotients by the radicals of the trace pairings are isomorphic, and the largest attainable idempotent ranks agree. In particular the Lefschetz defects \(\delta_i\), defined as the primitive dimension minus this largest rank, are equal. Over characteristic zero the two algebras themselves are equal.

In applications one first cuts down to dimension \(i+1\) using \(r=n-i-1\) parameters (no cut if \(r=0\)). Then apply *A single smooth subvariety detects a Lefschetz inverse*, Theorem 1, to that variety. This gives the following consequence.

**Corollary.** Assuming the lower inverses on X, for \(2\le i<n\), \(B_i(X)\) is equivalent to a single smooth i-fold on a smooth \((2i+1)\)-fold having the same cohomology class as a prescribed rational multiple of an ample \((i+1)\)-st power. It is already numerically equal to that multiple. This can be done over an algebraic closure of a purely transcendental extension of k of degree of transcendence \(n-i\). In particular on any n-fold, \(n\ge3\), the test for degree two is a single surface on a fivefold over \(\overline{k(t_1,\ldots,t_{n-2})}\), without any lower assumption. The surface need not be defined over k in this shortened construction.

The direct construction on the original square uses \(2(n-i)-1\) parameters and keeps the center over k. Here the lower-dimensional preliminary cut reduces the parameter count. Positive integral rescaling of the original very ample class has no effect on the inverse assertions or the spaces of primitive tensor endomorphisms, since the pairings change by rational scalars.

### Background and strategy

The closest pencil precedent is J. J. Ramón-Marí, *On the Lefschetz Standard Conjecture*, arXiv:math/0703005, Main Theorem and Section 7.3. There full B on the generic fiber of a Lefschetz pencil satisfying condition (A) gives inverses through degree \(n-2\) on X. This includes the corresponding reverse implication for \(r=1,\ i=n-2\) with those hypotheses. The present proof needs only the specified initial range, treats r simultaneous equations over \(\mathbf P^r\), and recovers products of arbitrary primitive tensors, including the trace quotient and rank statement. It uses no Lefschetz singularity, tameness or monodromy condition on the family.

Inheritance of B by smooth hyperplane section is classical. For the full independent systems the reverse implication in (2) follows by two-point spread, since a degree-i tensor is below the diagonal codimension and parameter hyperplanes vanish on the generic fiber. This argument by projective bundles on pairs no longer applies directly for (1). The relative square over P can even be singular. A cohomology lifting argument on this square, with a controlled error in one factor, gives an algebraic sum of intermediate Lefschetz arrows. Composing these recovers the primitive tensor products in (3). We never have to claim that a low-degree cohomological lift from the relative square is algebraic.

## 2. The relative square

Set \(I\subset X\times P\) equal to the total incidence (1). It is a smooth connected complete intersection of dimension n for general coefficients, by Bertini and weak Lefschetz for the very ample class \(L+t\) with \(t=c_1(\mathcal O_P(1))\). The geometric generic fiber Y and all its partial cuts are also smooth connected, by general choice over one parameter and openness. In
\[
              W=X^2\times P,\qquad \dim W=2n+r,
\]
write \(F_1,F_2\) for the two copies of \(I\times X\), letting the equations apply to the first or the second X. Set \(F=F_1\cap F_2=I\times_P I\).

Take L high enough to generate arbitrary first jets simultaneously at two distinct points. For \(L=mL_0,\ m\ge3\), embed by \(L_0\). To prescribe one jet and kill the other, multiply a linear form by the square of a linear form vanishing at the other point and nonvanishing at the first, and for higher degrees by an additional factor nonvanishing at both points. At the first point multiplication by this fixed unit is invertible on jets. Interchange the two points and add. For a fixed point and parameter, being a fiber-critical point costs at least \(r+(n-r+1)=n+1\) linear-value and determinantal conditions. Indeed evaluation of the sections in (1) at that parameter gives all first jets, and the r differentials in n variables must have rank below r. The locus of critical points on I therefore has dimension at most \(r-1\). For two distinct points at the same parameter the two counts are independent, giving dimension at most \(2n+r-2(n+1)=r-2\). These bounds hold on a nonempty open in the affine coefficient space A. For the count away from the diagonal, take the closure of the critical-pair incidence in \(A\times X^2\times P\) before applying upper semicontinuity for the proper projection to A. Closure does not increase the dimension of the incidence. Components not dominating A are discarded along with their proper images.

Outside pairs of critical points F is smooth of dimension \(2n-r\), since the smooth projection at one point can be base-changed along the other copy of I, itself smooth. Every component of the zero scheme of the \(2r\) equations has dimension at least \(2n-r\), so none can be supported on the exceptional set of dimension at most \(r-1\). The equations have the expected codimension everywhere, making F a local complete intersection. The singular set S has dimension at most \(r-1\). In particular, even for a pencil with isolated singularities on the total square, we have
\[
                         H^{2i}(F)\simeq H^{2i}(F\setminus S).           \tag{4}
\]
Indeed the constant complex shifted by \(2n-r\) on F is in perverse degrees at least zero by the local complete intersection bound. This follows also by restricting from W through the equations, shifting by \([-1]\) at each step, using the affine open localization triangle. Exceptional restriction to S retains the lower bound. The ordinary cohomology sheaves of the result vanish below \(-\dim S\) by perverse support and dimension. Hence
\[
                       H_S^q(F)=0\quad(q<2n-2r+1).
\]
This suffices since \(2i+1<2n-2r+1\). These are the usual perverse bounds of BBD, Chapters 2 and 4. No smoothness of the entire relative square is assumed.


## 3. The lifting calculation

We claim that
\[
           H^{2i}(F_1)\oplus H^{2i}(F_2)\longrightarrow H^{2i}(F)        \tag{5}
\]
is onto, where the map adds the restrictions. To see this, put \(U_j=W\setminus F_j\), so \(U_1\cup U_2=W\setminus F\). Each \(U_j\) has an r-open cover by inverting one equation. On \(U_1\cap U_2\) use the double Cech complex from the two covers, with degrees \(0,\ldots,r-1\) in each direction. This is a resolution by ordinary cohomology of intersections indexed by a nonempty set of equations on each side. It can be obtained by applying the two cover resolutions successively. Each of those intersections is affine. The sum of the inverted divisors has positive coefficients of \(L_1,L_2,t\), and the intersection is the complement of that ample sum. Affine vanishing gives
\[
                H^a(U_1\cap U_2)=0\quad (a>2n+r+2r-2).
\]
By duality on this smooth open, \(H_c^a(U_1\cap U_2)=0\) for \(a<2n-r+2\). Thus both adjacent groups needed in compact support Mayer–Vietoris vanish and
\[
            H_c^{2i+1}(W\setminus F)=
                         H_c^{2i+1}(U_1)\oplus H_c^{2i+1}(U_2).
\]
In the same way the one cover on \((X\times P)\setminus I\) gives compact support vanishing below \(n+1\). Hence the images of the two summands in \(H^{2i+1}(W)\) have Kunneth degree at most \(2i-n\) on the respective free X factor. These two supports are disjoint since
\[
                       2(2i-n)+2r < 2i+1.
\]

Now take a class on F. The two components of its localization boundary have zero image in \(H^{2i+1}(W)\) separately by disjointness. Lift each to the cohomology of the corresponding \(F_j\) by localization. Naturality shows that subtraction of the restrictions of these two lifts leaves a class from W, also in the image of (5). This proves the claim.

In particular a lift via (5) may be written as a sum of an ambient class
\[
                        \sum_{\nu=0}^r t^\nu\psi_\nu,\quad
              \psi_\nu\in H^{2i-2\nu}(X^2),                              \tag{6}
\]
and terms on \(F_j\) of free degree at most \(2i-n<i\). Indeed for higher free degree the I factor has degree below n, where weak Lefschetz identifies it with the cohomology of \(X\times P\). Terms of negative degree are zero. This description is at the level of cohomology only.

## 4. Primitive tensors and integration

We detail the primitive compression used in the proof. Suppose the inverses on X are available in degrees \(j<i\). Removing the entire Lefschetz strings starting below i gives a self-transpose algebraic projector Q commuting with L. For instance, at stage j the inverse of \(L^{n-j}\) compressed by the projector onto the remaining strings has only the remaining endpoint \(2n-j\) as source and j as target. Denote this map by \(v_j\). By hard Lefschetz and primitive decomposition it is precisely the inverse between the two ends of the primitive string, zero elsewhere. The projector to subtract is
\[
                         \sum_{a=0}^{n-j} L^a v_j L^{n-j-a}.
\]
The string is self-dual for Poincare pairing and \(v_j^t=v_j\). Indeed on the two relevant top inputs \(L^{n-j}x,L^{n-j}y\), either side of adjointness is \(\int x L^{n-j}y\). The even power operator can be moved past x without switching x and y, also for odd j. All other blocks vanish by orthogonality and degree. The same construction works in degree zero and on a zero-dimensional primitive space. No projector onto just degree i is needed.

Identify tensors with correspondences by pullback, cup product and integration in the first variable. Thus a primitive tensor v for X acts only from \(L^dP_X^i\) to \(P_X^i\), with \(d=n-i\). Its corresponding endomorphism p is
\[
                              v(L^d x)=p x.
\]
This convention includes the cup product sign for odd i. Composition \(v L^d v'\) represents \(pp'\), so \(\mathcal R_i(X)\) is an algebra. The analogous pairing on Y agrees by the projection formula and \([Y]=L^r\), and ordinary weak Lefschetz identifies primitive spaces in each degree up to i. Indeed they are the orthogonal complements of the images of the preceding degrees under multiplication by L for the respective Lefschetz pairings. Restriction therefore gives \(\mathcal R_i(X)\subseteq\mathcal R_i(Y)\). The same primitive tensors for the lower inverses also restrict, giving the lower inverses on Y by restoration of the strings.

Take a rational algebraic primitive tensor on Y, representing \(p\in\mathcal R_i(Y)\). Spread its rational cycle to F. More precisely, take a finite field of definition over \(k(P)\), push forward from it and divide by its degree, then take closures of the components on F. The chosen cycle class is pure of Künneth type \((i,i)\) in \(P_Y^i\otimes P_Y^i\). Each conjugate class is the original one by weak Lefschetz and constancy of degree i. No constancy of all of \(H^{2i}(Y^2)\) is required. The inseparable part contributes its degree, by purely inseparable base change of cycles or by the degree formula. Thus the resulting cycle \(\Gamma\) of codimension i on F has the desired geometric generic class. Shrink to a nonempty parameter open avoiding the image of S, with smooth projective family and all dominating cycle components flat, removing the images of vertical components. The cycle class there restricts to that of the geometric generic fiber by smooth base change and compatibility of flat cycle classes (SGA 4½, *Cycle*). Inseparable base changes count lengths as in Fulton, *Intersection Theory*, Section 1.7. By (4) its cohomology on the smooth open extends uniquely to \(H^{2i}(F)\). Decompose that class by (5) and (6).

When restricted to the geometric generic fiber every nonambient term still has free degree below i. The \(t\)-terms vanish. Hence the \(i,i\) component of \(\psi_0\) is exactly the original tensor v on X under the cohomological identification. This uses the full isomorphism on degree i and the fact that the \(i,i\) component is unaffected by other degrees.

Push \(\Gamma\) into W. On the smooth open \(W\setminus S\) its class is computed by the ordinary Gysin map from \(F\setminus S\). For the ambient part this multiplies (6) by
\[
                          (L_1+t)^r(L_2+t)^r .
\]
For the lift from \(F_j\) this multiplies it on \(F_j\) by \((L_{\rm free}+t)^r\), then pushes from \(F_j\) to W. This follows by the projection formula for the regular cut of F inside \(F_j\), followed by that for \(F_j\) inside W. The pushforward from \(F_j\) to W acts as the identity on the free X factor. Thus it preserves the bound on that degree before the displayed multiplication. These formulas extend to W. In fact \(\operatorname{codim}_W S\ge 2n+1\), so restriction from W is injective in degree \(2i+4r<2(2n+1)\) by stratification and purity.

Integrate over P and apply Q on both X factors. A free X factor of degree below i multiplied by any power of L is killed by Q. This eliminates all nonambient terms, all \(\nu>0\) terms of (6), and all components of \(\psi_0\) other than the \(i,i\) term. Taking the coefficient of \(t^r\) in the remaining product gives the algebraic correspondence
\[
                   G(p)=\sum_{a=0}^r\binom ra^2 L^a v L^{r-a}.            \tag{7}
\]
Here the powers on the left act on the output and those on the right on the input. Algebraicity of (7) follows from the pushforward of the cycle and the two algebraic compressions. Algebraicity of v on X was never used.

## 5. Products, inverses and trace

For \(x\in P_X^i\) the action in (7) is
\[
          G(p)L^{d-r+a}x=\binom ra^2 L^a p x\quad (0\le a\le r).
\]
It vanishes on the other levels and strings. With \(s=d-r,\ m=\lceil d/s\rceil\), put \(e=ms-d\), so \(0\le e<s\). Consider the algebraic product
\[
                      G(p_1)L^e G(p_2)\cdots G(p_m).
\]
Apply the \(m-1\) rightmost maps G to level d. Each lowers the current level by s, leaving \(d-(m-1)s=s-e\) immediately before \(L^e\). This is positive, and all the preceding inputs are at least s. The final G acts on level s and reaches zero. The total lowering is d, so every smaller initial level is killed. The top-to-bottom map is
\[
                \left(\prod_{j=1}^{m-1}\binom r{d-js}^2\right)
                                    p_1 p_2\cdots p_m .
\]
The binomial indices \(d-js\) range from r down to \(s-e\), and the last step contributes 1. This also works for \(e=0\), for \(s=1\) and for \(m=2\). Division by the indicated positive integer proves (3). Taking all entries equal to an idempotent recovers that idempotent. In particular, if the inverse exists on Y along with the lower inverses, compression supplies the primitive identity, and its recovery on X gives the remaining inverse there. To restore the inverses on the already removed strings, use the matrix units between their levels \(L^a v_j L^{n-j-b}\), mapping level b to level a. This proves the equivalence inductively starting with the empty set of lower assumptions, and proves the assertion on defects.

Here are details for the trace statement, since no rational finite-dimensionality of the space of cohomology classes of rational cycles is required. In either algebra R, the traces \(\operatorname{Tr}(pq)\) are rational by categorical trace on the degree i actions of the compressed correspondences and the known parity. Write K for the radical of this pairing. It is an ideal and \(R/K\) is finite-dimensional over the rationals since all rational pairing matrices have rank bounded by \((\dim P^i)^2\) over the coefficient field, hence also over the rationals. For \(z\in K\), traces of \(z^m\) vanish for \(m\ge2\), so z is nilpotent by Vandermonde on the nonzero eigenvalues. It follows that every element nilpotent modulo K is nilpotent in R.

The quotient has no nonzero nilpotent ideal. A lift of an element of such an ideal, multiplied by any element of R, would be nilpotent and hence have trace zero, putting the lift in K. Thus the finite quotient is semisimple, including when R is nonunital. Indeed the Jacobson radical of the finite-dimensional unitization of \(R/K\) maps to zero in the scalar quotient, hence is a nilpotent ideal inside \(R/K\) and vanishes. Then \(R/K\) is an ideal in a semisimple algebra. In particular it equals each of its positive powers. By (3) the image of \(\mathcal R_i(X)\) in the quotient for Y is therefore the entire quotient. The kernel is precisely the trace radical for X by this surjectivity and compatibility of the two pairings. This proves the trace assertion.

In characteristic zero the trace pairing on \(\mathcal R_i(Y)\) has zero radical. One may descend the varieties, the polarization and the finitely many cycles in any given test to a finitely generated subfield, embed in the complex numbers and compare with Betti cohomology. Primitive tensors of rational cycles are Hodge tensors. Transposition on the factors gives the adjoint for the Lefschetz pairing, which on these morphisms is the adjoint for the positive Hodge metric by the Hodge–Riemann relations. Explicitly a tensor \(a\otimes b\) acting by \(x\mapsto (x,a)b\) has adjoint \((-1)^i b\otimes a\). This is exactly the geometric flip, since graded commutativity gives \(\tau^*(a\otimes b)=(-1)^{i^2} b\otimes a\). The induced endomorphism of the primitive Hodge structure commutes with the Weil operator, so \(\operatorname{Tr}(p^\dagger p)>0\) for \(p\ne0\). The adjoint belongs to the same algebra by transposition of cycles. Consequently (3) is equality in this case.

## 6. Scope

The hypotheses use high sections for two-point first jets and Bertini. In fact the argument works whenever both the stated smoothness of I and the geometric generic partial cuts, and the dimension bound \(\dim S\le r-1\) with the expected complete intersection dimension, are verified. Neither a classification of singular fibers nor a monodromy-density theorem is needed. For the corollary use the established test on the resulting \((i+1)\)-fold, where the fixed-center linear family is a pencil. The rational cycle defining its center is chosen over the algebraic closure of the first parameter field. Adjoining the pencil parameter and taking an algebraic closure gives the claimed field. Degree zero and one inverses are classical by the degree and Picard correspondences. The corollary is an equivalence with a specified case of equality of numerical and homological classes, and does not assume such equality.

For the standard background see Kleiman, *The Standard Conjectures* (1994), Beilinson–Bernstein–Deligne, *Faisceaux pervers* (1982), and the usual affine vanishing, purity, base change, duality and weak Lefschetz theorems for etale cohomology. The companion fixed-center argument is used only for the corollary.

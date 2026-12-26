# Restriction of defective classes in odd dimension and a scalar alternative on fivefolds

*Paper proof. All cohomology and Chow groups are rational. We work over the complex numbers.*

## 1. The fivefold statement

Let \(X\) be a smooth connected projective fivefold and \(H\) any very ample class. Take the geometric generic member \(Y\) of its complete system. Write \(A^j\) for the subspace of \(H^{2j}(X,\mathbf Q)\) consisting of classes of algebraic cycles. Put
\[
 K=\{x\in H^4(X,\mathbf Q): Hx\in A^3,\ \int_X Hx\,A^2=0\},
 \qquad B(x,y)=\int_X Hxy.
\]
Thus \(H K\) is exactly the space of cohomology classes of numerically trivial surfaces. Its vanishing is standard conjecture \(D^3(X)\).

For \(\epsilon={\rm rat},{\rm alg}\), let \(R_\epsilon\subset A^3\) be the space of classes having **some cycle representative** whose restriction to \(Y\) is zero modulo the indicated equivalence with rational coefficients. This is an existential assertion about representatives. In particular no equivalence relation finer than homological equivalence is being imposed on a cohomology class itself.

**Theorem 1.** There is an orthogonal decomposition
\[
              A^3=H A^2\oplus H K
\]
for the form transported from B. The form B on K is positive definite. Let \(p:A^3\to K\) be projection followed by division by H.

1. For each \(\epsilon\) there is one rational divisor class \(v_\epsilon\) on X such that
\[
   v_\epsilon K\subset R_\epsilon,\qquad
   p(R_\epsilon)=p(v_\epsilon K).
\]
The operator \(x\mapsto p(v_\epsilon x)\) on K is self-adjoint positive semidefinite. It is a sum of operators obtained from individual families of cycles, described below. In the rational case the individual operators have rank at most one.
2. If the Picard number is one, **either** \(p(R_\epsilon)=0\) **or** \(HK\subset R_\epsilon\). In particular \(HK\cap R_\epsilon\) is zero or the whole space \(HK\). If \(p(R_{\rm rat})\ne0\), then \(\dim K=1\).
3. For Picard number one, the only way a single horizontal family as in Section 3 can give a nonzero height on K is by inducing a positive scalar multiple of B. A vertical family gives a nonnegative scalar multiple of B of rank at most one. The scalar for each family is obtained from the diagonal coefficient of an **algebraic cycle**, with no inverse Lefschetz correspondence.

There is no lower bound on the degree, beyond very ampleness. A separate quadratic restriction argument excludes nonzero vertical operators when \(H\) is at least the second power of a very ample line bundle. We do not need that result here. Section 6 gives an unconditional version in every odd dimension. None of the results presupposes that defects exist.

The primary issue here is one codimension *above* the range in which weak Lefschetz gives control. On a fivefold every class in \(HK\) restricts to a homologically trivial class on Y. Indeed \(H^2x=0\) as shown below, and \(H^6(Y)\to H^8(X)\) is injective by dual weak Lefschetz. Thus the question about algebraic equivalence is a question about one-cycles in a Griffiths group, with a choice of ambient representative.

## 2. Setup in odd dimension

Use \(n=2r-1=\dim X\), \(r\ge2\), and set
\[
 V=\{x\in H^{2r-2}(X,\mathbf Q):Hx\in A^r\},\quad
 K=V\cap (A^{r-1})^{\perp_B},\qquad B(x,y)=\int_X Hxy.
\]
Hard Lefschetz makes \(H:V\to A^r\) an isomorphism. All of V is of Hodge type \((r-1,r-1)\), by the same isomorphism on the full cohomology with a Tate twist. We use the definitions of \(R_\epsilon\) in codimension r. Write
\[
                  \rho:A^r\to K^\vee,\qquad
                  \rho(z)(x)=\int_X zx.
\]
Degeneracy on subspaces of cohomology is allowed until Section 5.

For \(r=3\), \(x\in K\) gives \(H^2x=0\). In fact \(H^2x\) is a numerically trivial one-cycle class. Its inverse under \(H^3:H^2(X)\to H^8(X)\) is a rational (1,1)-class and hence a divisor class. The index theorem on divisors kills it. Thus B on K is positive definite by the primitive Hodge–Riemann relations. The radical of B on \(A^2\) belongs to K and is isotropic, hence is zero. This proves the asserted decomposition and identifies \(\rho\) with p followed by B on K.

Let \(P=|H|=\mathbf P^s\), \(U\subset X\times P\) the universal hypersurface, q and f its projections to X and P. Write \(t\) for the hyperplane class from P, also on other spaces over P. The projective bundle \(q\) has fiber dimension \(s-1\). In Chow groups and in cohomology,
\[
        q_* t^{s-1}=1,\qquad q_*t^s=H,\qquad t^{s+1}=0.
\]
We have \(s\ge n\), so classes of codimension r on U have unique expansions in \(1,t,\ldots,t^r\) with coefficients from X. In the smallest case \(r=2,\ s=3\) this still uses only powers through \(s-1\).

## 3. Two kinds of correspondence

Take smooth connected projective C with a morphism to P. Use rational cycles \(\Gamma\) supported on \(C\times_P U\), acting by the correspondence from C to U, and take transposes with respect to Poincare duality.

* **Horizontal.** Here \(\dim C=s+1\), the morphism is dominant with smooth geometric generic curve, possibly disconnected, and \(\dim\Gamma=s+r-1\). On the geometric generic member the correspondence sends a divisor on the curve to a codimension-r cycle on the member.
* **Vertical.** Here \(\dim C=s-1\), mapping generically finitely onto a divisor of P, and \(\dim\Gamma=s+r-2\). On C a scalar is sent to a vertical codimension-r cycle on U.

For \(x\in V\) write \(D_x=\Gamma^t_* q^*x\). Horizontally this is a divisor class on C by the Lefschetz theorem on (1,1)-classes. Vertically it is a scalar \(\lambda(x)\), namely the pairing with the push to X of the generic cycle over C. This last description can equivalently be evaluated at a general complex point of C.

**Degree lemma.** Horizontally, \(D_x\) has degree zero on every geometric generic component if \(x\in K\).

Indeed its degree is the pairing of x with the cycle swept out by that component, pushed to X. This follows by restriction to the smooth locus over the base, or by evaluating on the component over a general point after a finite cover splitting the components. Trace the swept cycle down from a finite extension of the parameter field and take its closure in U. This is a cycle of codimension \(r-1\). Restriction of its projective-bundle expansion to a general member and push to X gives H times a class in \(A^{r-1}\). On the constant X the class of the trace is a positive multiple of the original class. To see this over the complex numbers, use an integral generically finite cover over which the cycle is defined, shrink until it is flat, and compare its cohomology classes along the connected base. All sheets over a general point give the same class on X. Contracted components of the sweep contribute zero. This proves the lemma.

For any two divisors D and E of degree zero on every geometric generic curve component set
\[
              [D,E]_C=-\int_C D E t^{s-1}.
\]
This is positive semidefinite on the space in question. Indeed take the inverse image of a general line in P. It is a smooth complete intersection surface by successive Bertini over \(\mathbf C\). Each of its components dominates the line. For instance, off the locus of smoothness in the base the fibers have dimension at most one at the finitely many intersections of the general line with parameter divisors. A jump to dimension at least two along a divisor would give a proper closed subset of dimension at least \(s+1\) in C. The line misses higher codimension exceptions. On each surface component the fiber class is a nonzero nef isotropic vector and the divisors are perpendicular to it, by the degree condition. Apply the surface index theorem. In particular
\[
             [D_x,D_x]_C=0\ \Longrightarrow\ [D_x,D]_C=0             \tag{1}
\]
for every D of the indicated kind. We use only this consequence and never require a nondegenerate height pairing.

## 4. The diagonal calculation

For either kind of family form \(Q=\Gamma\circ\Gamma^t\), using refined intersection along the diagonal of C with support. The result is represented on \(W=U\times_P U\) in dimension \(s+2r-3=s+n-2\), hence in codimension n there. Indeed \(\dim W=s+2n-2\). Off the relative diagonal its map to \(X^2\) is a projective bundle of fiber dimension \(s-2\), by separation of distinct points. The relative diagonal has dimension \(s+n-1\) and is contained in the closure of this open, as every fiber hypersurface through a point has positive dimension there. One may use the fundamental cycle of W throughout. The two incidence equations in \(X^2\times P\) have expected codimension, with multiplicity one on the open bundle.

By the projective bundle formula off the diagonal, followed by localization and symmetrization, we can therefore write
\[
             Q=\sum_{j=0}^n t^j Q_j+\Delta_*(q^*d+c t),               \tag{2}
\]
where the \(Q_j\) are symmetric cycles on \(X^2\) of codimension \(n-j\), d is a divisor on X, and c rational. Missing terms are zero. Ambient pullbacks mean operational classes capped with the fundamental cycle. The relative diagonal is U and its divisor classes have the indicated form. Symmetrization leaves the action unchanged since the composite is symmetric. A choice of decomposition suffices.

For \(x\in V\), write the first two coefficients of \(\Gamma_*D_x=Q_*q^*x\) on U as \(z_x,t w_x\). Since \(D_x\) is algebraic, so are the coefficients. Directly from (2) one obtains
\[
       z_x=(Q_0)_*(Hx)+d x,\qquad
       w_x=(Q_0)_*x+(Q_1)_*(Hx)+c x .                                \tag{3}
\]
In fact the first incidence equation contributes \(H+t\) on integrating along the first X over the second U, and the diagonal contributes multiplication. These formulas also follow by pushing the supported class to \(X\times U\) and applying projection. We henceforth omit the action subscript.

The second equality gives \((Q_0+c)V\subset A^{r-1}\), since \(Hx\) is algebraic. By symmetry, for \(x\in K,\ y\in V\),
\[
            \int_X y (Q_0+c)Hx=\int_X (Q_0+c)y\, Hx=0 .
\]
The class \((Q_0+c)Hx\) is algebraic and numerically zero, as it pairs to zero with \(A^{r-1}\subset V\). More precisely,
\[
 z_x-(d-cH)x\in H(V\cap V^{\perp_B})\qquad (x\in K).                 \tag{4}
\]
In particular \((d-cH)x\) is algebraic. For a fivefold the error vanishes since \(V\cap V^{\perp_B}\) lies in the positive definite K and is isotropic.

There are actual cycle representatives of \(z_x\) in \(R_{\rm alg}\) for horizontal families, and in \(R_{\rm rat}\) for vertical families, when \(x\in K\). Choose a divisor representing \(D_x\) in the first case, or the scalar in the second case, and take the constant coefficient of the Chow expansion of its image. Positive powers of t disappear on the generic member. In the first case the degree lemma and algebraic equivalence on curves give the assertion. In the second case the cycle on U has vertical support.

Pairing \(\Gamma_*D_x\) against \(q^*y\,t^{s-1}\) leaves \(z_x+H w_x\) after push to X. The \(H w_x\) pairs to zero for \(y\in K\). Thus for \(x,y\in K\),
\[
 \begin{split}
  [D_x,D_y]_C&=\int_X(cH-d)xy                         &&\text{horizontally},\\
  \left(\int_C t^{s-1}\right)\lambda(x)\lambda(y)
             &=\int_X(d-cH)xy                         &&\text{vertically}.
 \end{split}                                                          \tag{5}
\]
The degree in the second formula is strictly positive. In particular the two signs are opposite. Set \(v_\Gamma=cH-d\) in the first case and \(v_\Gamma=d-cH\) in the second. Formula (5) is independent of the choices in (2) as a form on K.

## 5. Exhaustion and projection

For rational equivalence take the set of vertical families. For algebraic equivalence take both kinds of family. Write \(K_0\) for the common kernel on K of their forms (5).

**Claim.** For either choice \(\rho(R_\epsilon)=\operatorname{Ann}(K_0)\subset K^\vee\).

By (4) and the representatives just constructed, \(\rho(R_\epsilon)\) contains the image of every form. Their images span the indicated annihilator by finite dimensionality and symmetry.

For the opposite inclusion take a cycle Z on X representing a class in \(R_\epsilon\). In the algebraic case write its restriction on the geometric generic fiber as a sum of images of degree-zero divisors on smooth projective connected curves by cycle correspondences, modulo rational equivalence. This is the curve description of algebraic equivalence, with normalization and completion of parameter curves and closure of the given cycles. All data are defined over a finite extension of the parameter field. Trace the equality down, dividing by the degree of the extension, and spread. More explicitly, each curve over the extension is viewed as a curve over the parameter field by composition, so all its geometric components have degree-zero input. Take a smooth projective model C of the resulting total space over P by resolving a projective closure, without changing the smooth generic fiber. Extend the divisors by closure, and close the correspondences on \(C\times_P U\). The scalar for normalized trace may be absorbed in the divisor. Proper push from C realizes precisely this trace over the parameter field. By localization on U,
\[
                     q^*Z=\sum_\alpha (\Gamma_\alpha)_*D_\alpha+W'
                     \quad\text{in }{\rm CH}^r(U)_{\mathbf Q},         \tag{6}
\]
where \(W'\) is supported over a proper closed subset of P. In the rational case start with normalized trace of the vanishing relation and use just \(W'\). Refined operations in the correspondence action commute with passage to the open smooth family. Equivalently the images of divisors in (6) are given by intersection with their pullbacks on the support and pushforward, an operation defined also on the boundary.

Take \(x\in K_0\), intersect (6) against \(q^*x t^{s-1}\) in cohomology and integrate. The left side gives \(\int_X Zx\). Every horizontal term vanishes by (1). Components of \(W'\) over codimension at least two pair to zero because a general line misses their images. For each remaining component, resolve its image divisor in P, lift the component over the isomorphism locus and close. This gives a vertical family with push precisely that component. Its pairing is \(\lambda(x)\int_C t^{s-1}\) and is zero by (5). This proves the claim.

Finitely many families suffice to realize the common kernel, by successively reducing dimensions. The form given by \(v_\epsilon=\sum v_\Gamma\) over that finite set still has kernel \(K_0\), since every summand is positive semidefinite. The empty sum is allowed. In dimension five, (4) gives \(v_\epsilon K\subset R_\epsilon\). The claim and the identification by B prove Theorem 1(1). If every divisor class is a multiple of H, each form is a scalar multiple of B. A nonzero one is then positive definite, and (4) supplies representatives of all HK. A nonzero vertical form forces dimension one. This proves all the assertions of Theorem 1.

## 6. General statement and boundaries

**Theorem 2.** For every \(n=2r-1\ge3\), with the notation of Section 2, \(\rho(R_\epsilon)\) is the image of one positive semidefinite form
\[
                K\times K\longrightarrow\mathbf Q,\qquad
                        (x,y)\longmapsto\int_X v_\epsilon xy
\]
for a rational divisor \(v_\epsilon\), with \(v_\epsilon K\subset A^r\). Representatives in \(R_\epsilon\) of these products exist up to the error subspace \(H(V\cap V^{\perp_B})\). For Picard number one the image is either zero or the image of \(B|_K\), with the latter of rank one if the rational image is nonzero. If \(D^{r+1}(X)\) holds, Theorem 1 applies in codimension r with \((-1)^{r-1}B\) positive definite on K and with the signs of the projecting divisor operators adjusted accordingly.

Indeed the unconditional statement was proved in Sections 3–5. Under the extra comparison, \(H^2x\) is a numerically trivial algebraic class and hence zero for \(x\in K\). The primitive Hodge–Riemann relations give the stated sign and the proof of Section 2 applies. Explicitly \(B(p(v_\epsilon x),y)\ge0\) on the diagonal, so the positive operator for the positive form is \((-1)^{r-1}p(v_\epsilon\,\cdot\,)\).

The argument also works with a subsystem giving a closed embedding. It uses only separation of distinct points, the universal projective bundle and the generic smoothness and Bertini statements over the complex numbers. Very general complex members give the same spaces of cohomology classes. To see this, choose a countable algebraically closed field of definition of the polarized variety and system. A very general point is generic over that field. For a cycle and the finite data of the equivalence of its restriction at this point, spread over the algebraic closure of the small parameter function field and specialize at a point over that algebraic closure. The ambient cohomology class is preserved by connected flat families on the constant X. Now extend to the geometric generic fiber over the complex numbers. Conversely data over the latter field can first be spread and specialized to the algebraic closure of the small parameter function field and then embedded at the very general point. Throughout one can spread the ambient cycles on X first and use specialization of Cartier intersection with the smooth universal member. The equivalence data involve only finitely many rational relations and, for algebraic equivalence, correspondences and divisors on curves. They persist after shrinking and specialization. This argument permits the original ambient representative to depend on the chosen member.

The rational and algebraic cases should be distinguished. Localization of a cycle whose restriction is zero **modulo algebraic equivalence** would be unjustified without the horizontal term of (6). The opposite signs in (5) explain why vertical components must be treated separately. No conclusion here decides which side of the alternative holds for a fivefold with nonzero K, or establishes that a fivefold with nonzero K exists.

## 7. Context

The background includes the Hodge index and Hodge–Riemann theorems, the Lefschetz theorem on divisor classes, and the equivalence comparisons of D. Lieberman, *Numerical and homological equivalence of algebraic cycles on Hodge manifolds* (1968). We use the cycle operations of W. Fulton, *Intersection Theory*, including refined intersections with support, specialization and the curve formulation of algebraic equivalence. For a different range of the restriction problem see A. Di Gennaro, D. Franco and A. Marini, arXiv:1007.0891, Theorem 6, on Abel–Jacobi nonvanishing for restrictions of fixed middle classes. For the usual Chow injectivity question see the formulation of Nori's conjecture in Patel–Ravindra, *Lefschetz theorems for torsion algebraic cycles in codimension 2*, Conjecture 1.2. Our cohomological image allows variation of the ambient representative and concerns the degree above the middle. The quadratic statement mentioned in Section 1 is in the companion *The sharp quadratic threshold for Chow restriction modulo algebraic equivalence and ambient hyperplane multiples*, Theorem 1 and Section 7. It is not used in this proof.

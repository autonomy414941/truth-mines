# The sharp quadratic threshold for Chow restriction modulo algebraic equivalence and ambient hyperplane multiples

*Proposed paper proof, over algebraically closed fields of arbitrary characteristic.*

## 1. Results

Let X be a smooth connected projective n-fold over an algebraically closed field k. Let L be very ample with first Chern class H. Use Chow groups with rational coefficients. Put
\[
 A^r(X)={\rm CH}^r(X)_{\mathbf Q}/\!\sim_{\rm alg},\qquad
 Q_H^r(X)=A^r(X)/H A^{r-1}(X).
\]
For \(d\ge1\) write \(P_d=|L^d|\). A geometric generic member is taken over an algebraic closure of the parameter function field.

**Theorem 1.** Let \(1\le r<n,\ d\ge2\).

1. For the geometric generic hypersurface Y of \(P_d\),
\[
       \ker\big({\rm CH}^r(X)_{\mathbf Q}\to {\rm CH}^r(Y)_{\mathbf Q}\big)
       \ \subset\
       {\rm CH}^r(X)_{{\rm alg},\mathbf Q}
                         + H\,{\rm CH}^{r-1}(X)_{\mathbf Q}.             \tag{1}
\]
2. Over an uncountable k the same holds for a very general member, **simultaneously** for all ambient cycles.
3. For every prime divisor B of \(P_d\), every \((n-r)\)-cycle on the geometric generic member over B pushes to zero in the fixed ambient quotient \(Q_H^r(X)\).

The third assertion is the main one. No bound on the degree of the cycles, on the degrees of their fields of definition or on the degree of B is imposed. Complete systems can be replaced by the homogeneous forms in a fixed very ample embedding. We prove a version for arbitrary projective schemes. The threshold two is sharp already for smooth fourfolds, as shown in Section 7.

A key constraint comes from **two independent exceptional hyperplane parameters**. Start by specializing inside a putative exceptional divisor of quadratic parameters. The two Cartier intersections on a curve after deleting a triple locus, followed by trace, produce an ambiently nontrivial Chow class on one *moving* hyperplane section which restricts rationally to zero on a generic second hyperplane section. Localization then gives a cycle carried by both hyperplanes. The second exceptional divisor must be defined over the original field. The entire pencil also carries this cycle, which is impossible by the elementary geometry of joins. The order of contact with the reducible locus may be divisible by the characteristic.

This lowers the dimension-dependent bound \(d\ge r+1\) of the earlier Cartier degeneration argument and removes the characteristic restriction and cubic threshold of the logarithmic-derivative argument for rational vanishing in the quotient. The proof here is independent of both earlier texts.

## 2. Setup and base change

For a projective scheme X use dimension indexing
\[
        A_p(X)={\rm CH}_p(X)_{\mathbf Q}/\!\sim_{\rm alg},\qquad
        Q_p(X)=A_p(X)/H A_{p+1}(X),\qquad p\ge1 .
\]
The integer p is unrelated to the characteristic. On singular schemes H acts by the first Chern operation. Take finite-dimensional parameter spaces \(V_j\to H^0(X,L^j)\), with kernels allowed. Assume \(V_1\) gives an embedding and the image in degree j contains the products of the images in degrees 1 and \(j-1\), for every \(j\ge2\). Write \(P_j=\mathbf P(V_j)\), parametrizing lines, and \(I_j\subset X\times P_j\) for the universal zero scheme. Thus the incidence is a projective bundle over X given by the kernel of evaluation. After restricting to an integral component and replacing the spaces by their images, multiplication of sections defines morphisms \(P_1\times P_{j-1}\to P_j\), since there are then no zero products of nonzero sections. This is the only setting where we use these morphisms.

Our aim for all such X and \(d\ge2\) is to prove the following two assertions.

* **(E)** No prime divisor B in \(P_d\) is exceptional, meaning that no p-cycle carried by the geometric generic member over B has nonzero push in \(Q_p(X)\).
* **(K)** Every \(z\in{\rm CH}_p(X)_{\mathbf Q}\) restricting to zero in \({\rm CH}_{p-1}\) of the geometric generic member over \(P_d\) has zero image in \(Q_p(X)\).

Generic restriction is refined Cartier restriction. A generic section avoids all associated points, by generation and finiteness of those points. Schemes of dimension less than p are immaterial. For \(\dim X\ge p\) the parameter projective dimensions are at least one. We give details of the field and specialization operations, since the distinction between the Chow group over a parameter field and the one over its algebraic closure is essential.

**Fixed ambient quotients.** The groups \(A_p(X)\) are unchanged by extensions of algebraically closed fields. For surjectivity spread a cycle as a flat family over an integral variety of finite type over the smaller field, shrink, and choose a point there. After base change the parameter variety is still integral and the two fibers are algebraically equivalent. One can use chains of curves through points of a common connected family. For injectivity spread the finite data of an algebraic equivalence, expressed with smooth connected curves, marked points, flat families and rational equivalences. Shrink the integral parameter base to a smooth open where the required flatness and geometric connectedness hold. The Chow identities hold after shrinking by the description of generic Chow groups as direct limits. Specialize by refined pullback at a closed point of this open. This respects the identities and the marked fibers by compatibility of refined pullback and flat families. It gives the required equivalence over the smaller field. This reasoning also applies on nonreduced schemes, or one may pass to reductions for cycle groups. Invariance of \(Q_p(X)\) follows as well.

If a class or an equality over an algebraic closure of a field F is used, all the finite data in question descend to some finite extension \(F'/F\). By **normalized trace** we mean pushforward from \(F'\) divided by the full degree \([F':F]\). After extending to an algebraic closure, this trace is the sum over embeddings of the conjugate classes weighted by the lengths of the corresponding factors of \(F'\otimes_F\bar F\), divided by the full degree. When pushing to an ambient scheme defined over the original algebraically closed k, every such conjugate has the same class in its fixed quotient. Indeed the embeddings extend to automorphisms over k and all classes of that quotient come from k. This explains why a nonzero class survives normalized trace even in inseparable situations. We make no such assertion for arbitrary Chow classes on a varying variety.

**Generic incidence.** On the intersection of independent generic sections the Chow classes over the parameter function field itself are restrictions of ambient classes of correspondingly larger dimension. This also holds with additional independent projective parameters. In fact close the cycle on the total incidence, which is a product over the fixed variety of projective bundles. Apply the projective bundle formula and restrict to the generic fiber. Terms with a positive power of a parameter hyperplane disappear. The remaining flat pullback restricts to the successive Cartier restrictions, by the universal equations. This last assertion can also be checked on each ambient integral cycle by generic proper intersection with the sections. The case of no equations gives surjectivity for a purely transcendental extension. Such an extension is also injective on Chow groups, by specialization or homotopy invariance and localization.

In particular no **full parameter space** is exceptional, even in degree one. First take normalized trace, then use the preceding assertion for a single generic section. Its push is \(jH\) times an ambient class, hence zero in \(Q_p(X)\), and the fixed quotient preserves the class before trace. More generally any linear subsystem with base of dimension less than p has the same property. Apply the same calculation on the complement of the base and extend the ambient class by localization. Any remaining p-cycle would have to be supported on this base. In particular a hyperplane subsystem of \(P_1\) cannot be exceptional, since a very ample system separates points and the base of a hyperplane subsystem has at most one point.

**Specialization of a witness.** If a divisor is exceptional, an integral subscheme of dimension p on its geometric generic member witnesses this. Spread over a generically finite dominant parameter variety after taking a finite extension of definition, and shrink to a flat family over an integral variety. The pushed class is constant modulo algebraic equivalence, using the fixed ambient quotient over algebraically closed extensions. Every geometric specialization of the parameter divisor still admits a witness with that same pushed class. To see this, one can take the closure in the projective relative Hilbert scheme and use the universal flat family. Alternatively, over the algebraically closed field of the desired geometric point, take a curve through it meeting the dense open over which the spread family admits a finite cover. Choose a point over the generic point of the curve after a finite extension, normalize the curve in that extension and take the schematic closure of the generic subscheme. This gives a flat family over the regular curve by torsion-freeness over a discrete valuation ring. Its limit stays inside the specialized member. The same procedure at the geometric generic point of a prescribed curve mapping to the divisor, followed by normalization in a finite extension, produces a flat family of witnesses along that curve. Special top cycles here and below are taken with their scheme lengths. None of these statements asserts that the *rational* equivalence class of the push is constant.

## 3. Vertical cycles

We need localization in a form that also measures the push into a larger ambient space. Let W be a projective scheme with a generated linear system parametrized by \(P=\mathbf P^l\), \(l\ge1\), and let W map properly to the fixed X. If \(z\in{\rm CH}_p(W)_{\mathbf Q}\) restricts to zero on the geometric generic member but has nonzero push in the fixed \(Q_p(X)\), then **some prime divisor of P** has a geometric generic p-cycle on the member in W with nonzero push to \(Q_p(X)\). The fixed field for this argument can be any algebraically closed field.

Indeed let \(q:I\to W\) be the incidence projection and \(\xi\) the parameter hyperplane. Normalize the trace of the vanishing relation to get vanishing over the parameter field. By localization \(q^*z\) is a combination of cycles of dimension \(p+l-1\) over proper closed subsets of P. But
\[
                            q_*(\xi^{l-1}q^*z)=z .                        \tag{2}
\]
Each vertical integral cycle can be intersected with the inverse image of a general line in P. This misses images of codimension at least two, as well as all bad subsets of the divisor images, and cuts out p-dimensional fibers over the latter. On the flat locus over each such divisor these fibers have constant pushed class modulo algebraic equivalence. It suffices to take the intersection multiplicities with the line, using flat pullback over this locus. Equivalently a general line avoids the singular locus and is transverse, since for \(l\ge2\) tangent lines at smooth points of a divisor have total parameter dimension at most \((l-1)+(l-2)<2l-2\). When \(l=1\) the line is P itself. Thus (2) proves the assertion.

Taking \(W=X\) proves (K) from (E). Later \(W\) will be one hyperplane section. In particular the argument then takes place on W as a whole, even when W is reducible or nonreduced.

## 4. Reduction to a quadratic divisor and a moving first factor

For (E) we may reduce to an integral component \(X'\) of dimension at least p, with the parameter spaces replaced by their images on that component. Indeed each integral cycle witnessing failure lies on such a component, and the locus of parameters vanishing identically on it has codimension at least \(p+1\) by the embedding hypothesis and its powers. Off this locus projection to the restricted space has affine-space fibers. A generic divisor parameter therefore projects either to the generic point or to the generic point of a divisor. The first alternative cannot give a witness by generic incidence. For the second, further extension of the algebraically closed field of the corresponding geometric generic member does not change its classes modulo algebraic equivalence, by Section 2 applied to that member. Pushforward from the component preserves hyperplane multiples. This proves the reduction. When the dimension is p the same codimension bound already proves (E), so assume X integral of dimension at least \(p+1\).

Suppose B is exceptional in \(P_d,\ d\ge2\), with homogeneous equation F. Pull F back under
\[
             P_1\times P_{d-1}\longrightarrow P_d,\quad(s,t)\mapsto st.
\]
The pullback is nonzero. Otherwise the product of independent generic members would carry a witness by specialization. Each integral component of the specialized p-cycle is carried by one of the two hypersurfaces and contributes zero by generic incidence and extension invariance. For the same reason no component of the pulled-back divisor can dominate both parameter spaces. By properness and dimensions, every component must be a product of a prime divisor in one parameter space with the entire other space. That prime divisor is exceptional, since at an independent pair there the unrestricted factor cannot carry a nonzero pushed class. The equation has bidegree \((\deg F,\deg F)\) with both entries positive, so there are components of each type.

It therefore suffices to rule out an exceptional divisor in \(P_2\). Indeed an exception in degree \(d>2\) implies one in degree \(d-1\). In the quadratic case fix an exceptional divisor \(B_1\subset P_1\) with \(B_1\times P_1\) mapping into B. By Section 2 the divisor \(B_1\) is nonlinear. Take
\[
             K_0=\overline{k(B_1)},\qquad s\in B_1(K_0)
                  \ \text{the geometric generic point},\qquad S=V(s).
\]
Keeping s generic over k is essential, even though it is now a constant over \(K_0\).

## 5. Two Cartier intersections over a curve

Put
\[
   K=K_0(P_1\times P_2),\quad T=V(t),\quad U=V(u),\quad
                 D=S\cap T,\quad R=D\cap U ,
\]
where t and u are independent generic sections of degrees one and two, with representatives chosen on affine charts. Use the same notation after extension. The pair \(s,t\) is regular along D in either order, since X is integral, t avoids the associated points of S and a local regular sequence may be permuted. In particular s is a nonzerodivisor on T, being a unit off D there.

Choose \(s'\) so that \(F((s+\beta s')t)\) is not identically zero in \(\beta\), possible by the nonzero product pullback and generic t. Over \(\bar K\) take a curve branch through the origin of the plane equation
\[
                        F((s+\beta s')t+\tau u)=0 .
\]
It has zero constant term and is nonzero, with no component \(\tau=0\). Also \(F(st+\tau u)\) has leading coefficient \(F(u)\ne0\). The map to the quadratic parameter space is defined near the origin since \(st\ne0\). Normalize and apply the specialization statement of Section 2 along this curve. After a finite cover, normalization, and shrinking about a point above the origin we have a flat family of p-dimensional subschemes with nonzero fixed pushed class. At the marked point let b be a parameter and write
\[
                            \tau=b^m v,\qquad \beta(0)=0 ,
\]
with \(m>0\) and v a unit. The integer m incorporates all ramification from the cover. No projection or multisection is required to be separable.

Write \(\mathcal Y\) for the family with equation \((s+\beta s')t+b^m v u=0\) and C for the top cycle of the flat witness family in it. The special hypersurface is \(S+T\). The family \(\mathcal Y\) is flat near the marked point since its special equation is a nonzerodivisor, so b is also a nonzerodivisor on \(\mathcal Y\). Delete R in the special fiber, indicating the corresponding opens by a superscript circle.

On \(\mathcal Y^\circ\) define two Cartier divisors \(D_S,D_T\) on the following cover, giving local equations in bundle trivializations.
\[
\begin{array}{c|cc}
          &D_S&D_T\\ \hline
      u\ne0                  &s+\beta s'&t\\
      \mathcal Y^\circ\setminus T^\circ&b^m&1\\
      \mathcal Y^\circ\setminus S^\circ&1&b^m
\end{array}
\]
The first open contains \(D^\circ\). There the product is \(b^m\) times a unit, so each factor is a nonzerodivisor. In the overlap with the second open t must be invertible, since a zero would force \(b=0\) and then give a point of \(T^\circ\). Similarly a zero of \(s+\beta s'\) in the overlap with the third open would give \(b=0\), hence \(s=0\). On the remaining overlap b is a unit. This proves gluing. Thus \(D_S+D_T={\rm div}(b^m)\). On \(T^\circ\), \(D_S\) cuts out exactly the divisor \(D^\circ\) by s, and on \(S^\circ\) the other divisor cuts it out by t.

Intersect C with \(D_S,D_T\), giving classes \(A_S^\circ,A_T^\circ\) on \(S^\circ,T^\circ\), identifying Chow groups of thickenings with those on the underlying reduced supports. Let \(C_0\) be the top cycle of the special witness. Additivity and supported commutativity of refined Cartier intersections give
\[
 \begin{split}
       A_S^\circ+A_T^\circ &= m[C_0^\circ]
                       \quad\text{after push to the open special fiber},\\
       A_S^\circ|_{D^\circ}&=A_T^\circ|_{D^\circ}
                       \quad\text{on }D^\circ .                         \tag{3}
 \end{split}
\]
The first assertion uses flatness of the witness. For the second, near the common support the two equations have common zero scheme given by \((s+\beta s',t,b^m)\) in the ambient family with u invertible. Its reduction is that of \(D^\circ\). Compute the iterated intersections there in either order, using proper covariance from the reductions and the two actual Cartier restrictions just checked. There is no extra m in the second identity. See Fulton, *Intersection Theory*, §§2.3–2.4, in particular Corollary 2.4.2 for commutativity on the common support.

Lift the two classes to \(A_S,A_T\) by localization. The first identity after pushing to X has an error in the image of \({\rm CH}_p(R)\). Absorb it into \(A_S\) using \(R\to S\), which does not change either open identity. Localization on D then gives, over \(\bar K\),
\[
 \begin{split}
           m[C_0]&=i_{S*} A_S+i_{T*} A_T
                              &&\text{in }{\rm CH}_p(X)_{\mathbf Q},\\
        A_S|_D-A_T|_D&=i_{R/D*} E
                              &&\text{in }{\rm CH}_{p-1}(D)_{\mathbf Q},
                                                                            \tag{4}
 \end{split}
\]
where \(E\in{\rm CH}_{p-1}(R)_{\mathbf Q}\) and all inclusions are understood. The triple locus is allowed to be large.

## 6. Trace and the join argument

Descend all the classes and both identities (4) to one finite extension of K, and take normalized trace to K, keeping the same symbols for the images. This respects the refined restrictions by proper covariance. The class of \([C_0]\) pushed to the fixed quotient is still nonzero by Section 2. Only **after** this operation are we over the required independent rational parameter field.

The incidence calculation of Section 2, with fixed field \(K_0\), gives
\[
                  A_S=a_K,\qquad A_T=y|_T,\qquad E=e|_R ,
\]
where \(a\in{\rm CH}_p(S)_{\mathbf Q}\), \(y\in{\rm CH}_{p+1}(X_{K_0})_{\mathbf Q}\), \(e\in{\rm CH}_{p+1}(S)_{\mathbf Q}\). For E use the two independent equations t and u on S. In the second equality of (4) the restrictions of y by s and t commute. Pushing the restriction by u back to D multiplies by \(2H\). Thus
\[
 z=a-y|_S-2H e\in{\rm CH}_p(S)_{\mathbf Q},\qquad
             z|_{S\cap T}=0\quad\text{in }{\rm CH}_{p-1}(S\cap T)_{\mathbf Q}
                                      \text{ over }K_0(P_1).            \tag{5}
\]
Here the equality initially holds over K and already holds over the indicated field by injectivity for the extra purely transcendental parameter u. Meanwhile the first equality of (4) gives
\[
                 [i_{S*} z]=m[C_0]\ne0\quad\text{in }Q_p(X).             \tag{6}
\]
Indeed the push of the T term is \(H y\), and both corrections to a push to H multiples. We identify the fixed quotient over all the algebraically closed extensions as above. The positive integer m acts invertibly there even in characteristic dividing m.

Apply Section 3 to the entire S over \(K_0\), using the original parameter space \(P_1\) restricted to S and measuring the push in \(Q_p(X)\). By (5)–(6) a prime divisor \(E'\subset(P_1)_{K_0}\) has a geometric generic p-cycle in \(S\cap V(t')\) with nonzero push. Here \(t'\) denotes its generic parameter. The parameter system may have a kernel on S, which is why the vertical calculation was stated for generated systems.

The image of \(t'\) in \(P_1\) over k cannot be generic. Otherwise the full generic hyperplane system on X would carry a nonzero pushed class after extension, excluded by Section 2. But
\[
           {\rm trdeg}_k k(t')\ \ge\
                 {\rm trdeg}_{K_0} K_0(t')=\dim P_1-1 .
\]
Hence \(t'\) is generic on a prime divisor \(E_0\) over k. Since k is algebraically closed this divisor is geometrically integral, so \(E'=(E_0)_{K_0}\) by dimension. In particular s and \(t'\) are independent generic points of \(B_1\) and \(E_0\) over k.

Every member of the pencil through s and \(t'\) carries the same witness, even at an independent generic pencil parameter after extending the fields. The join of \(B_1\) and \(E_0\) in \(P_1\) therefore cannot be dense, again by generic incidence. The two divisors have positive dimension since \(\dim X\ge2\). Their join, the closure of the union of the joining lines, is irreducible and contains both divisors. If proper it equals both of them. A projective variety containing every line between its points is a linear subspace, as is seen on its affine cone by closure under sums and scalar multiples. Thus \(B_1\) would be a hyperplane, the contradiction.

This proves (E), and (K) follows from (2). We have established parts 1 and 3 of Theorem 1.

## 7. Very general members, consequences and sharpness

For an uncountable k choose a countable algebraically closed field of definition \(k_1\) of the fixed data. Avoid the countably many proper closed subsets of the parameter space defined over \(k_1\). Each remaining parameter realizes an embedding \(k_1(P_d)\to k\), and we take an algebraic closure of that field in k. An ambient cycle over k with zero Chow restriction may depend on the parameter. Spread the cycle and the finite data of its vanishing relation over an integral variety over the chosen algebraic closure. Shrink to a smooth open on which the Chow equality holds and specialize at a closed point by refined pullback. This commutes with the Cartier restriction and preserves the fixed ambient quotient class, by Section 2. The specialized cycle over the algebraic closure and the equality descend to a finite extension of \(k_1(P_d)\). Take normalized trace to the parameter field. This preserves the class in the fixed quotient. Now the traced ambient cycle over the purely transcendental field comes from the fixed X over \(k_1\). Apply (K) there. This proves the simultaneous assertion of part 2.

Here are some consequences for smooth X. Use geometric rational etale cohomology for an invertible prime and Deligne's hard Lefschetz theorem.

* For \(2r\le n\), classes in the kernel of (1) are homologically trivial. Indeed pushing the vanishing gives \(H\,{\rm cl}(z)=0\) and (1) gives \({\rm cl}(z)=H\,{\rm cl}(w)\). Hard Lefschetz makes \(H^2\) injective on degree \(2r-2\) in this range. For strict inequality the homological assertion itself follows already by weak Lefschetz.
* For \(r=2,\ n\ge4\), (1) actually gives algebraic triviality on X, by the preceding injectivity and comparison of homological and algebraic equivalence on rational divisors (the divisor theorem and the Néron–Severi theory). On a threefold the same conclusion holds for homologically trivial codimension-two classes in the kernel, using injectivity of H on degree two. In particular the Ceresa cycle of a very general complex genus-three curve on its Jacobian gives a nonzero rational zero-cycle on the geometric generic quadric section of every very ample embedding, by Ceresa's theorem.
* On a characteristic-zero fivefold any numerically trivial surface in the kernel is homologically trivial. Write its class as \(H w\) in cohomology by (1), with w algebraic of codimension two. The form \(\int_X H w v\) on rational algebraic cohomology classes of codimension two is nondegenerate. Indeed the divisor \((H^3)^{-1}H^2 w\) is algebraic by the Lefschetz theorem on \((1,1)\)-classes. Subtracting H times this divisor splits off the primitive component. Use the Hodge–Riemann relations there and the divisor index theorem on the complementary summand. These assertions pass from complex comparison to characteristic zero by spreading the finite data and specializing cycles from algebraically closed extensions for numerical tests. Thus w vanishes. Consequently any counterexample to \(D^3\) on a characteristic-zero fivefold would give a **nonzero homologically trivial one-cycle in rational Chow** on the geometric generic quadratic fourfold section for every very ample embedding. Homological triviality on that section follows since numerical triviality is preserved by restriction and D for curves holds there classically. The result does not assert nonvanishing modulo algebraic equivalence on the section. In arbitrary characteristic the same implication to ambient vanishing holds if \(H:N^2\to N^3\) on numerical classes is injective and numerical and homological equivalence agree on codimension-two classes.
* Degree one fails. On a smooth split four-dimensional quadric let z be the difference of classes of maximal planes from opposite families. The Chow ring of split quadrics shows that these classes are independent in cohomology and their difference is primitive for the hyperplane class, so the difference has nonzero image in \(Q_H^2\). The restriction is zero on a smooth geometric hyperplane section since the one-cycle group of a smooth split three-dimensional quadric is generated by the class of a line. Thus the uniform bound cannot be reduced.

## 8. Comparison

Nori's Noether–Lefschetz prediction for Chow groups asks for actual injectivity in sufficiently high degrees over the complex numbers. See Patel–Ravindra, *Lefschetz theorems for torsion algebraic cycles in codimension 2*, Conjecture 1.2, for a formulation. The present theorem retains a quotient and gives an effective optimal threshold for it. Rational triviality of the restriction is used in localization. Algebraic or numerical triviality of the restriction alone would not justify that step.

For a smooth complex threefold compare K. Joshi, arXiv:alg-geom/9305001, Theorem 6.1 and Corollary 6.1, on fixed codimension-two classes in sufficiently high degree. For fixed cohomologically nontrivial middle cycles on a smooth complex ambient variety, Di Gennaro–Franco–Marini, arXiv:1007.0891, Theorem 6(a′), obtain Abel–Jacobi nonvanishing in degree at least three when the restriction is homologically trivial. For the divisor class group in arbitrary characteristic compare L. Ji, arXiv:2107.12962, Theorem 1.1. The distinguishing statements here are the quadratic bound, the ambient quotient also above the middle, the quantifier over cycles, and absence of exceptional prime divisors in arbitrary characteristic.

Classical cycle operations are as in Fulton, *Intersection Theory*, including localization, the projective bundle formula, refined Cartier intersections, and specialization. For the divisor and fivefold comparison use the classical arguments of Lieberman, *Numerical and homological equivalence of algebraic cycles on Hodge manifolds* (1968), and Kleiman, *The standard conjectures* (1994). For the example see G. Ceresa, *C is not algebraically equivalent to \(C^-\) in its Jacobian* (1983). No standard conjecture is needed for Theorem 1.

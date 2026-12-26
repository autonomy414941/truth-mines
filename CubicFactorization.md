# Cubic factorization detects vertical cycle classes on universal hypersurfaces

Paper proof in arbitrary characteristic. This note concerns actual Chow groups and algebraic equivalence. It makes no conjectural assumption about cohomology. In characteristic zero it gives a degree-three bound independent of the dimension, degree or complexity of X. In positive characteristic we give a numerical divisibility theorem for exceptional parameter divisors, with a separate integral consequence.

## 1. Statements

Let X be smooth projective connected of dimension n over an algebraically closed field k, H very ample, \(1\le r<n\). Write \(A^r(X)={\rm CH}^r(X)_{\mathbf Q}/\!\sim_{\rm alg}\), with H also denoting its divisor class. Put
\[
 Q^r_H(X)=A^r(X)/H A^{r-1}(X),\qquad
 P_d=|dH|,\qquad I_d=\{(x,t):x\in Y_t\}\subset X\times P_d .
\]
For any field extension used in a geometric generic member, the cycle is understood on the corresponding base change.

**Theorem A.** In characteristic zero, if \(d\ge3\) and a rational cycle z of codimension r on X restricts to zero in the rational Chow group of the geometric generic hypersurface in \(P_d\), then
\[
 [z]=0\quad\text{in }Q^r_H(X).
\]
In particular its cohomology class belongs to H times the classes of rational algebraic cycles. This is a containment of a kernel, not an assertion that H multiples restrict to zero.

There is a useful stronger geometric statement. Call an integral closed parameter variety \(B\subset P_d\) exceptional if there is a family of \((n-r)\)-cycles carried by its members, flat over an integral parameter variety dominant over B, whose push to X has nonzero class in \(Q^r_H(X)\). Here an integral family can be taken to be the universal family of subschemes on an integral subvariety of the relative Hilbert scheme with image dense in B. Equivalently one may allow a finite cover at the generic point, and rational combinations of families. Algebraic equivalence makes the push class constant along a connected flat family. Subschemes here may have lower-dimensional embedded components, and only their \((n-r)\)-cycles are used.

**Theorem B.** In characteristic zero there is **no exceptional divisor** in \(P_d\) for \(d\ge3\). In characteristic \(p>0\) every exceptional integral divisor B satisfies
\[
                       p^{\lfloor\log_3 d\rfloor}\mid\deg B.             \tag{1}
\]
For d one or two the divisibility assertion is empty. The statement concerns degree in the parameter projective space, not degree of a cycle on X. In any characteristic the whole parameter space is not exceptional.

For \(n=5,r=3\) in characteristic zero, Theorem A implies that a numerically trivial surface class restricting rationally trivially to the geometric generic cubic section is homologically trivial. It also gives a constraint on homologically trivial cycles modulo algebraic equivalence in all dimensions. The multiplicity argument alone does not imply Theorem A with rational coefficients in positive characteristic. The separate paper *A Chow restriction theorem by degeneration over every characteristic* gives the rational result there for degrees at least r+1, by two Cartier intersections.

## 2. Three geometric observations

**Families and specialization.** Given an exceptional family, take its closure in the relative Hilbert scheme over the projective parameter space. Its image is B by properness, and the pushed cycle class modulo algebraic equivalence on X stays fixed on this entire integral parameter variety. In particular, one can specialize to any closed subvariety of B and then take a dominant irreducible component of the inverse image. If the new parameters describe an ordered product, first base change to the specified irreducible parameter component and take an irreducible component of the reduced fiber product dominating it. Such a component exists by proper surjectivity. When a specialized hypersurface splits, decompose the cycle on the geometric generic fiber of the specialized family into its integral components, assigning each component to one of the factors that contains it. This needs at most a finite extension for the finitely many components. Spread them out over an integral parameter variety and shrink to ensure flatness and the cycle identity. One can see the latter by filtering the structure sheaf of the geometric generic family with generic lengths along its top-dimensional components and terms of lower dimensional support. Equivalently, on a dense open of each such component take a filtration by powers of the component ideal with locally free associated graded pieces. Spread these finite data and use generic flatness on all terms, preserving the lower dimension of the omitted supports on fibers. This retains the correct geometric multiplicities, including those from inseparability. Since the total class is nonzero in \(Q^r_H(X)\), at least one resulting family has nonzero class. Thus at least one of the images of this parameter variety in the individual factor spaces is exceptional. Taking components on a generically finite cover and using connected flat families does not require an injection on Chow groups under field extension. These arguments use the standard description of algebraic equivalence by connected families, or a chain of curves and normalization on the projective parameter varieties.

**Full systems and hyperplanes in them.** Neither all of \(P_e\) nor any projective hyperplane in it is exceptional, for \(e\ge1\). More generally use a linear subsystem with finite base scheme (including no base points). Here \(n\ge2\), so \(\dim P_e\ge2\), and its projective hyperplanes have dimension at least one. Over the complement of the base its incidence is a projective bundle over X, with relative hyperplane class the hyperplane from the parameter space. The base has dimension strictly less than \(n-r\). Take a multisection of a family over the generic point of the parameter space, close it over an open so it is finite flat of positive degree, and push the universal cycle to the incidence over that open. Each fiber, pushed to X, has the fixed class times the degree modulo algebraic equivalence, including inseparable multiplicities. Take the closure. Its codimension in the incidence is \(r-1\). By the projective bundle formula and localization, away from the base it is a sum of pullbacks of Chow classes on X times powers of the parameter hyperplane. On restriction to a general parameter and push to X only \(eH\) times a codimension-\((r-1)\) class remains. Indeed perform the restriction by refined intersection with the parameter point, or use the class of the universal divisor \(eH+\xi\) on the product. Any error is supported on the finite base and cannot carry a positive-dimensional cycle. Dividing by the positive integer multisection degree in the rational vector space proves the assertion, even in characteristic dividing that integer. A hyperplane subsystem has at most one geometric base point, since \(eH\) separates points.

**Factorization.** For \(d=e+f\), \(e,f>0\), use the multiplication morphism
\[
 m_{e,f}:P_e\times P_f\to P_d,\qquad (s,t)\mapsto st .
\]
If B is an exceptional prime divisor, its defining homogeneous polynomial F does not vanish identically on products: otherwise the full product family lies in B and the specialization observation contradicts the full-system assertion on both factors. Every irreducible component of \(m_{e,f}^{-1}B\) is a product of one of the parameter spaces with an exceptional divisor in the other. Indeed if it dominates both factors we get the same contradiction. If it has a proper projection, the codimension-one condition forces equality with the corresponding product and the proper image must be exceptional by specialization: on the chosen dominating component the full parameter space for the other factor cannot carry the required nonzero class. This proves the **polynomial identity**
\[
             F(st)=P_e^B(s)\,P_f^B(t),                                  \tag{2}
\]
with both polynomials homogeneous of degree \(\deg B\), their prime factors all exceptional. Scalars in such factorizations are immaterial. The same observations apply to three or more factors, including after specializing other factors to general fixed values. In particular no polynomial on the right has a linear factor. We use the complete systems throughout. Surjectivity of multiplication of spaces of sections is neither needed nor asserted.

## 3. A logarithmic derivative on triples

Let \(d\ge3e\). If \(d>3e\) fix a general section of \((d-3e)H\), multiply into F and denote the resulting homogeneous polynomial on sections of \(3eH\) by G. For \(d=3e\) take \(G=F\). The factorization statements with splittings \(e+2e\) and \(e+e+e\), including the fixed factor when present, give
\[
 G(su)=P(s) Q(u),\qquad Q(fg)=P(f)P(g)                                \tag{3}
\]
for \(s,f,g\) in the vector space \(V=H^0(X,eH)\), \(u\in H^0(X,2eH)\), after scaling the factors. Indeed in the expression for \(G(sfg)\) the three coordinate polynomials must be proportional by symmetry and unique factorization, and the first is already the s factor of \(G(su)\). In the case with a fixed extra factor, the same conclusion follows before specialization with the independent extra variable. Alternatively apply the preceding argument separately to each irreducible factor of the degree-3e parameter polynomial, all of them exceptional by (2), and multiply the identities with multiplicities. Irreducibility is not required of G. All prime factors of P define exceptional divisors of \(P_e\). We write \(b=\deg P=\deg B\).

We claim that **each multiplicity in P vanishes in k**. This is the main step. For a fixed vector \(u\in H^0(X,2eH)\) define the rational function
\[
 A(f,g)=\frac{dQ_{fg}(u)}{Q(fg)}
\]
on \(V\times V\), where the numerator is the first directional derivative. It is symmetric and homogeneous of degree minus one in each argument. Its poles are confined to factors of \(P(f)P(g)\). For \(s=g+\lambda f\), linearity of the logarithmic derivative of G at \(fgs\) and the first identity of (3), with the three possible distinguished factors, give
\[
               A(f,g)=A(f,g+\lambda f)+\lambda A(g,g+\lambda f).        \tag{4}
\]
Indeed differentiate along \(su=gu+\lambda fu\). This is a rational identity with \(\lambda\) a free variable.

Suppose A has a pole of order l along an irreducible factor \(\theta(f)\) of P. Set \(D=\{\theta=0\}\subset V\) in the affine space. Over the function field \(k(D)\), with f the generic point of D, the rational function of g
\[
                 R_f(g)=\left.\theta(f)^l A(f,g)\right|_D
\]
is nonzero, homogeneous of degree minus one, and has poles only among the hypersurfaces from \(P(g)\). By (4),
\[
                        R_f(g)=R_f(g+\lambda f).
\]
The last summand of (4) is regular along D: \(P(g+\lambda f)\) is nonzero modulo \(\theta(f)\), as one sees already at \(\lambda=0\). Moreover \(g\mapsto g+\lambda f\) preserves the \(\theta(f)\)-adic valuation, so the first summand on the right has the indicated leading coefficient. A nonzero homogeneous rational function of negative degree on an affine space must have a divisorial pole, since a polynomial cannot have that degree. Each irreducible polar component is the base change of an irreducible factor of \(P(g)\), since k is algebraically closed and the factors therefore remain irreducible even over an algebraic closure of the possibly imperfect field \(k(D)\). Translation by the additive group in direction f preserves the polar set and hence each of its finitely many components, by connectedness, also after algebraic closure of \(k(D)\). Therefore the translation stabilizer of one of the fixed proper hypersurfaces in V contains the generic point f of D. This stabilizer is closed, as seen by substituting translations in a defining equation and comparing the leading homogeneous part. It contains D, hence the linear span of D, since D is a cone. But \(\theta\) is not linear, so this span is V. No nonempty proper hypersurface is preserved by every translation. This contradiction excludes all such poles.

Finally, in the expression for A take the direction \(u=g v\), \(v\in V\) fixed. By linearity it is a combination of the preceding fixed directions with polynomial coefficients in g, so it still has no pole in f. By (3) it equals \(dP_f(v)/P(f)\). At a prime factor of P with multiplicity nonzero in k this logarithmic derivative has a simple pole for some v, since the irreducible polynomial is generically smooth over the perfect field. This proves the claim without any smoothness assumption on B, its pullback, or the multiplication image.

For characteristic zero take \(e=1\). The positive degree of P gives a contradiction. In characteristic p take \(e=\lfloor d/3\rfloor\). Writing P as a product of powers of irreducible equations of exceptional divisors in \(P_e\), every multiplicity is divisible by p. Induction on d and
\[
 \lfloor\log_3 e\rfloor=\lfloor\log_3 d\rfloor-1
\]
give (1) by adding the degrees with multiplicities. This proves Theorem B.

## 4. Passing from the generic Chow group to vertical families

Write \(q:I_d\to X,\ a:I_d\to P_d\), \(\xi=a^*c_1(\mathcal O(1))\), and \(l=\dim P_d\). If \(q^*z\) restricts rationally trivially on the geometric generic fiber, this equality is defined over a finite extension. Push down and divide by the degree. By localization and spreading of the rational equivalence, \(q^*z\) in the rational Chow group of \(I_d\) is then a combination of cycles supported over proper closed subsets of \(P_d\). Moreover
\[
                         q_*(\xi^{l-1} q^*z)=z
\]
since the fibers of q are projective spaces of dimension \(l-1\) with the specified hyperplane.

Intersect the vertical expression with \(l-1\) general parameter hyperplanes. Components with parameter image of codimension at least two are missed. For each remaining component the image is a prime divisor B. The total cycle dimension before cutting is \(n+l-1-r\), so its general fiber over B is of dimension \(n-r\). A general parameter line meets B at \(\deg B\) smooth points in the flat locus and avoids all smaller exceptional subsets. This uses the dense smooth open of a prime divisor over the perfect field and transversality of a general line. Equivalently the refined intersection multiplicities on the line sum to the degree. Each fiber has the same class on X modulo algebraic equivalence. In characteristic zero Theorem B makes each such class zero in \(Q^r_H(X)\). This proves Theorem A.

In characteristic p a precise integral consequence uses the image subgroup (with no finite-generation claim)
\[
      M={\rm im}({\rm CH}^r(X)_{\mathbf Z}\to Q^r_H(X)).
\]
For an integral cycle z restricting to zero in the **integral** Chow group over the parameter function field itself, the same localization uses integer coefficients and proves
\[
                        [z]\in p^{\lfloor\log_3 d\rfloor}M .
\]
Indeed each contribution is \(\deg B\) times its fixed integral image, and nonzero contributions have the divisibility in (1). More generally if an integer multiple becomes zero after a finite extension, multiply the left side by that integer and the extension degree. This is not an assertion of vanishing in the rational vector space. Dividing a rational equivalence by a multiple of p can erase the divisibility, and M need not be a finitely generated group. However its image in the numerical quotient is a finitely generated torsion-free lattice: pair with a finite rationally independent list of integral complementary numerical tests and use that the pairings are integers, then quotient by the saturated subgroup of hyperplane multiples. Thus if the indicated integral vanishing holds for an unbounded sequence of d, its image in the rational numerical quotient is zero.

## 5. Simultaneity and the Noether–Lefschetz problem for Chow groups

Over \(\mathbf C\), Theorem A holds on a **single very general locus for all cycles at once**:
\[
 \ker\bigl({\rm CH}^r(X)_{\mathbf Q}\longrightarrow
                {\rm CH}^r(Y_t)_{\mathbf Q}\bigr)
 \ \subseteq\ {\rm CH}^r(X)_{\rm alg,\mathbf Q}
                    +H\cdot{\rm CH}^{r-1}(X)_{\mathbf Q}.
\]
To check the quantifier, choose a countable algebraically closed field of definition for X and H. Avoid the countably many proper closed subsets of the parameter space defined over it. Then t realizes its generic point. A cycle z on the complex X may itself depend on t. Spread z and its vanishing relation over a smooth integral parameter variety over the algebraic closure of the parameter function field. After shrinking we can specialize to a point over this algebraic closure with the same vanishing, and with the same pushed class on the complex X modulo algebraic equivalence. This uses the constancy of algebraic equivalence in the resulting connected family on X after base change to \(\mathbf C\), and compatibility of refined restriction with specialization. The specialization is defined over a finite extension of the parameter function field, with the relation defined after a possibly larger finite extension. Push down to that function field and divide by the degree. The resulting cycle still restricts rationally trivially. Its base change to the complex X has the prescribed class modulo algebraic equivalence, because the finitely many conjugates are all fibers of a single family after passing to a suitable parameter space **over the original field of definition**, as detailed next.

Indeed the normalization of a nonempty open of the original parameter space in the finite extension is geometrically integral over the original algebraically closed field. Spread the cycle over an open of this normalization, using flat closures of its finitely many components there. Shrink the base over the field of definition so that the normalization above it is finite etale and contained in the flat locus, by removing the image of the excluded locus. All the conjugate complex points above the very general t lie in that open and hence in the same connected complex family of cycles on X. Finally any cycle on the constant X over a purely transcendental field comes from a cycle over the original field, by closure in the product with affine space, localization and homotopy invariance. Apply Theorem A to that cycle. This proves the uniform assertion.

In particular for \(2r\le n\) the entire kernel is homologically trivial, even at \(d=3\): pushing forward gives \(dH z=0\), and the conclusion \({\rm cl}(z)=H\,{\rm cl}(w)\) gives \(H^2{\rm cl}(w)=0\). Hard Lefschetz is injective there. For \(r=2,n\ge4\) even algebraic triviality follows by divisor theory. In general the result controls the kernel modulo algebraic equivalence and ambient H multiples, including when \(2r>n\).

For \(2r<n\) the homological consequence alone is already weak Lefschetz. At \(2r=n\), Di Gennaro–Franco–Marini, *A Griffiths' theorem for varieties with isolated singularities*, arXiv:1007.0891, Theorem 6(a′), already obtains Abel–Jacobi nonvanishing for a fixed nonzero cohomological middle class with homologically trivial restriction on a general smooth section, starting at d three for a smooth ambient variety. Apply to all nonzero multiples for nonvanishing with rational coefficients. Our targets are the ambient quotient, including above the middle, and the single simultaneous assertion. For instance on a threefold a homologically trivial codimension-two cycle in the kernel must be algebraically trivial: its divisor factor w has \(H\,{\rm cl}(w)=0\), so use hard Lefschetz. Thus on the Jacobian of a very general complex genus-three curve the Ceresa cycle gives a nonzero rational zero-cycle on the very general cubic section, by Ceresa's theorem.

The bound is not a statement about linear systems of degree one. On the smooth four-dimensional quadric the difference of opposite ruling plane classes is cohomologically nonzero and restricts to zero in rational Chow on a smooth hyperplane section, by the Chow groups of split quadrics. Even the polynomial obstruction is different in degree two: for symmetric matrices in characteristic zero, \(Q(M)=2\,{\rm tr}(M^2)-({\rm tr}M)^2\) gives \(Q((fg^t+gf^t)/2)=(f^tf)(g^tg)\). This is an obstruction to that proof, not an assertion of a quadratic geometric counterexample.

Nori's Noether–Lefschetz conjecture for Chow groups predicts injectivity without this quotient for all \(r<n\) and sufficiently ample very general sections. See Patel–Ravindra, *Lefschetz theorems for torsion algebraic cycles in codimension 2*, Conjecture 1.2, for a formulation. Compare Nori's connectivity theorem and Otwinowska, *Asymptotic bounds for Nori's connectivity theorem*, arXiv:math/0403150, Introduction, on relative cohomology in sufficiently high degrees of the embedding. Our argument uses no asymptotic connectivity theorem and works starting with three times any very ample class. It does not prove the full Chow injectivity prediction.

## 6. The fivefold implication and limits

Over characteristic zero let X be a fivefold. If z is a numerically trivial surface and restricts to zero rationally as in Theorem A, its class is \(H w\) for an algebraic codimension-two class w. For every algebraic codimension-two v one has \(\int_X H w v=0\). The form on these rational cohomology classes is nondegenerate: subtracting \(H\) times a divisor splits off the primitive part by the Lefschetz theorem on \((1,1)\)-classes applied to \((H^3)^{-1}H^2 w\), and the two parts are nondegenerate by Hodge–Riemann and the divisor index theorem. Thus w and z vanish in cohomology. Compare Lieberman's classical standard-conjecture argument (*Numerical and homological equivalence of algebraic cycles on Hodge manifolds*, 1968), and the decomposition summarized in hexagon:2612.02985v2, Proposition 16.38. Passage from an arbitrary characteristic-zero ground field uses descent to a finitely generated field, complex comparison and base change, with numerical triviality tested on classes already over the algebraically closed ground field (new cycle classes after extension can be specialized).

Consequently a counterexample to \(D^3\) on a characteristic-zero fivefold would give a **nonzero homologically trivial rational Chow class on the geometric generic cubic fourfold section** of every very ample embedding. Homological triviality on the section follows from divisor duality for one-cycles and weak Lefschetz for divisors. More directly \(H z=0\) by D for one-cycles and the Gysin on degree six from the fourfold is injective. This assertion concerns the Chow class, without a claim that it survives modulo algebraic equivalence. In the phrase “cubic fourfold section” the cubic means degree three in the given polarization, not a cubic in projective five-space unless that is the actual ambient space.

The positive-characteristic obstruction arises in a specific place: multiplicities of all coordinate factors in (3) can vanish in k. Irreducibility of F alone does not imply separability or reducedness of its pullback under multiplication. The argument does not justify deleting this obstruction, or replacing rational triviality on the geometric generic section by numerical triviality or algebraic equivalence there.

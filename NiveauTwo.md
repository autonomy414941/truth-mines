# The standard conjectures from a diagonal of niveau two in arbitrary characteristic

*Paper proof. The comparison and Künneth assertions below are independent of the primitive sign theorem. The Lefschetz and sign assertions use the companion paper on primitive intersections.*

## Abstract

Let X be a smooth projective n-fold over an algebraically closed field of arbitrary characteristic. Suppose that over a universal domain the rational Chow groups in dimensions j through \(\lfloor(n-3)/2\rfloor\) are supported in dimensions \(j+2\). We prove the standard conjectures B, C, D and I for geometric rational étale cohomology. In particular this gives the Lefschetz conclusion in the range of Vial's characteristic-zero theorem in positive characteristic. With supports in dimensions \(j+3\) we obtain the odd-degree Lefschetz inverses over the algebraic closure of a finite field, without assuming even-degree inverses. We give versions for individual degrees and for decompositions modulo homological or numerical equivalence.

The main step uses positivity with its equality criterion **before** assuming equality of homological and numerical equivalence. A primitive tensor on two high-dimensional varieties factors numerically through the middle of a variety of the tensor degree, by a polynomial acting on its target. The numerical splitting can then be lifted on a single cohomological degree. In particular no semisimplicity of the homological category on surfaces or their powers is assumed.

## 1. Statements

Let X be smooth projective and connected over an algebraically closed field k. All cycles have rational coefficients. Use geometric rational étale cohomology at a fixed invertible prime, with twists understood, and denote the Künneth projector on cohomological degree i by \(\pi_i\). Algebraic maps are represented by rational correspondences. Write \(B_i(X)\) for algebraicity of the inverse of
\[
                   L^{n-i}:H^i(X)\longrightarrow H^{2n-i}(X)
\]
for an ample rational class L and \(0\le i<n\). We prove the assertions for every such L. Write \(D^r(X)\) for equality of numerical and homological equivalence in codimension r on rational cycles.

Use the following diagonal hypothesis, denoted by \((s,q)\), with \(s\ge0,\ q\ge0\). The diagonal of X is a finite sum, modulo homological equivalence, of rational n-cycles supported on products
\[
             V\times W\subset X\times X,\qquad
                       \dim V+\dim W\le n+s,
\]
and a possible additional n-cycle supported on \(X\times W_*\), \(\operatorname{codim}_X W_*\ge q+1\). We allow absence of the last term, in which case q can be as large as needed. Products of supports are oriented with input on the left. A cycle contained in a union of such products can be separated by irreducible components.

**Theorem 1.** Under \((2,q)\), in every characteristic:

1. For \(i<n,\ i\le2q+3\), the Künneth projectors in degrees \(i,2n-i\) are algebraic and \(B_i(X)\) holds.
2. \(D^r(X)\) holds for \(r\le q+2\) or \(r\ge n-q-1\).
3. In particular for \(n\ge3,\ q=\lfloor(n-3)/2\rfloor\), all the standard conjectures B, C, D and I hold on X. More precisely, on numerical cycles with real coefficients we have mixed hard Lefschetz and the strict primitive Hodge sign for all real ample classes. The same sign holds on rational cycle classes modulo homological equivalence, including its usual real scalar extension.

The assertions also hold if the decomposition is given only **modulo numerical equivalence**, provided the even projector of X is algebraic. This proviso is automatic over the algebraic closure of a finite field.

The main case of interest for the Lefschetz assertions is positive characteristic. We make no use of a divisorial Tate conjecture. The input for the Lefschetz conclusions is the primitive inequality and equality criterion of *Primitive intersections of algebraic cycles in arbitrary characteristic*, Theorem A. We state precisely where it enters.

**Theorem 2.** Over \(k=\overline{\mathbf F}_p\), under \((3,q)\) even just numerically, the inverse \(B_i(X)\) exists for every **odd** \(i<n,\ i\le2q+3\). In particular a decomposition with the first support of dimension at most three and a divisor on the second side of the remainder gives \(B_3(X)\), for \(n\ge4\). No \(B_2\) on X or its sections is assumed.

For Chow groups the condition used here is that for each \(0\le j\le q\) there exists a closed subset of dimension at most \(j+s\) supporting \({\rm CH}_j(X_\Omega)_{\mathbf Q}\) over an algebraically closed universal domain \(\Omega\) of infinite transcendence degree over k. Equivalently the pushforward from that subset is onto. The subsets are allowed to be defined over \(\Omega\).

**Corollary 3.** The conclusions of the two theorems hold under these Chow support conditions, with \(s=2\) and 3 respectively. In particular Theorem 1 gives the following cases.
* On a threefold or fourfold it suffices that the zero-cycles be supported on a surface.
* On a fivefold it suffices that the zero-cycles and one-cycles be supported in dimensions at most two and three, respectively. The assertion includes \(D^3\) for surfaces.
* On arbitrary X the zero-cycle condition alone suffices for \(B_2\) and \(B_3\) when these degrees are below n.

A zero-cycle condition is imposed after base extension as above. Merely knowing which zero-cycles occur over a small ground field is not sufficient for the argument.

For a component with smooth projective supports of dimensions v and w put \(t=v+w-n\). The proof also gives the following higher-degree version.

**Theorem 4.** Suppose in \((s,q)\) each support pair other than the remainder admits smooth projective alterations on which the Lefschetz inverses in degrees \(<t\) below the respective dimensions are algebraic. Then \(B_i(X)\) and algebraicity of \(\pi_i(X),\pi_{2n-i}(X)\) hold for \(i<n,\ i\le2q+3\). The same numerical variant as in Theorem 1 applies. Only the lower inverses on the selected alterations are required. No degree-t inverse is requested. We may take \(t=0\) for a pair with dimension sum n, and omit smaller products.

## 2. From support to correspondence operations

We recall the successive localization argument to specify the field issue in Corollary 3. Work over a finitely generated extension of k inside \(\Omega\) over which all the chosen supporting subsets have models. Start with the diagonal and pass on the second side to the generic point of X. The resulting zero-cycle on the first side is rationally equivalent to one on the chosen zero-cycle support after extension to \(\Omega\). In general, for a remaining n-cycle over an integral subvariety of codimension j on the second side, the generic fiber gives a j-cycle on X over that function field. The field embeds in \(\Omega\) over the current field of definition. Use the support hypothesis there, over the common fixed field of definition of the supports.

The rational equivalence and the cycle on the support descend to a finite extension of the function field after spreading and specialization at a closed point of a finite-type parameter open. Equivalently pass first to the algebraic closure of the function field by invariance of the required rational relation under this specialization. Use normalized finite field trace, valid with inseparable lengths, to obtain the assertion over the function field. Taking closure on the product and using Chow localization leaves a remainder over a proper closed subset of the second factor. At each step handle all components of the current codimension, carrying smaller supports along. This gives the indicated support products through j equal to q and a remainder over codimension at least \(q+1\). One may enlarge the finitely generated field inside \(\Omega\) at finitely many steps to separate components, always retaining infinite remaining transcendence degree.

Finally spread this finite decomposition over an integral k-variety and specialize to a k-point of a dense open on which all needed dimensions and inclusions of supports hold. Chow specialization gives the same diagonal relation, after enlarging k by no extension since it is algebraically closed. One can implement this by flat families for the cycles and supports and spreading the finite rational relations, then refined restriction to a smooth base point after shrinking. This proves the diagonal hypothesis, even modulo rational equivalence. This is the usual decomposition-of-the-diagonal argument of Bloch–Srinivas and Laterveer.

Resolve the supports for correspondence purposes by projective alterations of de Jong. From a product of these alterations every rational cycle on the support product lifts by proper pushforward. Indeed take over the generic point of each cycle a closed point in its nonempty inverse image, close it and divide by the degree. This also handles a cycle entirely over a lower-dimensional exceptional stratum. Write again V and W for the smooth sources and \(a:V\to X,\ b:W\to X\) for their maps. A resulting term acts as
\[
                  b_*\,\alpha_*\,a^*,\qquad
                      \alpha\in {\rm CH}^{t}(V\times W)_{\mathbf Q},
                      \qquad t=v+w-n.                                  \tag{1}
\]
We work componentwise with connected smooth sources. On input of degree i it uses the Künneth component
\[
                   (u,z)=(2v-i,\ i-2(n-w)),\qquad u+z=2t .              \tag{2}
\]
Out-of-range components vanish. For the remainder, (1) is used with V equal to X and W an alteration of each component of \(W_*\), so that \(z\le1\) for \(i\le2q+3\).

### 2.1. Numerical comparison without positivity

Let a numerically zero class of codimension r on X be the input of (1). All three operations preserve numerical zero by the projection formula. If \(t\le2\) and \(r\ge v\), its pullback to V vanishes in cohomology by dimension or degree. Otherwise the output of \(\alpha_*\) has codimension \(r+t-v\le1\) on W, so is zero in cohomology by the divisor theorem or degree. In particular every non-remainder term kills the class in cohomology. For the remainder its output on W has codimension \(\le r-q-1\). This proves the low range of Theorem 1(2). For the upper range transpose the entire decomposition. The remainder now starts on a variety of dimension at most \(n-q-1\), so the pullback vanishes by dimension or degree. This proves (2) in the homological version.

For the numerical version write F for the sum of the terms as actual cohomological operators. Then \(1-F\) is numerically zero. If the even projector is algebraic, the supertrace formula applied with the parity signs shows that all positive ordinary power traces of \(1-F\) vanish. It is nilpotent by Newton identities. Thus F is invertible, as is its transpose. The preceding argument applies with F and its transpose in place of the identity, proving the same conclusion.

## 3. Algebraic components and primitive reductions

We recall the elementary Lefschetz constructions. If the inverses below t are available, remove the Lefschetz strings in increasing order of their bottom degrees j below t. On an m-fold, compress the inverse to \(L^{m-j}\) to the remaining summand. The resulting map \(v_j\) has only degree \(2m-j\) as source and degree j as target by its shift. Its image is the primitive space \(P^j=\ker L^{m-j+1}|_{H^j}\). The maps
\[
                          L^a v_j L^{m-j-b},\qquad 0\le a,b\le m-j
\]
are the matrix units between the levels of this string by the ordinary hard Lefschetz decomposition. Summing its level projectors gives a self-transpose projector commuting with L. In particular all degree projectors below t are algebraic, as are their transposes. If all the lower strings up to the middle are removed, the primitive middle projector is the remainder.

The string from \(P^j\) in any of these known degrees is algebraically split through the primitive middle of a smooth j-dimensional complete intersection. Indeed take successive sections in the very ample polarization used, replacing it first by a very ample multiple and accounting for this positive multiplier. For \(j>0\), restriction \(a^*\) followed by Gysin \(a_*\) gives \(L^{m-j}\). The primitive bottom restricts to the primitive middle, since Gysin on degree \(j+2\) of the cut is injective by dual weak Lefschetz. The left inverse on the image is \(v_j a_*\). On the cut the lower inverse in degree \(b<j\) is obtained from that on the ambient variety by composing restriction, the ambient inverse and Gysin, in that order as operators from right to left. Indeed test on the restrictions of \(H^b\), which fill \(H^b\) of the cut, and apply the projection formula. Thus the cut has algebraic primitive middle projector. In degree zero use a point. The degree and Picard inverses used here and below are classical in all characteristics.

In (2) of Theorem 4's setting, if \(u<t\) or \(z<t\), projecting in that factor isolates the entire required component algebraically. On the input side this means using the transpose projector for the complementary degree in the correspondence action. The component factors algebraically, with the appropriate twist, through a sum of primitive middles of dimensions below t, by the preceding construction, also on the transposed side. If a factor has dimension less than t, the lower assumption gives the full Lefschetz conjecture on that factor, so one can separate every degree and split it through dimensions less than t. This deals also with high cohomology on such a factor. For the remainder use the degree or Picard projector on W.

When both dimensions are at least t, the balanced component \(u=z=t\) is algebraic by subtraction of all the other components. Project off the known lower string levels on both sides. All the pieces so removed already factor as desired. We are left with an algebraic tensor belonging to
\[
                         P^t(V)\otimes P^t(W).                           \tag{3}
\]
Here the superscript t denotes cohomological degree, not transpose. For Theorem 1 all these reductions are unconditional because \(t\le2\).

For Theorem 2, over the algebraic closure of a finite field the degree projectors are algebraic on every smooth projective variety by Katz–Messing. A model over a finite field suffices and the distinct weights separate the characteristic polynomials, without requiring Frobenius semisimplicity. When i is odd, u and z are odd. For \(t\le3\), either the smaller of them is one or they are both three. The former case uses the Picard construction. In degree three the only lower string of that parity comes from degree one. When the dimension is two the entire third cohomology comes from this string. Otherwise the primitive projection in degree three is algebraic using the degree-three projector and those degree-one string levels. The primitive middle of a smooth threefold section is likewise available, with no assumption on the second Lefschetz inverse. Hence the same reduction to (3) holds in the odd case.

We have already proved algebraicity of \(\pi_i(X)\) in the required range of the homological decomposition. Indeed the isolated components sum to that projector. For a numerical decomposition with the parity assumption, they sum to \(F\pi_i\), which is algebraic by construction. Multiply by the inverse of F, a rational polynomial by the nilpotence argument of Section 2.1. Transpose gives the upper projectors. This step is independent of the next two sections.

## 4. A factorization for a balanced tensor

Here is precisely the geometric sign input used in the rest of the proof. For a rational algebraic cycle x of codimension r on a smooth projective variety M of dimension m, \(2r\le m\), and a rational ample H, use
\[
 H^{m-2r+1}{\rm cl}(x)=0\quad\Longrightarrow\quad
          (-1)^r\int_M H^{m-2r}x^2\ge0,
 \quad\text{with equality exactly for }x\equiv_{\rm num}0 .             \tag{4}
\]
This is the ordinary-polarization case of Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic*. Its primitive condition is cohomological, and the equality criterion is numerical.

Take a rational algebraic tensor \(\beta\) as in (3) with \(v,w\ge t\). Set
\[
                      f=L_V^{v-t},\qquad g=L_W^{w-t},
                    \qquad C=\beta f\,{}^t\!\beta\, g
\]
in correspondence notation. In particular \(\beta\) is a map from \(H^{2v-t}(V)\) to \(H^t(W)\), zero elsewhere, and \(C\) is an algebraic degree-preserving endomorphism of W supported in degree t. It has image in the primitive bottom, and is self-adjoint there for the pairing with g. No inverse on that bottom is used.

For any rational polynomial P put \(\gamma=P(C)\beta\). This is again a tensor in (3). Applying the categorical trace formula gives
\[
    \operatorname{Tr}_{H^t(W)}\big(P(C)^2 C\big)
             =(-1)^t\int_{V\times W} L_V^{v-t}L_W^{w-t}\gamma^2 .       \tag{5}
\]
Indeed the endomorphism on the left is \(\gamma f\,{}^t\!\gamma\,g\), using \({}^t C\,g=g C\). The only supported degree is t, so the sign converting the categorical to the ordinary trace is \((-1)^t\). Equivalently the equality is the intersection formula for a correspondence and its geometric transpose. In particular odd Künneth interchanges use their usual signs.

The right side is nonnegative with equality precisely for numerical zero of \(\gamma\). In fact \((L_V+L_W)^{v+w-2t+1}\gamma=0\) in cohomology by the two separate primitive conditions. In the weighted square only the powers in (5) can contribute, with a positive binomial coefficient. This verifies all the hypotheses of (4), even when \(v=w=t\).

Choose a rational polynomial P satisfying \(P(0)=1\) and vanishing on every nonzero eigenvalue of C with full primary multiplicity. This is possible since the positive power traces of C are rational by the one-degree support and the intersection formula, hence the characteristic polynomial is rational. For instance divide its factor prime to the variable by the constant coefficient of that factor. Then \(P(C)^2 C\) is nilpotent. By (5) the tensor \(P(C)\beta\) is numerically zero. Writing \(1-P(z)=zQ(z)\), we have proved
\[
                 \beta\equiv_{\rm num} Q(C)\beta f\,{}^t\!\beta\,g\beta. \tag{6}
\]

Factor g as restriction followed by Gysin through a smooth complete intersection S of dimension t in W. Use \(S=W\) if \(w=t\). In degree zero one may use the finite disjoint union of points cut out, or split through a point directly. Since \(\beta\) has image in the primitive bottom, the restriction lands in the primitive middle of S. Its projector is algebraic by Section 3 in each situation under consideration. Insert that projector. Thus the right side of (6) factors algebraically through a primitive middle of dimension t. This is a numerical factorization of the original tensor, with no assertion that \(P(C)\beta\) vanishes in cohomology.

## 5. From a numerical splitting to an actual inverse

Fix an input degree i in the stated range. By (1), Sections 3–4, and stability of numerical equivalence under exterior products and compositions, we have a numerical splitting of \(\pi_i(X)\) through a finite direct sum U of primitive middles of varieties \(S_a\) of dimensions \(j_a\equiv i\pmod2\), with Tate twists aligning degrees. All the primitive projectors used to form U are algebraic. More explicitly the maps A from X to U and B from U to X can be taken supported in the indicated degrees, with shifts \(j_a-i\) and \(i-j_a\), respectively. Insert \(\pi_i(X)\) at the two ends. In the numerical version \(F\) is already the identity numerically, so the isolated components give the same numerical splitting. In all cases \(\pi_i-BA\) is numerically zero and supported in degree i only. Its positive powers have zero trace because the ordinary trace differs from the categorical trace by a single fixed sign. Hence it is nilpotent in cohomology. Correct B by the finite geometric sum to get
\[
                               BA=1\quad\text{on }H^i(X).
\]

We explain why this splitting gives the Lefschetz inverse. On each primitive middle use the nondegenerate pairing
\[
                Q_a(x,y)=(-1)^{\lfloor j_a/2\rfloor}\int_{S_a}xy .
\]
Let Q be their orthogonal sum and \(\dagger\) the adjoint for Q. The adjoint of a block is its geometric transpose times the ratio of the two signs, so it is algebraic. In the finite-dimensional rational algebra E of endomorphisms of U modulo numerical equivalence, the involution is positive in the sense that
\[
                       {\rm Tr}(c^\dagger c)>0\qquad (0\ne c\in E).
                                                                        \tag{7}
\]
Here ordinary trace is categorical trace times the common parity sign. For a block from dimension j to dimension k the corresponding contribution is
\[
             (-1)^j\,(-1)^{\lfloor k/2\rfloor-\lfloor j/2\rfloor}
                  \int_{S_j\times S_k} c_{kj}^2
                  =(-1)^{(j+k)/2}\int_{S_j\times S_k} c_{kj}^2 ,
\]
where the subscripts denote the chosen blocks even when several have the same dimension. This cycle is primitive in the middle for the sum polarization by its two-sided primitive support. Apply (4) and sum over the blocks. This gives (7) including strictness modulo numerical equivalence. Finite dimensionality follows as usual by bounding ranks of rational intersection matrices by cohomology dimensions. The adjoint is well defined on the quotient by the projection formula.

Put \(p=AB\), an idempotent on U. In \(pEp\) the element \(p p^\dagger p\) is invertible. Indeed for \(y=p y p\) in the kernel of left multiplication,
\[
           {\rm Tr}((p^\dagger y)^\dagger p^\dagger y)
                          ={\rm Tr}(y^\dagger p p^\dagger y)=0,
\]
so \(p^\dagger y=0\). Then \(y^\dagger y=y^\dagger p^\dagger y=0\), proving injectivity and hence invertibility. Lift an inverse and compress it by p. Both composite errors in the corner are numerically zero, hence nilpotent in cohomology by the same power trace argument, using the common parity on U. Thus \(p p^\dagger p\) is invertible on the actual image of p, and \(p:p^\dagger U\to pU\) is surjective, hence bijective since both ranks agree.

Under the Poincaré identification of the dual of \(H^i(X)\) with \(H^{2n-i}(X)\), the map
\[
                       B Q^{-1} B^* : H^{2n-i}(X)\to H^i(X)             \tag{8}
\]
is algebraic, with \(B^*\) the linear dual. Concretely \(Q^{-1} B^*\) is the column of geometric transposes of the blocks of B times their indicated signs, with the pairing convention fixed on both sides. It maps isomorphically onto \(p^\dagger U\), since B is split surjective and \(B p=B\). The restriction of B to \(p^\dagger U\) is an isomorphism by the preceding paragraph. This proves (8) is an isomorphism. Compose it with \(L^{n-i}\) and use the rational characteristic polynomial on degree i, again supplied by the trace formula. Cayley–Hamilton corrects (8) to the desired rational algebraic inverse. The empty degree is automatic.

This proves the Lefschetz parts of all three theorems. For the full range in Theorem 1 the low and high D ranges cover all codimensions, and the remaining middle Künneth projector is obtained by subtraction. The mixed signs and mixed numerical hard Lefschetz follow from Theorem B of the companion paper since complementary dimensions of spans of cycle classes agree in all degrees by B. Alternatively use D to obtain those equalities by numerical duality and ordinary hard Lefschetz. The numerical statements transfer to the rational cycle classes modulo homological equivalence by D, including after extension of those rational spaces to the reals.

## 6. Applications to families with singular fibers

**Proposition 5.** Let X be as before and \(f:X\to B\) a projective surjection to an integral projective base of dimension b. Either of the following conditions suffices for the Chow support property through q with \(s=b\).

1. For all geometric fibers, the dimension of the rational Chow group of j-cycles is at most one for \(0\le j\le q\).
2. The reduced geometric fibers have finite affine cell decompositions, by which we mean finite filtrations by closed subsets with affine spaces as successive differences (finite disjoint unions are allowed).

In (2) one may take all q. Geometric fibers here include those after extension to algebraically closed fields, so in particular the hypothesis applies over generic points of subvarieties after base change. Neither smoothness of B nor flatness of f is required.

**Proof.** Work after base change to a universal domain. Stratify the base into finitely many locally closed integral strata. After a finite surjection to each stratum there will be finitely many cycles, flat over the covering stratum, whose geometric fibers generate the needed Chow groups at every geometric point. The cycles of relative dimension j have total dimension at most \(b+j\).

Here are the details of existence. Work first at the geometric generic point of an integral closed subvariety of the base. In case (1), for each j at most the fiber dimension and at most q choose a nonzero effective j-cycle, for example by linear sections of a top-dimensional component. Spread it over a finite cover of an open and shrink to obtain flat families of constant nonzero degree, also making the fiber dimension constant on this open. On each geometric fiber the cycles then span by the dimension condition. In case (2) take closures of the cells. The finite filtration and the isomorphisms of the strata descend to a finite extension of the generic field. They spread on an open in its normalization, after shrinking the original integral base. Indeed the inclusions, the isomorphisms and their inverses are finite-presentation data. If starting from a reduced geometric generic fiber, spread the closed reduced model with its map into the family, which is a closed immersion and surjective on underlying points after shrinking. This is enough since nilpotents do not change cycles or rational equivalences. The cell closures spread as closed subschemes flat after further shrinking. On every geometric fiber their fundamental cycles generate by localization and the Chow groups of affine space. More explicitly, each such cycle restricts to the fundamental class on its open cell, and any extra components on the boundary are handled by the preceding steps of the filtration. The finite covers can be taken surjective over the shrunk open, since the bases are of finite type over a field. Noetherian induction on the complement gives the requested finite stratification.

Take the union in X of the closed images of all these families of relative dimensions at most j, for fixed \(j\le q\). Its dimension is at most \(b+j\). For any integral j-cycle on X with integral image D in B, restrict to the generic fiber over D. This is a cycle of dimension \(j-\dim D\). Over the algebraic closure of the function field express its class using the corresponding generators over a lift of the generic point to a covering stratum. Descend the finite rational relation to a finite extension, take normalized trace and close over D. All the generator contributions are supported on the indicated union. Localization leaves cycles with smaller-dimensional image, which are handled by induction on that dimension. This proves the proposition. \(\square\)

**Corollary 6.** If \(b\le2\) and every reduced geometric fiber admits such a cell decomposition, then all B, C, D and the strict mixed signs hold for X. This includes families of projective quadric hypersurfaces, allowing singular fibers and characteristic two. For \(b\le3\) over \(\overline{\mathbf F}_p\) the same cellular hypothesis gives all odd-degree Lefschetz inverses.

For quadrics the cellular assertion can be seen directly in every characteristic. Over an algebraically closed field a quadratic form with zero polar form in characteristic two is a square. A form of rank one in characteristic different from two also poses no problem. Otherwise one splits off a hyperbolic plane, writing the equation \(uv+Q'(z)=0\). For example an isotropic vector outside the polar radical is obtained in a nondegenerate polar plane over the algebraically closed field, and its partner can be made isotropic by adding a multiple of it. Where \(u\ne0\) one has an affine space. The remaining closed part is the projective cone with vertex \([0:1:0]\) over the smaller quadric in the z-coordinates, with the empty or identically zero case interpreted directly. Removing the vertex gives a line bundle over the smaller quadric, trivial over every affine cell. Lift a filtration by taking the cones on its successive closed parts and include the vertex. This proves the assertion by induction, starting with finite reduced point sets. Projective spaces arising as entire fibers also admit such a filtration.

For \(\dim X\le2\), the full conclusion follows directly from the degree and Picard cases, divisor comparison and the index theorem, so the dimension qualification in Theorem 1(3) causes no exception in Corollary 6.

## 7. Context and limits

The characteristic-zero comparison is C. Vial, [*Algebraic cycles and fibrations*](https://www.math.uni-bielefeld.de/~vial/algcycles-fibrations.pdf), Theorem 7.1, second bullet. It has the same initial range of Chow groups for niveau two. Its Section 7 works in characteristic zero, and its Proposition 7.4 treats complex quadric fibrations. See also R. Laterveer, *Algebraic varieties with small Chow groups*, J. Math. Kyoto Univ. 38 (1998), 673–694, on the decomposition and Hodge questions. In characteristic zero the Hodge metric provides strong splitting results. The present proof in arbitrary characteristic uses the numerical equality case in (4) twice, first to factor a balanced correspondence and then for a positive trace involution on a sum of primitive middles. Theorem 2 concerns only odd-degree inverses. In niveau three the two even components of bidegrees \((2,4),(4,2)\) need not be handled by this argument.

We use the ordinary weak and hard Lefschetz theorems, the algebraic Picard inverse and divisor comparison (see S. Kleiman, *The standard conjectures*, 1994), Katz–Messing on Künneth projectors over finite fields, de Jong's alterations, and the Chow operations of Fulton, *Intersection Theory*. The companion sign theorem is a proposed proof, not a hypothesis of comparison on the supports. The arguments for D and the degree projectors in Sections 2 and 3 can be read independently of it.

A support assumption in the stated range is essential to the argument. In particular there is no assertion that every smooth fivefold has its one-cycles supported on a threefold or that \(D^3\) holds for every fivefold by these methods.

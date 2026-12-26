# Bounded upper ramification detects the reduced Emerton–Gee locus

Paper proof for checking. The application is a dimension bound on vertical support in patching over CM fields. The result here is local and independent of automorphy.

## 1. Statement

Let K be a finite extension of Q_p, p odd, k a sufficiently large finite field of characteristic p, and r a continuous d-dimensional representation of G_K over k. Let R be its **framed** universal lifting ring in characteristic p. Let Z be the reduced closed subscheme of Spec R obtained by pulling back the reduced Emerton–Gee stack along the formal versal map and then taking the reduction. The conventions for this pullback and the algebraic locus are [EG, Lemma 8.1.3 and Remark 8.3.1]. For a real u>0 let Z(u) be the reduced closed subscheme cut out by the entries of

    r_univ(g) - 1,                    g in G_K^u

using upper numbering as in Serre, *Local Fields*, Chapter IV. One can equivalently work with strict cuts throughout by increasing the constants.

**Theorem.** One has Z(u) contained in Z for every u, and equality for all sufficiently large u. Consequently

    dim Z(u) <= d^2 + [K:Q_p] d(d-1)/2,                                 (1)

with equality and equidimensionality for all sufficiently large u. The stabilization threshold can be chosen independently of r after fixing K,d, using sufficiently large coefficient fields.

Equivalently, on a reduced complete Noetherian local k-algebra with finite residue field, a continuous framed deformation lies on Z exactly when **one** upper ramification group acts trivially on the whole family. There is no assumed common bound on the orders or the ranks over F_p of its finite quotients. In particular bounding the breaks separately for each Artin quotient would be insufficient. Effectivity here concerns the associated family of étale (phi,Gamma)-modules. No continuous representation on a discrete coefficient module is claimed.

Here [EG] is Emerton–Gee, [arXiv:1908.07185v4](https://arxiv.org/pdf/1908.07185v4), [CL] is Caruso–Liu, [arXiv:0805.4227v2](https://arxiv.org/pdf/0805.4227v2). We use the field of norms in [EG, §§2.1, 3.6], in particular Fontaine–Wintenberger and Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux*, Ann. Sci. ENS 16 (1983), §§1–3. The stack inputs are [EG, Proposition 3.6.3, Corollary 4.8.13, Theorem 6.5.1 and Lemma 8.1.3]. The argument needs no Breuil–Mézard multiplicity conjecture.

## 2. Field of norms estimates

Take the cyclotomic Z_p-tower K_i of K as in [EG], with union K_cyc. Write H=G_{K_cyc}, Gamma=Gal(K_cyc/K), E=X_K(K_cyc) for the field of norms, t for a uniformizer of E. Use v_E(t)=1 on algebraic extensions of E. For a finite Galois extension L/K killed above the upper cut c>0 (meaning G_K^c fixes L) let E_L/E be the extension corresponding to LK_cyc/K_cyc. Its Galois group is the image of H in Gal(L/K). Uniformly for such L the following hold.

1. The different of E_L/E has v_E at most a constant depending on K,c.
2. Given C>0, there is U>=c depending just on K,c,C such that every g in G_K^U acts on the integral elements of E_L by maps congruent to the identity to v_E-precision C. Its action on this field is defined by its action on the tower LK_i. The image of G_K^U in Gamma is open.

Here are details to keep track of the normalization when the degree grows. In K_i/K the inverse Herbrand functions psi_i satisfy sup_i psi_i(c)<infinity. Indeed the image of G_K^c in Gamma is open by local reciprocity since the tower is cyclotomic with finite unramified part. This bounds the integrand defining psi_i on [0,c]. By the subgroup rule the upper breaks of LK_i/K_i are bounded by psi_i(c). Hence the exponent of its different divided by e(LK_i/K_i) is bounded by 1+sup_i psi_i(c), by the different formula and change to upper numbering.

For fixed L the groups Gal(LK_i/K_i), their inertia groups and their ramification indices stabilize for large i and are identified with those of E_L/E. This follows from the field of norms equivalence and the residue field identification, or directly by taking i past the stabilization of the intersection with L and the residue fields. For an inertia element other than 1 the lower ramification number computed on a norm-compatible uniformizer is eventually the same at the finite levels as in E_L. In detail the valuation of a **nonzero** difference in the field of norms is the eventual normalized valuation of the differences of coordinates. Indeed at a fixed sufficiently high coordinate the difference is defined by the limit of norms of the differences further up the tower. Those norms preserve integer valuations in the totally ramified range. For a nonzero limit these integer valuations stabilize. Thus summing over inertia proves the first assertion.

For the second assertion put D_i=Gal(LK_i/K), e_i=e(LK_i/K_i). For c<s<=U the projection of D_i^s to Gal(K_i/K) is injective, since D_i^s acts trivially on L. It follows that

    [D_i^0 : D_i^s] >= e_i,        psi_{LK_i/K}(U) >= (U-c)e_i .

Thus on the integers in LK_i the differences under g have integer valuation at least (U-c)e_i, allowing a harmless rounding loss of one. For each fixed L pass to the field of norms as above and divide by the stabilized e_i to obtain the bound with U>c+C+1. Openness follows as at the start of the proof. This use of the *large* lower ramification index compensates for the possibly unbounded ramification of L/K.

## 3. Effectivity on a characteristic-p arc

Take A=k'[[x]] for a finite extension k'/k. Suppose V=A^d has a continuous G_K-action on which G_K^c is trivial. Put A_j=A/(x^j), V_j=V/x^j, L_j=K(V_j), E_j=E_{L_j}. Let

    B_j = O_{E_j} tensor_{F_p} V_j,
    D_j^+ = (B_j)^H,              D^+ = lim_j D_j^+ .

The action is diagonal. Write D_j for D_j^+[1/t], the usual étale phi-module with Gamma action by field-of-norms descent. The coefficient ring at j is E tensor_{F_p} A_j. Each D_j^+ is a full O_E-lattice in D_j by clearing denominators, and is compact. Frobenius acts on the first factor by p-th power and Gamma acts on invariants through the diagonal action of G_K.

Choose an integer b>=1 exceeding all the normalized different bounds in §2. Then, with M_j the image of D^+ in D_j^+,

    t^b D_j^+  subset M_j,        t^b B_j subset O_{E_j} D_j^+ .          (2)

For the first containment let l>=j. The inverse different is contained in t^(-b)O_{E_l}. Choose an integral basis containing 1 and take the element of the trace-dual basis corresponding to 1. Its trace is 1 and it belongs to the inverse different. Multiplying it by t^b gives a_l in O_{E_l} with trace t^b to E. Lift an invariant vector at j arbitrarily to B_l, multiply by a_l, and sum its Galois conjugates over Gal(E_l/E). This gives an invariant lift of t^b times the starting vector. In this calculation the image of B_l in O_{E_l} tensor V_j contains B_j. An invariant there with coefficients in V_j has its coefficients in O_{E_j} by descent. The finite-level lifts for all l give a compatible sequence by compactness of the finite products and the finite intersection property.

For the second containment let z_i, z_i^* be integral basis and trace-dual basis for E_j/E. Then t^b z_i^* are integral and

    sum_i z_i sigma(z_i^*) = 1 if sigma=1, 0 otherwise.

This is the separability idempotent identity. Applied to y in B_j it expresses t^b y as the sum over i of z_i times the invariant sum of conjugates of t^b z_i^* y. This proves (2).

The kernel of D^+ -> D_j^+ is x^j D^+. In fact divide a compatible system vanishing at j by x^j at levels l>j and view the resulting vectors with coefficients in V_{l-j}. They are H-invariant, so their field coefficients descend to O_{E_{l-j}}. Compatibility and uniqueness after division are immediate. In particular D^+ is separated and complete for x, is x-torsion free by the same description, and D^+/x^j=M_j. By (2), M_1 is a full lattice over O_E tensor_{F_p} k', a product of DVRs, of rank d in each factor (finite étale Galois descent). Lifting a basis modulo x and expanding successively in x gives

    D^+ free of rank d over B=(O_E tensor_{F_p} k')[[x]].

An issue in this construction is invertibility of Frobenius after inverting only t. Invertibility after x-adic completion would be insufficient. The multiplication map

    O_{E_j} tensor_{O_E} M_j  -> B_j

is injective, by torsion freeness and generic Galois descent, with image containing t^(2b)B_j by (2). Frobenius on B_j has images spanning B_j over O_{E_j}, since it fixes 1 tensor V_j. Therefore the span of phi(M_j) after this scalar extension contains t^(2pb)B_j, in particular t^(2pb) times the image of the displayed map. Faithful flatness over O_E gives

    t^(2pb) M_j  subset O_E phi(M_j).

The O_E-span here is also stable under the coefficients A_j. Pass to the limit using that the image of the linearized Frobenius on D^+ is a finite B-submodule and hence x-adically closed. It follows that the linearization on D=D^+[1/t] is surjective and thus an isomorphism, being a map between free modules of equal finite rank.

For continuity of Gamma on D we need the t-adic control on the lattice, with x treated as a coefficient. For any integer h>=1 take C=h+b in §2. All g in G_K^U act trivially on V_j and by maps differing from the identity by t^C on the integer coefficients of B_j. On M_j we get

    (g-1)M_j subset D_j^+ intersect t^C B_j
                = t^C D_j^+ subset t^h M_j

by invariance under H and (2). Passing to the limit and using openness proves the required continuity, also after inverting t by semilinearity. Thus D is an étale (phi,Gamma)-module over B[1/t] with coefficients A as in [EG, §§2.1–2.2, 2.7]. Indeed in characteristic p the field-of-norms coefficient ring is O_E with the uniformizer inverted, with completed coefficients before inversion. The uniformizer for a basic subfield defines the same lattice topology. The reductions of D modulo x^j are exactly D_j by (2). By [EG, §3.6] the formal map of the given representation is therefore induced by an actual map

    Spec A -> X_{K,d} .

Since A is reduced of characteristic p, this map factors through the reduced stack. More explicitly use the Ind-algebraic presentation in [EG, §3.4] and quasi-compactness of Spec A to factor through an algebraic stage, then its reduction. This proves the required effectivity.

We make explicit the passage back to the **framed** lifting ring. Let I_red be the ideal of the formal pullback before taking its reduction. At each j the module D modulo x^j and its descent identification with the module of V_j give the same point of the stack as the map R -> A_j from the given matrices in their chosen basis. Indeed the comparison is obtained from M_j contained in D_j^+ by inverting t. It is functorial for further reduction since the maps were defined inside the coefficient extension of the very same basis of V. The fiber product defining the pullback asks only for this isomorphism of objects and preserves the given framing on the R side. Thus the reduction of the actual map through the reduced stack kills I_red in **every** A_j, including j>1. It follows by separatedness that R -> A kills I_red, and by reducedness of A it kills its radical. The fact that the closed point alone lies in the reduced stack would say nothing about this conclusion.

## 4. Detecting the ideal and the converse

For a reduced complete Noetherian local ring in equal characteristic with finite residue field, the maps into k'[[x]] for all finite residue extensions jointly detect every nonzero element. To recall the proof, first pass to a component where the element survives. In a complete local domain of dimension at least two choose a height-one prime avoiding the element. There are only finitely many height-one primes over a given nonzero nonunit, and a nonzero element of the maximal ideal avoiding them yields such a prime by the principal ideal theorem. Repeat to dimension one, using catenarity and equidimensionality of the complete local domains. Normalize, using excellence and completeness, to get a complete DVR with finite residue field, hence a power series ring. Dimension zero just uses the constant arc.

Apply this to the reduced coordinate ring of Z(u). Each arc kills the ideal of Z by §3. Thus Z(u) is contained in Z. The dimension and equidimensionality of Z are [EG, Lemma 8.1.3] and its proof, taking the finite union over the Serre weights.

For the converse, [EG, Theorem 6.5.1 and proof of Lemma 8.1.3] gives finitely many regular Hodge types such that every irreducible component of the reduced stack occurs in the special fiber of one of the corresponding crystalline stacks. These types can be taken independently of r. By the formal pullback statement of [EG, Corollary 4.8.13] it suffices to prove a common upper break bound on each of the corresponding framed crystalline lifting rings modulo the coefficient uniformizer. We may extend the coefficient field. Twists used to put weights in a nonnegative interval do not affect the assertion at sufficiently high positive breaks, since mod p the cyclotomic character is tame.

Here is a verification that the bound really applies to the whole special fiber. Write S for one of the p-torsion-free reduced crystalline lifting rings and m for its maximal ideal. Its characteristic-zero integral points into finite extensions jointly separate elements by the defining closure property of the lifting ring. Given j, finitely many such homomorphisms suffice to make the kernel of their product lie inside m^j. Indeed S is compact and the open subsets of S on which the respective images are nonzero cover the compact complement of m^j. The image of the universal free module S^d in the product of the corresponding integral representations is a stable lattice in its Q_p-span. It surjects onto (S/m^j)^d since the kernel on modules is contained in m^j S^d. The span is crystalline with weights in the same bounded interval, by closure under subobjects. Its lattice thus has the reduction over S/(m^j,varpi) as a quotient killed by p. By [CL, Theorem 1.3(1)] the same upper group acts trivially for all j, independently of all point counts and residue degrees. Take a cut larger than their bound to allow the change of conventions. Pass to the limit and take the maximum over the finitely many types. This proves Z contained in Z(u) for large u and all assertions in §1.

## 5. Consequence for torsion conditions

Let R^square be the universal framed ring in mixed characteristic, with ring of integers O and uniformizer varpi. Let J be the intersection of the kernels of the local maps to finite Artin O-algebras for which the underlying torsion Z_p-representation is a quotient of two lattices in a semistable representation of weights in one fixed interval [a,b]. The same conclusion holds for crystalline in place of semistable. Put L=R^square/J. Then

    dim L/varpi <= d^2 + [K:Q_p] d(d-1)/2.                              (3)

Indeed for each j the universal module over L/m_L^j is a quotient of a submodule of a finite sum of the test modules. Use compactness of L and the open complement of each test kernel on L minus m_L^j, exactly as above. The allowed torsion category is closed under subquotients and finite sums by pulling back lattices. Apply this to the further quotient by varpi, and apply [CL] with exponent one. The theorem now gives (3). There is no assertion that L is flat, that its special fiber is reduced, or that arbitrary torsion objects are reductions of same-rank crystalline lifts. The argument bounds vertical components even when these stronger properties are unavailable.

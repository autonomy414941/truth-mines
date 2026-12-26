# A Chow restriction theorem by degeneration over every characteristic

Paper proof. Let k be an algebraically closed field of arbitrary characteristic. Use rational Chow groups. For a projective scheme X and a very ample invertible sheaf L write H for its first Chern class and set
\[
     A_p(X)={\rm CH}_p(X)_{\mathbf Q}/\!\sim_{\rm alg},\qquad
     Q_p(X)=A_p(X)/H A_{p+1}(X).
\]
Here p is a **dimension**, unrelated to the characteristic. Hyperplane multiplication on a possibly singular scheme means the first Chern operation.

## 1. Results

**Theorem.** Let X be a smooth connected projective n-fold, \(1\le r<n\), and \(d\ge r+1\). For the geometric generic hypersurface Y in \(|L^d|\),
\[
 \ker\bigl({\rm CH}^r(X)_{\mathbf Q}\longrightarrow
                         {\rm CH}^r(Y)_{\mathbf Q}\bigr)
     \ \subseteq\
     {\rm CH}^r(X)_{{\rm alg},\mathbf Q}
                      + H\,{\rm CH}^{r-1}(X)_{\mathbf Q}.                 \tag{1}
\]
The same holds simultaneously for all cycles on a very general member over an uncountable algebraically closed field. In particular the theorem applies to surfaces on fivefolds for \(d\ge4\), in **every characteristic**. In characteristic zero the cubic factorization argument gives the separate bound \(d\ge3\) independent of r.

In fact there is no exceptional prime divisor in this parameter space. That is, for every prime divisor B in the system, every \((n-r)\)-cycle carried by the geometric generic member over B pushes to zero in the ambient quotient \(Q_{n-r}(X)\). There is no bound on the degree of the cycle or on the field extension needed to define it. Neither a separability condition nor any conjecture on algebraic cycles is used.

The new point is a degeneration at a split member of such a putative divisor, with a completely independent auxiliary section. Arbitrary contact orders and inseparable multisections can occur. Two **Cartier** intersections over a curve, in a total space that may be singular, give compatibility at the double locus. After trace the compatibility is a rational Chow restriction statement one dimension lower. This bypasses the vanishing of logarithmic derivatives in positive characteristic.

## 2. Precise induction statement and elementary facts

We work with projective schemes X of dimension at most \(p+r\), where \(p\ge1,\ r\ge0\). Take finite-dimensional spaces \(V_j\) of sections of \(L^j\) for \(j\ge1\), allowing a kernel in the map to global sections, with \(V_1\) giving an embedding. Require that the sections represented by \(V_j\) contain products of j sections represented by \(V_1\), and that the product of sections represented by \(V_1,V_{j-1}\) be represented in \(V_j\). We use complete systems, their restrictions or the spaces of homogeneous forms in an embedding. The parameter spaces are \(P_j=\mathbf P(V_j)\) of one-dimensional subspaces, and the incidence \(I_j\subset X\times P_j\) is the universal zero scheme. Section multiplication can always be lifted bilinearly to the specified spaces by choosing linear splittings of the images.

Inductively we prove, for \(d\ge r+1\):

* **(E)** For every prime divisor \(B\subset P_d\), all p-cycles on the geometric generic member over B push to zero in \(Q_p(X)\).
* **(K)** Every \(z\in{\rm CH}_p(X)_{\mathbf Q}\) restricting to zero in \({\rm CH}_{p-1}\) of the geometric generic member over \(P_d\) has zero image in \(Q_p(X)\).

A generic section avoids the finitely many associated points of X and is a nonzerodivisor. Generic restriction in (K) is the refined Cartier restriction. We may discard isolated points, or a scheme of dimension strictly less than p if it is the whole scheme. Whenever X has a component of dimension at least p, all the systems have projective dimension at least one.

We record the needed facts, also to specify the changes of fields in the proof.

1. The groups \(A_p\) of a fixed projective scheme are unchanged under algebraically closed field extensions. For surjectivity, spread a cycle in a flat family over an integral variety over the smaller field, shrink, and use a point there. The parameter variety stays integral after base change from an algebraically closed field. For injectivity spread the finitely many relations, including connected curves, marked points, families and rational equivalences, and specialize to the smaller field. One can use smooth connected projective curves and a finite chain of them to express algebraic equivalence. Smoothness, geometric connectedness and flatness persist after shrinking, and the cycle identities specialize. Equivalently use integral flat families in Hilbert schemes and chains of curves. Nilpotents in X do not change the cycle groups. The same invariance follows for \(Q_p\). For a finite, possibly inseparable, extension, a normalized pushforward in rational Chow followed by extension to an algebraic closure averages the conjugates with their lengths. In these fixed ambient quotients it preserves the class by this invariance. A single Chow equality over an algebraic closure is defined over some finite extension by finiteness of its data.

2. For independent generic sections of one or several of the systems, all rational Chow classes on their intersection over the **parameter function field itself** are restrictions of ambient Chow classes, with dimensions increased upstairs by the number of sections. Indeed the total incidence is a succession of projective bundles over the fixed scheme, obtained from the kernels of the evaluation maps. The relative hyperplanes come from the parameter spaces. Extend cycles by closure and apply the projective bundle formula. Positive powers of parameter hyperplanes vanish over the generic point. The surviving pullback is the successive Cartier restriction, by flat pullback to the incidence and the universal equations. The same statement holds with extra independent projective parameters whose equations are not used, and with no equations it is the usual surjectivity under a purely transcendental extension. Such extension is also injective on Chow groups, by specialization along the independent variables. In particular all p-cycles on a geometric generic single section have zero push to \(Q_p\) of the ambient variety, by normalized trace, the projection formula and fact 1. This last assertion is about the fixed quotient after pushing to the ambient variety. It does not assert surjectivity on the Chow group over an algebraic closure.

3. If (E) fails, it is witnessed by the top p-cycle of an integral subscheme of a geometric generic member over B. Close the resulting point of the relative Hilbert scheme, using the projectivity of that scheme for the fixed Hilbert polynomial. Its reduced Zariski closure dominates B and is proper over it. The universal flat family has the same nonzero pushed class in \(Q_p(X)\) at **every** geometric point of this parameter variety, by connectedness and fact 1. Thus a member over any specialization in B carries such a cycle. We will also use a curve of these cycles over a curve mapping into B, after a finite cover, obtained by taking a closed point over the generic point of the curve and using properness.

4. It suffices for (E) to handle integral X with the parameter spaces replaced by their images on X. Indeed any irreducible component of a p-cycle lies in one of the integral components \(X'\) of the base. For \(\dim X'\ge p\) the locus of sections vanishing identically there has codimension at least \(p+1\), by very ampleness. Off that locus the linear projection to the space of restricted sections has affine-space fibers. The image of the generic point of B is either generic or generic in a divisor. The first case follows by fact 2, the second by (E) for the restricted system. Allowing a larger algebraically closed field at the generic point changes no pushed class, by fact 1 applied first to the geometric generic member itself. Push hyperplane multiples from \(X'\) to X to conclude. For the integral proof one takes the images in all degrees, so products of nonzero sections are nonzero.

## 3. From (E) to (K) and the base case

Let \(q:I_d\to X\) be the incidence projection and \(\xi\) the parameter hyperplane, \(l=\dim P_d\). For a class in (K), descend its vanishing to a finite extension and use normalized pushforward to get vanishing over the parameter function field. By Chow localization \(q^*z\) is represented by a rational combination of vertical cycles, that is, cycles of dimension \(p+l-1\) supported over proper closed subsets of \(P_d\). Now
\[
                             q_*(\xi^{l-1}q^*z)=z .
\]
One can compute by intersection with a general parameter line. All supports of parameter codimension at least two are missed, and the general fibers over the remaining parameter divisors have dimension p. The line meets those divisors in the flat locus and away from smaller exceptional sets. The resulting classes push to zero in \(Q_p(X)\) by (E), since on an integral flat family all those pushed classes agree modulo algebraic equivalence. Intersection multiplicities are harmless. More explicitly the divisors have dense smooth loci over the algebraically closed field and a general line meets them transversely. This proves (K). For \(r=0\), (E) is immediate by the codimension bound of fact 4, since a hypersurface not containing a component of dimension p cannot carry a p-cycle. This proves both base assertions.

## 4. Choosing a degeneration inside a parameter divisor

Assume \(r\ge1,\ d\ge r+1\), put \(f=d-1\), and assume the induction for \(r-1\) including (K) for arbitrary schemes as above. Suppose (E) fails. By Section 2 we may assume X integral, with honest spaces of sections and a bad prime divisor \(B=\{F=0\}\) in \(P_d\). The case \(\dim X\le p\) is already clear.

Pull back F under \(P_1\times P_f\to P_d,\ (s,t)\mapsto st\). It cannot vanish identically. Otherwise use fact 3 on a geometric generic product. Each irreducible component of the resulting p-cycle is in one or the other factor hypersurface, hence contributes zero by facts 1 and 2, a contradiction. For the very same reason no component of the pulled-back divisor can dominate **both** parameter spaces. A divisor not dominating one factor is the product of a prime divisor there with the entire other factor, by dimensions and properness. Since the pullback equation has strictly positive degree in each variable, there is a divisor in the first parameter space all of whose products with arbitrary t belong to B.

Fix a point s of that divisor over k, set \(S=V(s)\), and let t and u be independent generic sections in \(P_f\) and \(P_d\), with representatives chosen on affine charts. Write \(T=V(t), U=V(u)\), and
\[
              K=k(P_f\times P_d),\qquad D=S\cap T,\qquad R=D\cap U .
\]
We use the same notation after field extensions. The sections s and t are a regular pair along D in either order: s is a nonzero section on integral X, t is a generic nonzerodivisor on S, and the local regular sequence can be permuted. No smoothness or reducedness is required on S.

Choose \(s'\) such that \(F((s+\beta s')t)\) is not identically zero as a polynomial in \(\beta\). Such a choice is possible by nonvanishing of the pullback polynomial. Over \(\bar K\) take a curve branch through the origin of
\[
                 F\big((s+\beta s')t+\tau u\big)=0.
\]
The polynomial is nonzero, has zero constant term, and has no component \(\tau=0\), by the choice of \(s'\). Thus after normalization we have a smooth pointed curve mapping to B whose displayed section at the marked point is st and with \(\tau\) generically nonzero. The map is defined near the marked point since st is nonzero. By fact 3, after a finite cover and normalization, choose on the resulting family of hypersurfaces a flat family of p-dimensional subschemes with nonzero pushed class. Shrink the curve about a point above the origin. Let b be the local parameter, and write \(\tau=b^m v\) where m is a positive integer and v is a unit. In particular **m includes the ramification from the Hilbert multisection**. Neither this multisection nor the plane branch need be separable.

## 5. The two Cartier intersections

Write \(\mathcal Y\) for the family \((s+\beta s')t+\tau u=0\) over this curve and C for the top cycle of the chosen flat family on it. The special fiber is the divisor \(S+T\). The family of hypersurfaces is flat near the marked point because the fiber equation is a nonzerodivisor there. In particular b is a nonzerodivisor on \(\mathcal Y\). Delete only R in the special fiber and put a superscript circle on the corresponding opens.

On \(\mathcal Y^\circ\) there are effective Cartier divisors \(D_S,D_T\) supported on \(S^\circ,T^\circ\) with
\[
                     D_S+D_T={\rm div}(b^m).
\]
Near \(D^\circ\) their local equations are \(s+\beta s'\) and t in trivializations, since the product is \(b^m\) times a unit. They are nonzerodivisors because their product is. Off the opposing component use \(b^m\) on the indicated side and the unit ideal off its support. These definitions glue since at an overlap where the other factor is invertible the ideals agree. The Cartier divisor \(D_S\) restricted to \(T^\circ\) is exactly \(D^\circ\), cut out by s there, and \(D_T\) restricted to \(S^\circ\) is exactly \(D^\circ\), cut out by t. In particular there is **no additional m** on these restrictions.

Let \(A_S^\circ,A_T^\circ\) be the intersections of C with \(D_S,D_T\), in the Chow groups of \(S^\circ,T^\circ\) respectively. These groups may be identified with those of any thickenings with the same support. By additivity and commutativity of refined Cartier intersections we have
\[
\begin{split}
       A_S^\circ+A_T^\circ &= m[C_0^\circ]\quad
                       \text{after push to the open special fiber},\\
       A_S^\circ|_{D^\circ}&= A_T^\circ|_{D^\circ}
                                                  \quad\text{on }D^\circ .       \tag{2}
\end{split}
\]
Here \(C_0\) is the top cycle of the special fiber, using flatness. For the second equality intersect first with one divisor and then with the other in either order. Proper pushforward from a reduction commutes with the Cartier operation, so the displayed restrictions are precisely the two iterated intersections on their common support. This argument uses the Cartier commutativity theorem (Fulton, *Intersection Theory*, Sections 2.3–2.4), not regularity of the total space or semistable reduction.

Extend the two classes to \(A_S,A_T\) on S and T by localization. The identities become
\[
\begin{split}
 m[C_0]&=i_{S*} A_S+i_{T*} A_T+i_{R*} E_p
                                          &&\text{in }{\rm CH}_p(X_{\bar K})_{\mathbf Q},\\
 A_S|_D-A_T|_D&=i_{R/D*} E_{p-1}
                                          &&\text{in }{\rm CH}_{p-1}(D_{\bar K})_{\mathbf Q},
                                                                            \tag{3}
\end{split}
\]
where \(E_j\in{\rm CH}_j(R_{\bar K})_{\mathbf Q}\), inclusions are understood, and the first equation is pushed to X. The dimensions of R and its Chow groups need not be small. We must control **both** errors.

## 6. Trace and descent by one dimension

Descend the classes and identities (3) to a single finite extension of K, then apply normalized proper pushforward to K, keeping the same symbols for the traced classes. This is legitimate including for purely inseparable extensions. Refined Cartier restriction commutes with proper pushforward. In \(Q_p(X)\) the image of \([C_0]\) is still the chosen nonzero class, by fact 1. We have made no assertion that any individual summand of (3) over \(\bar K\) comes from the fixed ambient scheme by rational equivalence.

We are now over the purely transcendental field K with independent t and u. Precisely here fact 2 gives classes defined over k
\[
 \begin{array}{lll}
   a\in{\rm CH}_p(S)_{\mathbf Q},&
   y\in{\rm CH}_{p+1}(X)_{\mathbf Q},&
            A_S=a_K,\quad A_T=y|_T,\\
   e_j\in{\rm CH}_{j+2}(S)_{\mathbf Q}&&
            E_j=e_j|_R\quad (j=p,p-1).
 \end{array}
\]
The last restrictions are by T and U on S. In the second equality of (3) we may commute the two restrictions on y. Pushing the restriction by U back to D multiplies by dH. Thus
\[
                  \big(a-y|_S-dH e_{p-1}\big)|_D=0
                                \quad\text{in }{\rm CH}_{p-1}(D)_{\mathbf Q}
                                      \text{ over }K .                   \tag{4}
\]
This equality holds already over \(k(P_f)\), since u provides only independent transcendental parameters and all the data in (4) are defined before adding them. In particular it holds on the geometric generic degree-f section of S in the restricted system, with no need for completeness of that system.

Now \(\dim S\le p+r-1\), \(f\ge (r-1)+1\), and S may be reducible or nonreduced. Apply (K) in dimension one lower to (4). We obtain
\[
                       [a-y|_S]=0\quad\text{in } Q_p(S).
\]
Pushing to X kills the \(y|_S\) term in the quotient because it gives \(H y\). Thus \(i_{S*} A_S\) maps to zero in \(Q_p(X)\). The T term of the first equality of (3) gives \(f H y\). The remaining R term gives \(i_{S*}(fd H^2 e_p)\). All are zero in the quotient. This contradicts \(m[C_0]\ne0\) there. We divide by the **integer** m only in a rational vector space. Its image in k plays no role.

This proves (E) and hence (K), completing the induction and proving (1).

## 7. Simultaneous very general assertion

For an uncountable algebraically closed field choose a countable algebraically closed field \(k_0\) of definition of the embedding. Avoid all proper closed subsets of the parameter space defined over \(k_0\). A remaining point t gives the parameter function field embedded in k, and an algebraic closure thereof inside k. A cycle on the fixed X over k and its vanishing on the member t need not themselves be defined over this subfield.

Spread the cycle and vanishing relation over an integral variety over that algebraic closure, shrinking to a smooth flat setting. Specialize at a closed point there. Compatibility with restriction and rational equivalence gives a cycle over the geometric generic field, with the same vanishing and with the same class in the fixed ambient quotient by fact 1. Descend to a finite extension of the parameter field over \(k_0\) and take normalized trace to that parameter field. The class on the fixed X in \(Q_p\) is unchanged. Indeed each conjugate has the same class by invariance under algebraically closed extensions from \(k_0\). The resulting cycle comes from X over \(k_0\) by the purely transcendental Chow assertion of fact 2. Apply (K) over \(k_0\). This works at once for all input cycles and proves the stated quantifier.

## 8. Consequences and comparison

* In the smooth case if \(2r\le n\), every class in the kernel of (1) is homologically zero. Pushing forward the vanishing gives \(H z=0\) in rational cohomology, and (1) gives \({\rm cl}(z)=H\,{\rm cl}(v)\). Hard Lefschetz is injective for \(H^2\) on degree \(2r-2\) in this range. For \(2r<n\) the homological implication alone is already weak Lefschetz. For \(r=2,\ n\ge4\), the entire kernel is algebraically trivial by the divisor theorem. No assertion of Chow injectivity on the algebraically trivial subgroup is being made.
* In dimension three, any **homologically trivial** codimension-two cycle in the kernel is algebraically trivial: in (1) the divisor v satisfies \(H\,{\rm cl}(v)=0\), so use hard Lefschetz in degree two. Thus a cycle surviving in the codimension-two Griffiths group of the threefold gives a nonzero rational zero-cycle on the geometric generic cubic section of every very ample embedding. Over the complex numbers this applies, for example, to the Ceresa cycle on the Jacobian of a very general genus-three curve (Ceresa, *C is not algebraically equivalent to \(C^-\) in its Jacobian*, 1983).
* For \(n=5,\ r=3\), a numerically trivial cycle z in the kernel of restriction to the geometric generic quartic satisfies \({\rm cl}(z)=H\,{\rm cl}(v)\) with \(v\) algebraic of codimension two. Consequently if \(H:N^2\to N^3\) is injective, v is numerically trivial. If in addition numerical and homological equivalence agree in codimension two, z is homologically trivial. In characteristic zero both inputs hold by classical Hodge theory (Lefschetz on divisor classes, hard Lefschetz and Hodge–Riemann, as in Lieberman's standard-conjecture arguments). There the cubic factorization theorem already gives the corresponding degree-three statement. In positive characteristic the present theorem itself has neither cohomological assumption. They are required only for the stated final implication to vanishing.
* For comparison, the classical result over the complex numbers of Di Gennaro–Franco–Marini, *A Griffiths' theorem for varieties with isolated singularities*, arXiv:1007.0891, Theorem 6(a′), detects a **fixed** cohomologically nonzero middle cycle with homologically trivial restriction by Abel–Jacobi nonvanishing in degree at least three on a smooth ambient variety. The present statement treats the ambient quotient by algebraic equivalence and hyperplane multiples, also above middle codimension and in positive characteristic. Nori's Noether–Lefschetz conjecture on Chow groups predicts actual injectivity in sufficiently high degrees over the complex numbers (see Patel–Ravindra, *Lefschetz theorems for torsion algebraic cycles in codimension 2*, Conjecture 1.2). The quotient and the rational equivalence hypothesis on the restriction in (1) are essential to what has been proved here.

The use of trace in Section 6 is decisive. Without it a cycle on the moving component or on the double error locus need not be the restriction of an ambient class in rational Chow. The proof does not show that algebraic or numerical triviality of the restricted cycle suffices.

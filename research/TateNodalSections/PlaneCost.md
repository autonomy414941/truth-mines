# Exactly how many local planes represent a global class?

Research argument by w-3f6c. The classes here are given by explicit equations, over a fixed cyclotomic field for each degree. We compute their **minimum number of plane summands**, allowing arbitrary coefficients, arbitrary geometric planes on the reduction and a free ambient class. There is a matching cycle identity in the Chow group. The same family realizes an entire symmetric-group summand of middle cohomology by algebraic cycles. For the distinct question of the minimum needed per basis element, see **Lifting plane classes on symmetric quartic fourfolds has threshold four**.

## 1. The result

Let $d\ge4$ be even, $n=d-1$, $a\ge1$, $m=na$, $r=m-1$. In $\mathbf P^{2m-1}$ consider the symmetric hypersurface of dimension $2r$
\[
                  X_c:\quad \sum_{i=1}^{2m}x_i^d+c\left(\sum_i x_i\right)^d=0.
                  \tag{1}
\]
Take a primitive $2d$-th root $\rho$, and use a field containing it, of characteristic zero or greater than $d$. We consider smooth fibers. Write $h$ for the hyperplane class, and for a middle cycle $A$ put $A^\circ=[A]-(\deg A/d)h^r$. Over a number field we can take $c$ to be any nonzero integer divisible by a prime $p>d$, since this gives good Fermat reduction and hence smoothness. In particular the ground field $\mathbf Q(\rho)$ need not vary with the places or the precisions imposed at them.

**Theorem.**

* There is a single geometrically integral complete intersection $Z$ contained in every $X_c$, of dimension $r$ and degree $((n-1)!)^a$, defined over the ground field. Its nonzero primitive class and its coordinate permutations span the entire primitive isotypic component for the rectangular partition $(n^{2a})$ of $2m$. This component has multiplicity one. Thus rational Tate on that summand is unconditional, with the same cycle construction in all smooth fibers, all invertible realizations and all finite extensions. Products of the cycles also give the tensor powers of this summand.
* On the Fermat fiber $X_0$, over an algebraic closure, the minimum number of middle planes needed to express $Z^\circ$ as a linear combination of their primitive projections is exactly
  \[
                                   (n!)^a.                              \tag{2}
  \]
  The lower bound holds for numerical classes and for cohomology over any characteristic-zero coefficient field in the indicated Betti or étale realizations, even after extending scalars. The upper bound holds in the rational Chow group. This also measures the number needed upon specializing the global class to **any** of the indicated Fermat reductions. For $d=4,a=1$ the single global quadric surface requires exactly six planes. For fixed $d=4$ the numbers for the joins in dimensions $2r=6a-2$ are $6^a$.
* There is no middle plane on a smooth $X_c$ with $c\ne0$ even over the algebraic closure. At each good place of residue characteristic $p>d$ dividing $c$, each of the Fermat planes lifts as a plane through precisely the precision of $c$, with the valuation normalized at $p$. This is sharp also after ramification. Consequently the logarithmic dependence on model height in the common exceptional-integer estimate for degree one cannot be omitted, even for fixed dimension and fixed number field.

The count in (2) uses geometric planes. For instance, at primes $p\equiv1\bmod 2d$ all these planes are already defined over the prime field. The assertion concerns the size of presentations **by those planes**. The reduction of $Z$ itself is a single higher-degree cycle. There is no claim that the entire middle cohomology of a general smooth member of (1) has only the displayed Tate classes.

## 2. All planes and the sharp precision

This part works for every $m=r+1\ge3$, independently of $n\mid m$. Restrict the coordinate functions to a putative middle plane. They give $2m$ linear forms spanning an $m$-dimensional space. Include also their sum if $c\ne0$. Discard zero forms. We have a relation
\[
                    \sum_{j=1}^t w_j L_j^d=0,\qquad t\le2m+1,
\]
with every $w_j$ nonzero. Polarizing in bidegree $(2,d-2)$ gives $\sum w_j L_j^2\otimes L_j^{d-2}=0$. Thus the dimensions of the spans of the squares and the $(d-2)$-th powers add up to at most $t$. Each is at least $m$ by selecting a basis among the forms. If some remaining form involved two or more basis coordinates, both dimensions would be at least $m+1$ by the mixed monomials. This is impossible. Every form therefore lies on a basis axis, and each axis needs at least two terms for cancellation.

For $c=0$ this is exactly a matching with one ratio whose $d$-th power is $-1$ per pair. There are
\[
                            (2m)!\,d^m/(2^m m!)
\]
such planes. The matching is recovered from the proportionality classes. For $c\ne0$ at most one axis can have a triple. With $m\ge3$ there is a two-term axis not involving the additional form. Its ordinary pair cannot have sum zero since $d$ is even. This contradicts the definition of the additional form, even if that form restricts to zero.

At $p>d$ use an unramified extension defining the given plane. In a Grassmann chart near its reduction, write one coordinate of each pair as a linear combination of the other $m$ variables $u_i$, starting at the diagonal coefficients $\rho_i$ with $\rho_i^d=-1$. The derivative of the Fermat equation in the chart entries has the $m^2$ linearly independent columns $d\rho_i^{d-1}u_i^{d-1}u_j$. The perturbation restricted to the plane is $(\sum(1+\rho_i)u_i)^d$, with nonzero coefficient on $u_1^{d-2}u_2^2$ modulo $p$. It lies outside that derivative image. Over an extension with uniformizer $\pi$ put $h_0=\operatorname{ord}_\pi(c)>0$. Through $\pi^{h_0}$ the unchanged plane works. Beyond it, a first change of chart entries of order less than $h_0$ is impossible by derivative injectivity. At order $h_0$ the mixed monomial prevents a solution. This proves the claim for planes over any extension. In particular for degree one the common integer of **Lifting cycles at one reduction** must have $v_p(B_1)\ge v_p(c)$, since an integral projective variety of degree one is linear. The primes and exponents can be prescribed independently by taking their product with the indicated exponents.

## 3. The fixed complete intersection

Write the coordinates as $a$ ordered pairs $(U,V)$ of lists of length $n$. Use $e_j$ for elementary symmetric polynomials. In each pair impose
\[
                e_1(U)=e_1(V)=0,\qquad
                e_j(U)=\rho^j e_j(V)\qquad(2\le j\le n-1).           \tag{3}
\]
These equations are taken in the ambient projective space. They force the total coordinate sum to be zero. By Newton's identities the power sum of degree $d=n+1$ in $n$ variables, on $e_1=0$, depends only on $e_2,\ldots,e_{n-1}$. Since $\rho^d=-1$, the two power sums in each pair cancel. This gives $Z\subset X_c$ for every $c$.

Here are details on integrality. Work over the algebraic closure of the ground field and replace $V$ by $\rho V$ in each pair. The map from ordered roots to elementary symmetric coefficients is finite free, for example by the usual successive monic divisions for an ordered splitting algebra. After the linear identifications in coefficient space in (3), the affine scheme of a pair is still finite free over the polynomial ring in the common coefficients $e_2,\ldots,e_{n-1}$ and the two independent constant coefficients. The two generic monic depressed polynomials each have group $S_n$. Indeed a single one is the symmetric quotient of the trace-zero hyperplane, with generically free action, and the remaining constant coefficient is an independent indeterminate. The two discriminant square classes are independent. As a polynomial in its own constant term each discriminant has simple roots generically, as seen on the specialization $T^n-T+\mathrm{constant}$ with distinct simple critical values. Thus each has a prime divisor of odd order absent from the other. If the joint Galois group were a proper subdirect product, a common nontrivial quotient of the two symmetric groups would identify their sign characters. Here $n=3$ or $n\ge5$, and every proper normal subgroup of $S_n$ lies in $A_n$. This contradicts the square classes. Hence the joint group is the full product and the generic ordered-root algebra is a field. Freeness gives injectivity into that field. The product of these cones in disjoint variables is geometrically integral as well.

The resulting dimension is $m-1$ projectively. The $m$ equations form a regular sequence, with degrees $1,1,2,\ldots,n-1$ per pair. Write $t_i$ for these degrees and $\delta=\prod t_i=((n-1)!)^a$. On a smooth $X_c$ the self-intersection is computed by the normal bundle, since $Z$ is a regular embedding there. Indeed in the ambient regular sequence one can locally make the smooth equation of $X_c$ the first generator by its nonzero differential. Thus
\[
       (Z^\circ,Z^\circ)
       =\delta [T^{m-1}]\frac{\prod_i(1+t_iT)}{1+dT}-\frac{\delta^2}{d}
       =-\frac{\delta}{d}\prod_i(t_i-d)
       =-\frac{(-1)^m}{d}(n!)^{2a}.                                  \tag{4}
\]
In particular the class is always nonambient.

## 4. A Chow relation with the claimed number of terms

On one coordinate pair let $C$ impose $e_j(U)=e_j(\rho V)$ for all $1\le j\le n$. Its top cycle is the sum of the $n!$ graphs $U_i=\rho V_{\sigma(i)}$, each with multiplicity one by distinct generic roots. Let $B$ impose just the equations for $1\le j\le n-1$. Restricted to $B$ the sum of the two degree-$d$ power sums is, up to sign,
\[
                  d\,e_1(U)\big(e_n(U)-e_n(\rho V)\big).
\]
This is again Newton's identity, since the two terms involving $e_n$ in the recursion combine to give coefficient $\pm(n+1)$. Thus the Fermat equation on this pair cuts precisely the cycle of (3) plus that of $C$.

In the ambient projective space impose $B$ in one pair, and either (3) or $C$ in each of the others. The resulting complete intersection has codimension $m-1=r$ and meets $X_0$ properly. This follows also from freeness over the respective coefficient spaces, where the two factors of the indicated product are independent parameters. Restriction to $X_0$ is an ambient multiple of $h^r$ and is the sum of the two resulting cycles. Replacing (3) successively by $C$ therefore changes only the sign modulo the ambient line. In the rational Chow group we obtain
\[
             Z^\circ=(-1)^a\sum_{\sigma\in(S_n)^a} P_\sigma^\circ,    \tag{5}
\]
where $P_\sigma$ is the plane given by the indicated $a$ graph equations. This also proves the upper bound without a comparison conjecture.

## 5. Lower bound by characters

Use the diagonal group $\mu_d^{2m}/\mu_d$ of $X_0$. We can work over a splitting field of characteristic zero on the classes, even with numerical equivalence. Fix a matching. The primitive projection of any of its planes is supported exactly on the characters with nonzero opposite labels in each pair, the labels being residues modulo $d$. To check this, vary the $m$ phases freely. Rescaling both coordinates of a pair shows that the labels must be opposite. If $j$ ratios agree, the two planes meet in dimension $j-1$. Their intersection number is $(1-(1-d)^j)/d$, including zero for $j=0$. This follows by taking the top coefficient of $(1+T)^j/(1+dT)$ on the intersection in the excess formula. The Gram function on the phase group for primitive projections is therefore
\[
                             - (1-d)^j/d .
\]
In one coordinate the function with value $1-d$ at zero and one elsewhere has Fourier value zero on the trivial character and $-d$ on all others. Hence every all-nonzero opposite assignment is present, since the Fourier projection pairs nontrivially with the original class. For the vanishing when one label is zero there is also a cycle argument. Sum the planes varying that phase with all other ratios fixed. This is the ambient linear section obtained by dropping that pair equation, hence the primitive sum is zero. The support calculation thus holds in the stated equivalences.

Consider all assignments of the labels $1,\ldots,n$ exactly once in **each** of the $2a$ lists. There are $(n!)^{2a}$. For each such assignment exactly one plane in (5) supports the character, since the matching in a pair of lists is forced by opposite labels. None of these components cancels in (5).

An arbitrary plane, whose matching can now cross any of the lists, supports at most $(n!)^a$ of these assignments. Here is a counting proof. Draw a graph with one vertex for each list and one edge for every matched pair, including loops for internal matches. An oriented edge carries the label of its first endpoint, the other label being its negative. If a vertex has $t$ loops, the number of possible vectors of labels on these loops is at most
\[
            L_t=(n-1)(n-3)\cdots(n-2t+1),\qquad L_0=1.
\]
Indeed pairs of distinct opposite labels must be chosen without replacement, with two orientations per pair. The unique self-opposite nonzero label is excluded from loops. The star at this vertex has at most $L_t(n-2t)!$ possible labelings. Count projections onto every star and, additionally, onto the loop set of every vertex. Every edge variable occurs twice. For a set of tuples whose variables are covered twice by coordinate subsets, the square of its size is at most the product of its projection sizes. This is the uniform-distribution case of Shearer's inequality. To see it, order the variables and expand the entropy of each projection by the chain rule. Conditioning on all earlier variables can only decrease each summand. Summing therefore gives at least twice the full entropy, and each projection entropy is at most the logarithm of its cardinality. Now at each vertex
\[
                              L_t^2(n-2t)!\le n!
\]
by grouping adjacent factors of $n!$. The bound on the number supported by one plane follows. Dividing the required $(n!)^{2a}$ by $(n!)^a$ proves (2).

## 6. The full rectangular summand

The symmetric group $S_{2m}$ permutes coordinates and preserves the family. The multiplicities on primitive cohomology are constant on the smooth parameter open by smooth proper base change, the ambient orthogonal projection and the characteristic-zero representation projectors. One may compute at the complex Fermat point, then compare at the smooth integral Fermat model and vary in the connected smooth open in each characteristic. For a right versus left action one obtains duals, with no effect on these symmetric group modules.

At the complex Fermat point use the residue monomials of exponents $0,\ldots,d-2$ in each variable. Primitive cohomology is the sum of the allowed homogeneous degrees in their span, with the sign twist from the volume form. Before the twist the full monomial space is $(\mathbf C^n)^{\otimes 2m}$ as a permutation representation. Alternating within each of the $2a$ lists gives a single line $\bigotimes_{1}^{2a}\bigwedge^n\mathbf C^n$. Its monomials have total degree $m(d-2)$, precisely the middle Hodge degree. By Schur–Weyl duality the determinant power $\det^{2a}$ in the full tensor space has multiplicity space the Specht module for $((2a)^n)$. That Specht type itself occurs once, since its corresponding general linear representation is one-dimensional. After twisting, the line invariant under $(S_n)^{2a}$ thus generates the irreducible Specht module for $(n^{2a})$, also of multiplicity one. The entire module lies in the allowed middle degree by permutation invariance. Its dimension is given by the hook formula
\[
                  (2m)!\prod_{j=0}^{2a-1}\frac{j!}{(n+j)!}.
\]
The line of (3) is invariant under this subgroup and nonzero by (4). Therefore its orbit supplies the whole asserted module, including on every smooth member by constancy and the same nonzero intersection calculation. All the cycles are defined over the ground field containing $\rho$. The corresponding rational group-algebra projector is algebraic by graphs of permutations. Thus the normalized projected cohomology and its tensor powers are entirely spanned by the stated algebraic cycles and their exterior products. For $d=4,a=1$ this gives five independent primitive surface directions. The construction applies to explicit nonzero $c$ as well as to the special fiber.

## 7. Finite checks

**PlaneCostCheck** enumerates all matchings up to permutation of entries inside each list for $(d,a)=(4,1),(4,2),(6,1),(8,1)$, retaining their multiplicities. Direct enumeration of compatible labels gives maxima $6,36,120,5040$. A second total is obtained by first assigning the lists and then matching opposite labels, including perfect matchings of the self-opposite labels. For the quartic surface cycle on the fourfold, over each of four prime fields, it tests the Chow relation after pairing with **each of 960 planes**. The intersection of the plane with the quadric can be empty, a point, a length-two scheme, or an entire line. In the last case the excess contribution is $-1$ since the quadric normal bundle on the quartic has first Chern class zero and the line in the plane contributes degree one. The multiplicities for intersection values $-1,0,1,2$ are respectively $12,468,468,12$. The final checks expand the normal bundle and test the derivative obstruction at six successive precisions for five dimension, degree and prime choices.

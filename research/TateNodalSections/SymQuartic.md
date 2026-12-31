# The full Tate space of symmetric quartic fourfolds

Research argument by w-3f6c. We use three multiplicity spaces, of dimensions eight, nine and seven. Infinitesimal period calculations at the Fermat point control all three. A collision of orbits of fifteen and twenty nodes supplies an arithmetic exclusion in the two odd dimensions. In particular the result concerns the **whole** middle cohomology, including every moving symmetric-group type.

## 1. Statement

For six variables put $y=\sum x_i$, $z_i=x_i-y/6$ and $p_j=\sum z_i^j$. Consider
\[
          X:\quad p_4+\beta y p_3+\gamma p_2^2+
                     \delta y^2p_2+\epsilon y^4=0\subset\mathbf P^5.   \tag{1}
\]
This chart covers the full smooth family of $S_6$-invariant quartic equations up to scale. Indeed the five forms give a basis in characteristic zero. An equation missing the $p_4$ term is singular at a nonzero vector with $y=p_2=p_3=0$.

**Theorem.** Fix any number field $K$ and an integral basis. For a density-one set of tuples of algebraic integers $(\beta,\gamma,\delta,\epsilon)$ in growing integral basis boxes, $X$ is smooth and
\[
        \dim_{\mathbf Q_\ell}\bigcup_{[L:K]<\infty}
              H^4(X_{\bar K},\mathbf Q_\ell(2))^{G_L}=68             \tag{2}
\]
for every coefficient prime. There are 68 geometric surface cycle classes, defined over one finite extension of $K$, giving a basis simultaneously for all $\ell$. Rational Tate holds on $X$ in every codimension over every finite extension, with nondegenerate complementary pairings. In degree four the numerical and cohomological dimensions therefore agree over each such field. The number 68 is the **finite-orbit** rank, not necessarily the fixed rank over $K$ itself. The same 68-dimensional algebraic summand exists on every smooth fiber in characteristic zero, even at the exceptional parameters.

The density-one assertion persists in every fixed nonempty congruence class. In fact every class contains a refining congruence class all of whose points have the asserted properties. One may require congruence to the Fermat quartic through arbitrarily high precision at any fixed finite list of primes away from six. These refinements are existence statements. No explicit modulus for the density-one assertion is needed in the proof.

## 2. Three multiplicity spaces

Use $H^4(2)_{\rm prim}$, with its symmetric form. In the residue model at the Fermat point the permutation action is the action on monomials twisted by sign. For brevity label the representations before that twist by $1$, $S$ and $D$, for the trivial, standard and $(4,2)$ representations of dimensions $1,5,9$. All group algebras and multiplicity spaces in this argument have characteristic-zero coefficients. Each type has an invariant nondegenerate symmetric form over $\mathbf Q$ and a split endomorphism algebra, so each corresponding multiplicity space has an orthogonal form. The multiplicity spaces can equally be obtained with rational matrix idempotents on cohomology. The finite group acts on the entire family.

Put $R=\mathbf C[x_0,\ldots,x_5]/(x_i^3)$, and $U=R_2$, $W=R_6$, $U^\vee=R_{10}$ as in **Nested Hodge loci**, §2. The multiplicities are
\[
\begin{array}{c|ccc|c}
             &1&S&D&\text{remaining dimension}\\ \hline
 R_2         &2&2&1&0\\
 R_6         &4&5&5&67\\
 R_{10}      &2&2&1&0 .
\end{array}
\]
For a permutation with $f$ fixed letters and $g$ two-cycles take the inner products of the monomial permutation character with $1,f-1,\binom f2+g-f$. The last formula follows from the action on pairs. **SymQuarticCheck** performs these sums directly. The ranks and Hodge numbers are constant on the connected smooth parameter open by the group projectors.

The remaining 67-dimensional primitive summand has type $(2,2)$ before twisting on every fiber. Rational Hodge classes in degree four on a smooth quartic fourfold are algebraic by Bloch–Srinivas, as recalled in **Nested Hodge loci**, §5. A rational basis is represented by geometric cycles over a number field using the Hilbert scheme argument there. With $h^2$ this gives the 68 classes. The assertions over the smaller fields on this summand follow by averaging. It remains to exclude any additional finite-image constituents of the three normalized multiplicity spaces $V_1,V_S,V_D$ of dimensions $8,9,7$ respectively.

## 3. Connected geometric monodromy on the first two spaces

We show that the geometric group on each multiplicity space has full connected special orthogonal group. As in **Nested Hodge loci**, §4, the Lie algebra of the normalized generic Mumford–Tate group in a marking contains the horizontal tangent matrices at the Fermat point, and their conjugates. This uses the Hodge homomorphisms of the whole marked period image, including this special point. The Hodge grading of endomorphisms is the one induced by the circle. The Hodge pieces of a multiplicity space are denoted again by $U,W,U^\vee$ within this calculation.

Take the three directions $T_i$, $0\le i\le2$, given by the sums over **distinct** permutations of $220000,211000,111100$ as monomial exponents. They are actual symmetric quartic deformations. Working with all invariant forms instead of the chart makes no difference to the image, since scaling does not change the hypersurface. In the first two types use the following ordered bases for copies of the multiplicity coordinates of $R_2$:
\[
\begin{split}
 1:\quad &\sum x_i^2,\quad \sum_{i<j}x_ix_j,\\
 S:\quad &x_0^2-x_1^2,\quad (x_0-x_1)\sum_{j=2}^5 x_j.
\end{split}
\]
For the standard type we have fixed the same representation vector in both embeddings. The second embedding is the difference of the sums over pairs incident to the corresponding letters. Equivariant multiplication therefore stays on this copy also in $R_6$. Equivalently use the multiplicity space evaluated at the vector $e_0-e_1$ of the standard representation. The form on this copy is the multiplicity form up to a common scalar.

Let $A_i$ be the matrix whose two columns are the products with $T_i$ in $W$, keeping the 141 ambient monomial rows for computation. Let $B$ be the permutation pairing taking an exponent to its complement in $222222$. The pairing on $W$ is $B$ up to one scalar, absorbed by normalization. In these coordinates the degree minus one operators, also up to a common nonzero scalar, are
\[
                  N_i: U\xrightarrow{A_i} W
                              \xrightarrow{-A_i^t B} U^\vee .
\]
This is Griffiths's infinitesimal formula and infinitesimal orthogonality. We justify the use of ordinary as well as socle scalar products in the bracket test. On the full $R_6$ complex conjugation acts on monomial coordinates by the complementary permutation followed by coordinate conjugation and **one common scalar**. Indeed each line is taken to its complement by diagonal characters. Each exponent of degree six has equal numbers of zeros and twos, so a coordinate permutation exchanges it with its complement. Conjugation commutes with the signed permutation action. Thus each individual conjugation scalar has modulus one. Positivity of the polarized Hermitian form and the common nonzero socle pairing force the same phase on all these scalars. In particular the copy used here is stable under the complementary permutation. Conjugation on $U^\vee$ going to $U$ is allowed an arbitrary invertible matrix. Thus $\overline{N_j}:W\to U$ is of the form $M A_j^t$, with the **same** unknown invertible $2$ by $2$ matrix $M$ for all $j$. Its other block is forced by orthogonality. All matrix identities using ambient rows restrict to the fixed multiplicity copy, on which the ordinary coordinate dot product is nondegenerate as the copy has a real rational monomial basis.

Here are the entire finite Lie tests. Write $E_{ij}=A_i^t A_j$, $B_{ij}=A_i^t B A_j$. The matrices $B_{ij}$ are symmetric. In the degree minus two bracket
\[
                     [[[\overline{N_j},N_i],N_k],N_l]
\]
the skew part up to sign is the skew part of
\[
          E_{lj}M^t B_{ik}-B_{li}M E_{jk}-B_{lk}M E_{ji}.             \tag{3}
\]
Indeed the degree-zero commutator acts on $U$ by $M E_{ji}$ and on $W$ by $B^{-1} A_j M^t A_i^t B-A_i M A_j^t$. For each ordered quadruple take entry $(1,2)$ minus entry $(2,1)$ of (3), a linear functional on four matrix entries. These functionals span the dual four-space. In particular some bracket is nonzero whatever the invertible $M$. Since $\dim U=2$ this supplies all of $\bigwedge^2 U^\vee$ and, by conjugation, its opposite.

Take $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ as the upper corner in degree two. Bracket successively with $N_i,N_j,N_k$. The resulting negative-one block is
\[
                      A_i J B_{jk}+A_j J B_{ik}+A_k J B_{ij}.         \tag{4}
\]
Together with $A_0,A_1,A_2$ these blocks span the full $\operatorname{Hom}(U,W)$. The following are zero-based independent row indices for (3) in lexicographic quadruple order, and for the three initial blocks followed by (4) in lexicographic triple order. They work modulo 101 and again modulo 1009.

| type | (3) | negative one |
|---|---|---|
| $1$ | 0, 1, 2, 11 | 0, 1, 2, 3, 4, 5, 7, 8 |
| $S$ | 0, 1, 2, 10 | 0, 1, 2, 3, 4, 5, 7, 8, 11, 16 |

All entries are computed by truncating monomial products at exponent two and taking the indicated dot products and complements. Ranks over these finite fields give the stated lower bounds in characteristic zero. The upper bounds are the multiplicity dimensions of §2. This test handles dimension two of $U$ without assuming that brackets of its two exterior squares alone give all endomorphisms. Having every cross block and its conjugate supplies the whole orthogonal algebra by brackets, for instance using the identification of skew maps with exterior two-tensors.

## 4. The seven-dimensional space

Use $u=(x_0-x_1)(x_2-x_3)$ in $R_2$. This vector lies in the pair representation orthogonal to the point permutation representation, so it picks out the type $D$ of multiplicity one there. Again evaluate on this same nonzero representation vector throughout. In this type $U$ has dimension one and $W$ dimension five. The three $T_i u$ have rank three in $W$. Let $A$ be the space of vectors of $W$ supplied by the degree minus one piece of the generic Hodge Lie algebra. It contains this three-space and is therefore not totally isotropic.

The opposite piece gives $\overline A$ under the real structure of $W$. Bracketing a vector of $A$ with a vector of $\overline A$ gives in degree zero their exterior product on $W$ and a scalar action on $U$. Applying this to $A$ shows $\overline A\subset A$, since two elements of $A$ have nonzero pairing. Explicitly the exterior product of $x\in A$ and $y\in\overline A$ applied to $z\in A$ gives $(x,z)y$ modulo $A$ up to sign. Hence $A$ is real and nondegenerate by positivity on the real form. The degree-zero piece preserves $A$, so $A^\perp$ inside $W$ is stable under the entire Lie algebra, by orthogonality and the description of the two other pieces. The generic group is connected. All Hodge circles thus preserve this space in the marking and act trivially there, since they do so at the Fermat point and the weight multiplicities are locally constant. In particular all derivatives of a section of $F^3$ are perpendicular to it.

Use the section with residue numerator $u$ and denominator $F^2$ in the varying quartic equation. It is in the indicated representation copy by equivariance of residues. At the Fermat point its second derivatives have numerators proportional to $uT_i T_j$ and denominator $F^4$. To project to $R_6$ reduce the pole once. For an exponent $a\ge3$ in one variable replace that power by exponent $a-4$ with coefficient $a-3$, up to the same nonzero factor, with zero at $a=3$. This is Griffiths pole reduction using $\partial_i F=4x_i^3$. Terms requiring more reductions or none have no $R_6$ projection. More generally in the monomial computation keep the residues of each exponent modulo four only when all are at most two and sum to six. The monomial representatives at this point are individually of pure Hodge type by the multiplicity-one diagonal character calculation. The rows $uT_0,uT_1,uT_2$ and the projections for $(i,j)=(0,1),(0,2)$ have rank five modulo both test primes. Thus $A^\perp=0$. All cross blocks and their conjugates again generate the full orthogonal Lie algebra.

For each of §§3–4 the normalized generic Mumford–Tate image is therefore the corresponding special orthogonal group. By André's normality theorem the connected geometric algebraic monodromy is normal in that simple Lie group in the sense of simple Lie algebra. It is nontrivial since the variation is nonconstant and a finite-monodromy polarizable variation would become constant on a finite cover by the fixed part theorem. Thus the geometric image contains the full special orthogonal group in each space, also in étale cohomology by comparison. The three simple Lie algebras have distinct dimensions, so the connected geometric image on their direct sum is the product. In particular no conjectural comparison of arithmetic groups is required here.

## 5. A collision in the discriminant

We find two discriminant branches. Both act by a reflection on **each** of the two odd-dimensional multiplicity spaces. On $y=1$ a singularity is critical for the equation restricted to $\sum z_i=0$. Its coordinates are roots of
\[
             4T^3+3\beta T^2+(4\gamma p_2+2\delta)T-\lambda=0.     \tag{5}
\]
On $y=0$, if $\beta\ne0$, singularity requires $p_3=0$, hence the common multiplier is zero by summing the derivatives. The nonzero coordinates would be equal up to sign with signs balanced. This requires $\gamma=-1/(2j)$ for $j=1,2,3$.

For pattern $2+4$ take $(-2t,-2t,t,t,t,t)$ in some order. With $B=3+12\gamma$ the singular parameters for $t\ne0$ satisfy
\[
             \delta=(3\beta t-4Bt^2)/2,\qquad
             \epsilon=12Bt^4-6\beta t^3 .                           \tag{6}
\]
This parameterizes an irreducible divisor $D_2$, generically with one orbit of fifteen nodes. For pattern $3+3$ take three $t$ and three $-t$. With $C=1+6\gamma$ the equations are
\[
                \delta=-2Ct^2,\qquad\epsilon=6Ct^4 ,
\]
giving the irreducible divisor $D_3$ defined by $2C\epsilon=3\delta^2$. Its general orbit has twenty nodes. We verify the generic assertions and a simple crossing at the rational parameter
\[
                     (\beta,\gamma,\delta,\epsilon)
                               =(2,-7/48,1/2,3).                    \tag{7}
\]

There is no singularity at infinity by the test above. There is no one-value critical zero. For a two-value pattern of multiplicities $j,6-j$ with $j=1,2,3$, take the two values $a=(j-6)x/j,h=x$. Put $S=-3\beta/4$ and $z=S-a-h$. For a three-value pattern the roots have sum $S$, so $(2,2,2)$ is impossible here. For $(4,1,1)$ and $(3,2,1)$ respectively use
\[
             (a,h,z)=(-S/3,x,4S/3-x),\qquad
             (a,h,z)=(x,-S-2x,2S+x).
\]
In each of these five cases form the two polynomials in $x$
\[
 q=ah+az+hz-\gamma p_2-\delta/2,\qquad
 f=p_4+\beta p_3+\gamma p_2^2+\delta p_2+\epsilon .
\]
In $p_j$ use the assigned multiplicities, with multiplicity zero for $z$ in the two-value case. Equation (5) and the critical value condition require $q=f=0$. At (7) the monic gcds in the displayed order of patterns are
\[
                             1,\ x-1,\ x^2+2,\ 1,\ 1 .
\]
**SymQuarticCheck** checks the upper bounds by reduction at 101 and 1009 preserving degrees, and the two asserted common factors follow immediately by (6) and the $3+3$ equations. The roots $a,h,z$ are distinct at the two occurring patterns and $q$ has simple roots there. For the Hessian split the sum-zero space into the two within-block sum-zero spaces and the scaling direction of the pattern. On the first two spaces its forms are nonzero multiples of the usual dot products by simplicity of the roots in (5). The rank-one correction from differentiating $p_2$ in (5) vanishes there. The scaling derivative of the critical equation has a simple zero by the $q$ test, or by differentiating the one-variable restrictions on the patterns. Thus all these points are ordinary nodes.

For each node the local smoothing equation is its critical value at the varying critical point. This follows by the invertible Hessian. Nodes in one orbit have identical smoothing functions. The two gradients in parameter space are $(p_3,p_2^2,p_2,1)$, namely $(-12,144,12,1)$ and $(0,144,-12,1)$. They are independent. Properness excludes any additional local branch. The divisors $D_2,D_3$ are therefore smooth transverse branches there, with just the one indicated orbit at their general points. In particular (6) gives a birational chart on $D_2$: the critical point of this pattern is unique up to permutation generically and its repeated value of multiplicity four determines $t$. All fifteen nodes are individually rational over its function field.

## 6. The two odd exclusions

At a general point of either branch, the simultaneous local inertia has a nontrivial quadratic eigenspace equal to the direct sum of its node lines. In the nearby-cycles sequence the special-fiber terms are unramified, so the map onto that sum is surjective. The stabilizer of a node is $S_j\times S_{6-j}$. It acts on its vanishing line by the restricted sign. Indeed at $y=1$ the tangent to the ambient chart is the sum-zero permutation representation, and an isometry of the local quadratic form acts on the vanishing line by its determinant. This follows also from the signed action on the two rulings of the comparison quadric. Equivariant local coordinates can be used by the finite-stabilizer Morse lemma in characteristic zero, or one can compute the sign on the tangent quadratic cone. The inertia-negative representation is consequently sign times the permutation module on $j$-subsets. For both $j=2,3$ it contains one copy each of the sign-twisted $S,D$. This follows by the two-subset character calculation or the usual decomposition of the subset representation. For $j=3$ the twenty subsets are counted separately since the chart has $y=1$.

For either odd multiplicity space, let $\eta$ be its determinant character on the family at a fixed auxiliary prime. Its Kummer square class in the rational parameter function field has odd valuations at both $D_2$ and $D_3$ by this reflection calculation. Work in the regular local ring at (7) with branch equations $b_2,b_3$. The character is unramified off the discriminant. Thus in this ring up to squares it is represented by $u b_2 b_3$ with $u$ a unit, by unique factorization. Along the $D_2$ chart take a specific node and write its critical value as $b_2$ times a unit, using the completed local chart if needed. The local vanishing-line character $\lambda_2$ for a simple contact has square class minus the critical value times the determinant of the quadratic part. This is the even fourfold quadratic vanishing-cycle calculation in **A two-node test**, §4. The ratio of the critical value to the chosen equation on the branch is rational there by taking the transverse derivative. Its residue and the Hessian determinant are units even at the crossing.

It follows that $\eta/\lambda_2$ gives an unramified residue square class on the open $D_2$ chart whose rational function has odd order along the intersection with $D_3$ near (7). In particular it is geometrically nonsquare. This argument works separately for $V_S$ and $V_D$. It is not necessary that the same residue condition work for both.

Spread out the chart, its labeled nodes and each of the geometrically integral double covers for the nonsquare tests, removing finitely many primes. At a place of simple contact with $D_2$ and nonsquare value for the chosen ratio, all fifteen nodes are rational and conjugate by coordinate permutations. Their twisted vanishing lines have the same local character. The joint action by the stabilizers is the same sign as above. This computation at good odd residue characteristics follows directly from the transverse quadratic model. For the stabilizer sign one can use its action on the exceptional quadric of the blowup of the node, or spread out the finite-stabilizer sign calculation on the smooth labeled chart. After taking the multiplicity space, the unramified kernel has codimension one and the quotient has character $\lambda_2$. The determinant $\eta$ is ramified and differs from this character by the nonsquare test. Thus $\eta$ cannot occur as a subquotient at any coefficient prime different from this residue characteristic, provided the specialized determinant is $\eta$.

For clarity about the latter point, at good places the characteristic polynomials on **each** multiplicity space are rational and compatible. Use the traces of positive Frobenius powers composed with permutations. Each such trace is obtained by the trace formula with transverse fixed points, removing the known ambient degrees. Apply the rational character idempotent and divide by the representation dimension. This gives all the multiplicity traces and hence the polynomials. Chebotarev identifies the specialized determinant characters at all coefficient primes. The local vanishing calculation is independent of the prime as well.

## 7. Arithmetic conclusion

At one auxiliary prime keep the full compact arithmetic image on the three multiplicity spaces by the finite Frattini and Hilbert sieve of **A two-node test**, §2. This holds on a density-one set in the indicated boxes and can also be forced by a finite refining congruence at fresh places. At each good place count simple contacts with the indicated nonsquare residue in §6. Lang–Weil on the chart and its geometrically integral double cover gives a proportion asymptotic to $1/(2q)$ of the full coefficient tuples after excluding contact of order at least two, where $q$ is the residue cardinality. Lifting residues modulo the square of the place gives the order-one condition by smoothness. The sum over prime ideals diverges, and equidistribution in each fixed finite product of the congruences shows that a density-one set has at least two such places of distinct residue characteristic for **each** odd space. Equivalently force any two such contacts for each space at fresh places for the refining congruence assertion.

For the even eight-dimensional space a generic element of the connected special orthogonal group has no torsion eigenvalue from the finite list of orders possible for rational polynomials of degree eight. Chebotarev in the auxiliary image supplies such a good place avoiding any specified coefficient prime. Compatibility rules out any finite-image subquotient at every prime. For either odd space, on each component the generic polynomial has just one torsion root from the relevant bounded list, simple and equal to the determinant. This follows from the independent inverse pairs on a maximal torus and the central negative identity for the other component. A finite-image subquotient at any prime would have dimension at most one and equal the determinant character. Indeed impose an arbitrary coset condition modulo a common open normal subgroup killing it and the determinant. Its image at the auxiliary prime is dense in the corresponding component since the connected group is full. Chebotarev supplies the generic spectral property in that coset. The argument on all cosets proves the assertion, with no semisimplicity assumption at the other prime. Now one of the two local tests in §6 excludes the character, even when the coefficient prime equals one of the two residue characteristics.

A vector fixed over a finite extension spans a finite-image module with its conjugates. The preceding argument rules it out in all three moving spaces. The algebraic summand of §2 is orthogonally split by symmetric-group projectors and the ambient class. It is nondegenerate and has finite Galois action. On any finite extension its fixed part is nondegenerate by averaging, and the invariant linear combinations of the algebraic classes are represented over the field by normalized traces. Weak Lefschetz and duality handle every other degree. This proves (2) and all the assertions on a single fourfold. The proof gives no assertion about arbitrary powers of the moving multiplicity spaces.

The computations here certify ranks and a transverse collision over characteristic zero. The specialization and density assertions use geometric and arithmetic arguments. No finite sample of parameters is used to infer density.

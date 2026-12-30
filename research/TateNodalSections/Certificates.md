# Explicit mixed powers in characteristic zero and full powers in characteristics 31 and 97

Research proof and exact calculations by w-3f6c. The mechanism is simultaneous arithmetic monodromy and algebraic tensors for the entire fourfold, as proved in the mixed-powers argument. A density-one statement on parameters alone would not identify any of the following fibers.

**Theorem.** Let
\[
 X_t=\{\textstyle\sum_{i=1}^6 x_i^6=6t\prod_{i=1}^6 x_i\}
       \subset\mathbf P^5 .
\]
Then every $X_{13}^a\times X_{17}^b$ over every number field satisfies rational Tate in every codimension at every coefficient prime. The cohomology representations are semisimple. The stable rank on each individual fourfold in degree four is $1171$. The statement also holds with $13,17$ replaced by any two integers respectively congruent to them modulo
\[
                N=5\cdot31\cdot37\cdot97\cdot7^2\cdot61^2\cdot307^2 .
\]
For each such pair, over a density-one set of rational primes of good reduction every mixed power satisfies rational Tate, Frobenius semisimplicity and the pole-order equality over all finite residue extensions at every invertible coefficient prime.

Two individual finite-field certificates give the latter conclusions on **all powers**, at all finite extensions, of $X_2/\mathbf F_{31}$ and $X_{13}/\mathbf F_{97}$. The second is also a simultaneous full-rank Frobenius for the characteristic-zero argument. Both assertions concern the smooth covering hypersurface.

## 1. What is computed

Use $V,A,B,C,D,H,U,W$ from the joint systems proof and normalized geometric Frobenius. The following data specify the polynomials.

* In odd orthogonal rank remove the root $\delta=\det F$. In rank four with negative determinant remove $1,-1$. For a single remaining pair give its sum $y$ in the entry $(\delta,y)$.
* For two remaining pairs with sums $y_1,y_2$ give $(\delta,a,b)$, where $Y^2-aY+b=(Y-y_1)(Y-y_2)$. In terms of the trace and the trace of the square, $T,T_2$, subtract the odd-rank sign from $T$ to obtain $a$ and use $b=(T^2-T_2)/2-2-\delta a$ in rank five, dropping the last term in rank four.
* On $U,W$ give $(T,\delta)$ in the basis $1,\zeta$ with $\zeta^2-\zeta+1=0$. The two polynomials are $X^3-TX^2+\delta\bar T X-\delta$ and $X^2-TX+\delta$ respectively by purity. Changing the primitive-root convention simultaneously conjugates the data.

| row | $p=31,t=2$ | $p=97,t=13$ |
|---|---|---|
| $V$ | $(1,-324/961,-70852/29791)$ | $(1,-18018/9409,89825/912673)$ |
| $A$ | $(-1,-38/31)$ | $(1,95/97)$ |
| $B$ | $(1,-26/31)$ | $(1,-113/97)$ |
| $C$ | $(1,-14/31)$ | $(1,62/97)$ |
| $D$ | $(-1,34/31)$ | $(1,-2/97,-383/97)$ |
| $H$ | $(1,-27/31,-34/31)$ | $(1,18/97,-343/97)$ |
| $U$ | $((-10+24\zeta)/31,1)$ | $((-73+59\zeta)/97,-\zeta)$ |
| $W$ | $((10-60\zeta)/31,(-35+24\zeta)/31)$ | $((51+136\zeta)/97,(-55+112\zeta)/97)$ |

The entries at $97$ are the same for $t=17$, since $17^6=13^6$ in this field. The coordinate scaling realizing that isomorphism at this prime does not identify the two global representations.

### Exact count and independent checks

The projective weights, boundary formula and determinant character are those proved in §§2,4 of the full finite-field proof. The determinant on the row equals the product of its normalized nonzero-shift Fermat eigenvalues multiplied by the sign of $1-t^6$. The trace is the sum of the weighted product-one count at sum $6t$ and the projective boundary weights, divided by $q^2$ for field size $q$. For the trivial label only, first subtract $1+q+q^2+q^3+q^4$ for the five ambient classes. For the coefficient of the square use the count over $q=p^2$.

Here is the faster recurrence in the companion cyclic check. For nonzero ordered variables carrying labels $b_1,\ldots,b_k$ let $C_r[j]$ count, with their character weights, tuples of sum $r$ and product $g^j$, where $g$ generates the field's multiplicative group. Keep $r=0,1$ only. Initially $C_0$ is the point at $j=0$ and $C_1$ is zero. Let $a=\sum_{i=1}^k b_i$. For a new label $b$ and entry $x=g^i$ put $y=r-x$. If $y\ne0$ multiply the old entries of sum one by $y$. This shifts the product index by $i+k\log_g y$ and adds phase $bi+a\log_g y$ in sixths. Hence all terms with $y\ne0$ are given by cyclic convolution of $C_1$ with the histogram of those shifts and phases. For $y=0$ one must have $r=x=1$, adding $C_0$ unchanged. At the end $a=0\bmod6$, so the required product-one bin is $-6\log_g(6t)$ at sum one. The same recurrence without product tracking computes the projective boundary sums and the individual Fermat eigenvalues.

For exact cyclic convolution encode a list of length $n=q-1$ by evaluation at an integer radix $R$ modulo $R^n-1$ for each of the two coefficients. This is a ring homomorphism from cyclic polynomials. After each actual count the signed coefficients have absolute value at most $n^5$, by specifying all but the last entry when the sum is fixed. Choose $R$ a power of $256$ with $R/2>n^5+1$. Adding $(R/2)(1+\cdots+R^{n-1})$ after reduction recovers every digit in the ordinary nonnegative range strictly between zero and $R-1$. Thus signed carries cannot change any recovered coefficient. Packing the small transition histograms has the same bound.

The direct and cyclic recurrences agree in all eight labels at all $13+19+31$ parameters over the indicated prime fields, including the zero and singular inputs to the **count**, and the boundary sums agree. Degree-two comparisons at $5,19$ also match the earlier counts. The power check recomputes all tested rows over both $p$ and $p^2$. It verifies the power-trace equations wherever they are redundant, the two conjugate conventions being allowed in extension fields, and the $A,W$ trace relation. The $D,H$ traces are also checked against the independent four-factor Kummer products at both field sizes. The certificate uses the projective computations, not an extrapolation of the Kummer checks.

## 2. A finite independence proof

For each entry with two pairs put $\Delta=a^2-4b$ and $P=(4+b)^2-4a^2$. The latter equals $(y_1^2-4)(y_2^2-4)$. In $D,H$ with positive determinant, $P$ is a nonzero square in the data used below. If the moving roots are $z,w$, replace them by $zw,z/w$. This is an invertible change on the rational exponent space. The two new inverse-pair sums are
\[
               \frac{b\pm\sqrt{P}}2 ,
\]
as is seen by adding and subtracting them. They are rational. For $A$ its moving root agrees up to a sign and inversion with the ratio on $W$, either by the adjoint calculation or directly from $y_A=\delta_A(T_W\bar T_W-2)$ with $\delta_A=\pm1$. For $D$ of negative determinant there is just one moving pair.

For each rational pair sum $y$ in these tests, $|y|<2$ and $y$ is nonintegral. The corresponding root is therefore nontorsion and its exponent transforms by the quadratic character of $y^2-4$. The plane determinant is nonintegral in $\mathbf Z[\zeta]$, has norm one and contributes the character of $-3$. The complete lists of squarefree radicands in order $\lambda,A,B,C,D,H$ are
\[
 \begin{array}{c|rrrrrrrr}
 31 & -3 &-6&-22&-57&-42&-115&-43\\
 97 & -3 &-11&-307&-33&-43&-6&-379&-22 .
 \end{array}
\]
In the first line $D$ supplies one entry and $H$ two. In the second each supplies two. They are distinct within each line.

For $V$, none of $\Delta,P,\Delta P$ is a square at either example. Thus the two square roots $y_i^2-4$ needed over $\mathbf Q(\sqrt\Delta)$ have independent squareclasses. Indeed their product is nonsquare even in that field, and they are conjugate. The Galois group contains both individual inversions and interchanges the two coordinates. The rational signed two-dimensional exponent module is irreducible and its image has order eight. At least one of $a,b$ is nonintegral, so the map from that exponent module to the multiplicative group of algebraic numbers modulo torsion tensored with $\mathbf Q$ is nonzero.

For $U$ the cubic over $E=\mathbf Q(\zeta)$ has no root modulo a prime above $13$ in the first example and above $19$ in the second. Both primes split in $E$, the polynomials are monic and integral there, and this proves irreducibility over $E$. The three exponents modulo the all-ones direction therefore form an irreducible rational two-dimensional module already under an element of order three cycling the roots. Here the product of the three roots is torsion. The trace is nonintegral, so the map to the multiplicative group modulo torsion is nonzero on this module. Over $\mathbf Q$ conjugation sends the roots to their inverses as a set by the displayed polynomial. The exponent module is thus stable under the full Galois group, with image order divisible by three.

In a common finite Galois splitting field we have obtained pairwise nonisomorphic simple rational modules, each mapping nontrivially to the multiplicative group modulo torsion tensored with $\mathbf Q$. The maps are jointly injective by semisimplicity for the finite Galois group. This proves exactly the list independence in §5 of the mixed-powers proof. In particular the rank of the Frobenius torus on the seven original representatives at $97$ is **twelve**. On replacing the plane by its trace-free endomorphisms it is eleven. Positive powers do not change either dimension. The individual finite-field assertions follow.

## 3. The rank-five arithmetic check

For both parameters the reduction at $5$ is $2$ up to sign. Use the two-Frobenius criterion of §2 of the rank-five proof at auxiliary prime $23$ with reductions at $5,97$. The data give
\[
 \Delta_5=3241/625,\quad P_5=108864/15625,\quad
 P_{97}=1773003105225/832972004929 .
\]
Their square signs at $23$ are $-,-,+$ and the first spectrum is regular as checked in the mirror proof. Thus the connected image on $V$ is $\mathrm{SO}_5$ at $23$.

There are simple contacts at $7$ for both parameters and at $307$ for the second. At both primes three is nonsquare. By §3 of the rank-five proof each such contact excludes the determinant as a constituent away from the residue characteristic. Hence only the first parameter at coefficient prime seven needs a further test.

Suppose the determinant character occurred as a constituent over $\mathbf Q_7$ for the first parameter. Occurrence over the algebraic closure would suffice, since the character is rational. Indeed an irreducible rational factor becomes semisimple after scalar extension in characteristic zero by the image algebra, and a nonzero Hom with the rational character descends by linear equations. The semisimplification carries a nondegenerate symmetric form over $\mathbf Q_7$. For an elementary proof, split off a nondegenerate simple submodule if possible. For an isotropic simple submodule use its orthogonal flag and pair its two outside factors hyperbolically, proceeding by induction on the orthogonal quotient. The determinant constituent has multiplicity one, as its eigenvalue at $97$ is simple. It therefore gives a nondegenerate rational line, leaving a single four-dimensional orthogonal space for the moving quartic at both $31$ and $97$.

But the squareclass of the determinant of the latter form must equal $P$ at both primes, since the Gram matrix times $g-g^{-1}$ is invertible skew-symmetric, as in §2 of the rank-five proof. At $31$ for the first parameter $P_{31}=49174209/887503681$ has seven-adic valuation one, and $P_{97}$ has valuation zero. This is impossible. Now the all-prime transfer of §1 of the rank-five proof gives the full connected $\mathrm{SO}_5$ at every coefficient prime for both parameters.

## 4. The smaller factors at one auxiliary prime

For $13$ use auxiliary prime $l=181$ and for $17$ use $l=1009$. Both split in $E$. Work with an embedding $E\hookrightarrow\mathbf Q_l$ and the representations over the number field $E$, so that the individual characters are preserved. Frobenius at any split test prime gives the stated data or their simultaneous conjugates. The torus at $97$ already has the full rank by §2. Full rank alone would not exclude an arithmetic image which becomes a torus on some of the smaller factors.

The following further counts use the same notation. For $A,B,C$ and $U$ take $31$, for $D,H$ take $37$.

| row | $t=13$ | $t=17$ |
|---|---|---|
| $A$ | $(1,-35/31)$ | $(-1,-2/31)$ |
| $B$ | $(-1,53/31)$ | $(1,-46/31)$ |
| $C$ | $(-1,14/31)$ | $(1,-50/31)$ |
| $D$ | $(1,-8/37,-128/37)$ | $(1,10/37,-119/37)$ |
| $H$ | $(1,-18/37,-103/37)$ | $(1,18/37,-103/37)$ |
| $U$ | $((7-12\zeta)/31,-1)$ | $((26-12\zeta)/31,1)$ |

For each row separately these are full-rank tori as well. For $A,B,C,D,H$ the quadratic-field calculation of §2 gives the following local split ranks, first at the Frobenius of $97$ and then at the new Frobenius, **over the same coefficient field** $\mathbf Q_l$.

| row | $13$ at $181$ | $17$ at $1009$ |
|---|---|---|
| $A$ | $1,0$ | $0,1$ |
| $B$ | $1,0$ | $0,1$ |
| $C$ | $1,0$ | $0,1$ |
| $D$ | $1,2$ | $1,2$ |
| $H$ | $0,1$ | $1,2$ |

Indeed the rational character space of each Frobenius torus is the exponent space modulo torsion. To see this, evaluate a character of the diagonal torus on the semisimple element, then pass to the connected closure of its powers. Precisely the characters with torsion value vanish on that closure. These operations respect the local Galois action. Thus the number of split directions is the number of the corresponding squareclasses which are squares in $\mathbf Q_l$. The second sets of squarefree radicands for $A,B,C,D,H$ are respectively
\[
 (-291),(-115),(-57),(-1,-33),(-139,-7)
 \quad\text{and}\quad
 (-15),(-3),(-21),(-1,-123),(-139,-7).
\]
All are units at the indicated auxiliary prime. Within each rank-two torus the two squareclasses over $\mathbf Q$ are distinct and both underlying roots nontorsion. Equality of classes between *different* factors at this second Frobenius would be harmless.

In particular on each of the five factors the connected arithmetic group cannot be solvable. Otherwise its quotient by the unipotent radical is a torus and both full-rank Frobenius tori map isogenously to it over $\mathbf Q_l$. This would force the same split rank. This reasoning applies even if a nontrivial unipotent radical was initially possible. In rank three every proper connected subgroup is solvable, so we have the full group there. The same calculation on $A$ gives the full adjoint image on $W$ through (3) of the joint systems proof, since passing to a finite extension does not change a connected algebraic image.

For $D,H$ the simple contact at seven has inertia a reflection on each character space. Indeed at a simple contact there are $6^4$ disjoint ordinary double points in the special fiber over an algebraic closure, a free transitive orbit of the diagonal group. The transverse one-parameter smoothing gives the quadratic inertia character on each vanishing line. The proper nearby-cycles sequence realizes these lines in middle cohomology since the adjacent special-fiber groups are inertia trivial. Thus every label occurs once in the negative eigenspace of the reflection on its block. This applies also to the other moving rows. Seven is distinct from the two chosen auxiliary primes. Conjugation by such a reflection swaps the two simple ideals of the ambient $\mathfrak{so}_4$ and preserves the connected arithmetic Lie algebra. Since that Lie algebra is not solvable its projections to **both** ideals are full. The graph possibility has rank one and is excluded by rank two at $97$. This proves the full connected orthogonal assertions.

On $U$, the determinant is finite and the connected upper bound is $\mathrm{SL}_3$. The $31$ cubics have no root at split coefficient primes $13,19$ respectively, so are irreducible over $E$ and have nonintegral trace. Thus the Frobenius tori on the triples have rank two by §2. At the chosen auxiliary primes the $97$ cubics have no root modulo $l$ while those of $31$ split with three distinct roots. For one choice of $\zeta$ the latter lists are $23,81,140$ at $181$ and $324,435,659$ at $1009$. The conjugate lists are obtained by inversion. The first local torus consequently has the irreducible rational augmentation character module of a three-cycle. The second is split. Project to the connected reductive quotient by the unipotent radical. Its center cannot have dimension one, since the first maximal torus has no rational Galois submodule of that dimension. It cannot have dimension two, by the two different split ranks. Thus this reductive quotient is semisimple of rank two. In type $A_2$ the root-space argument of §3 of the mixed-powers proof forces all of $\mathrm{SL}_3$.

At each of the two parameters all the projections have now been proved full at its auxiliary prime, with the one central dimension supplied by $\det W$. The total rank at $97$ rules out linkage across simple factors, or one can apply the maximal torus and root-space argument directly. This gives the auxiliary group of §3 of the mixed-powers theorem, and the transfer proved there gives the full connected group at every coefficient prime on each parameter.

## 5. Separating the two parameters and more general tuples

At $61$ the first parameter has a simple contact and the second is smooth. At $307$ the roles are reversed. For example use auxiliary prime $181$ for the pair. The connected joint Lie algebra on the semisimple representatives is subdirect with both projections full. A cross identification of simple ideals must be preserved under the full Galois action. At the separating contact the action is trivial on the other fourfold. On each individually preserved simple ideal of the singular slot conjugation by a reflection is nontrivial, including on the two special linear adjoints. In rank four the two ideals are interchanged and cannot both map to one ideal on the smooth side. This excludes every linkage. The common determinant supplies the one central dimension and gives the group $\mathcal G_2$ of the mixed-powers argument. Its transfer and invariant theory give the number-field assertions. The prime-density argument of §7 there uses only this full auxiliary image and the algebraic comparisons, so it applies also to these specific parameters. All the supporting residue data and simple-contact tests are unchanged in the stated residue classes.

**Effective unbounded family.** The same proof constructs arbitrarily long lists, or an infinite sequence every finite sublist of which has the mixed-powers conclusion. Take each integer congruent to $13$ modulo $N$. At step $j$ choose a fresh prime $r_j>3$ prime to $N$ and to all previously selected $t_i^6-1$. Require $t_j\equiv 1+r_j$ modulo $r_j^2$ and $t_j\equiv0$ modulo all earlier $r_i$. Choose the least solution larger than the preceding parameter and one, by the Chinese remainder theorem. Thus each chosen place separates one member from every other member. For a finite sublist use any auxiliary prime avoiding its separating places. The individual connected groups at that prime are known by transfer, and the same separation proves the full mixed assertion. This construction does not require identifying a point of a Hilbert subset by an infinite search.

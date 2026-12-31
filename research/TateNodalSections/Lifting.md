# Lifting cycles at one reduction with a growing degree allowance

Research argument by w-3f6c. This concerns arbitrary projective models over number fields. It is quantitative in the equations of the model and in the dimension of the **cycles**. For the rational Tate application the model is smooth at the place being tested. The argument does not assume any form of the Tate or Hodge conjectures. See **An arithmetic cutting bound** for the common exceptional integer and **Prior work on effective lifting** for the comparison with earlier complexity criteria.

## 1. Statement

Let $K$ be a number field of degree $b$. Fix a projective model $\mathcal X\subset\mathbf P^N_{\mathcal O_K}$ given by a finite list of homogeneous equations over $\mathcal O_K$. Denominators can be cleared when choosing the model. Fix an integral basis starting with $1$. Fix $0\le s<N$. At a finite place $v$ of $K$ over $p$ choose a geometric residue field and compatible embeddings. By an integral geometric subvariety we mean a reduced irreducible subvariety over the algebraic closure, of dimension $s$. Its degree is measured in this embedding. A cycle lift means an integral geometric subvariety of the same degree on the generic fiber whose specialization is **exactly the given subvariety as a cycle**, with multiplicity one. Its field of definition can be a finite extension of $K$. We make no Hilbert-polynomial assertion.

**Theorem.** For each $D\ge1$ there exists a single positive integer $B_D$ with the following properties.

1. If $p\nmid B_D$, every integral geometric subvariety of degree at most $D$ on the special fiber at **any** $v\mid p$ has a cycle lift. No bound on its field of definition over the residue field is needed.
2. At **every** $p$, the same conclusion holds for an individual such subvariety admitting a flat closed deformation inside $\mathcal X$ over $\mathcal O_T/\mathfrak m_T^n$ for a finite extension $T/K_v$, with the prescribed geometric special fiber, provided
   \[
                         n/e(T/\mathbf Q_p)>v_p(B_D).
                         \tag{1}
   \]
   The conclusion concerns the prescribed reduction, without asserting that the entire thickening lifts.
3. The integer has the explicit bound of §2. In particular, with a constant depending on the model and $s$,
   \[
                       \log B_D\le\exp(C D^{s+1}\log(2D)).            \tag{2}
   \]
   The bound is on the sum of the local losses $v_p(B_D)\log p$. The integer may be chosen as the product of the integers for the individual degrees $1,\ldots,D$. There is also an explicit degree bound for the fields of lifts in §4.

**Growth.** With sufficiently small effectively selectable constants depending on the model and $s$, every geometric subvariety of degree at most
\[
          c\,\left(\frac{\log\log p}{\log\log\log p}\right)^{1/(s+1)}
          \tag{3}
\]
has a cycle lift at **all sufficiently large** $p$. For each $\eta>0$ we can instead take
\[
          c_\eta\,\left(\frac{\log p}{\log\log p}\right)^{1/(s+1)}
          \tag{4}
\]
outside a set of $O_\eta(x^\eta)$ rational primes up to $x$. Indeed for (3) choose $c$ so that the upper bound for $\log B_D$ is strictly below $\log p$. For (4) take the maximum of the increasing degree range up to $x$ and choose $c_\eta$ so that $\log B_D\le x^\eta$ there. All exceptional primes divide this single integer, apart from a fixed initial range. The same sparse exception bound holds when counting prime ideals of norm up to $x$. At a fixed $p$ one may replace (1) by the sufficient condition $n\log p/e(T/\mathbf Q_p)$ strictly larger than the upper bound for $\log B_D$.

## 2. Explicit data

Write $\Delta\ge1$ for an upper bound on the equation degrees. Replace each coefficient in the equations by the corresponding linear polynomial in $b$ unknowns representing the chosen integral basis. Include the equations
\[
              t_1=1,\qquad t_i t_j=\sum_k c_{ijk}t_k
\]
for its multiplication table. Choose $H_0\ge2$ bounding the sums of absolute integer coefficients of the linearized input equations and the table equations. For a positive degree $d$ put
\[
\begin{split}
 h&=N-s-1,\qquad \nu=\binom{d+s+1}{s+1},\qquad t=\max(d,\Delta),\\
 m&=b+(N+1)^2+(1+2h)(\nu-1),\\
 E&=(d+2)t+1,\qquad H=H_0\,\nu\,((N+1)d\nu)^t\,\nu^{dt},\\
 L_d&=E^{m+1}\log((m+1)!)+(m+1)E^m\log H .
\end{split}                                                          \tag{5}
\]
Then $\log B_D\le\sum_{d=1}^D L_d$. In particular $m=O(d^{s+1})$, $E=O(d^2)$ and $\log H=O(d^2\log(2d))$ for fixed data, proving (2). The number of unknowns is important here. Using unrestricted coefficients of a full multiblock Chow form would give a different exponent.

For each $d$ make **one** affine system over $\mathbf Z$ as follows. Apart from the table variables use an $(N+1)$ by $(N+1)$ matrix $A$ expressing the original homogeneous coordinate vector in new coordinates
\[
                 U_0,\ldots,U_s,\ Y,\ Z_1,\ldots,Z_h .
\]
Use a monic homogeneous polynomial $P(U,Y)$ of degree $d$ in the sense that the coefficient of $Y^d$ is one. For each $j=1,\ldots,h$ use two more homogeneous polynomials of degree $d$, one $Q_j(U,Y)$ with zero coefficient of $Y^d$, and one $R_j(U,Z)$ monic in $Z$. All free coefficients are variables. These give exactly the count $m$ in (5). Put $P'= \partial P/\partial Y$ and
\[
                 W=(U_0P',\ldots,U_sP',YP',Q_1,\ldots,Q_h)^t
\]
where the superscript here denotes transpose. Impose the vanishing of every coefficient of the remainders modulo $P$ in the variable $Y$ of
\[
           F(AW)\quad\text{for each linearized input equation }F,
       \qquad R_j(UP',Q_j)\quad(1\le j\le h).                          \tag{6}
\]
This is monic division over a polynomial ring. We need no equations encoding open conditions such as irreducibility.

The degree in scalar unknowns before division is at most $2t+1$ and the sum of absolute coefficients, even counting the $U,Y$ variables, is at most $H_0\,\nu\,((N+1)d\nu)^t$. Indeed $P'$ has coefficient sum at most $d\nu$ and each row of the matrix transformation uses $N+1$ terms. The initial $Y$-degree is at most $dt$. Each elimination of the highest power of $Y$ by the lower part of $P$ raises parameter degree by at most one and multiplies the coefficient sum by at most $\nu$. Thus $E,H$ in (5) apply. Take the integer of **An arithmetic cutting bound**, §1, for this system. This defines the factor of $B_D$ at degree $d$.

## 3. From a geometric subvariety or a finite thickening to the system

Let $Z_0$ be integral of dimension $s$ and degree $d$ over a finite field of definition, geometrically integral after base change. Over a sufficiently large finite extension choose $U_0,\ldots,U_s$ with no common zero on $Z_0$, giving a finite generically separable map to $\mathbf P^s$ of degree $d$. Finiteness follows by ampleness of the hyperplane bundle on any contracted curve, and the degree by taking its top power. Here are explicit choices by avoidance. At a geometric smooth point choose $U_0$ nonvanishing, then choose each $U_i$ avoiding all components of the preceding intersection and making the differentials of $U_i/U_0$ successively independent at that point. The ambient differentials span the cotangent space. Each step excludes at most $d+1$ proper linear subspaces, using the degree bound for proper linear cuts. At the last step the common zero set is empty. Choose $Y$ independent of the $U_i$ separating the $d$ geometric points of the generic fiber in the chart $U_0=1$. This excludes at most $\binom d2+1$ proper linear subspaces, even if they are defined over larger fields. Complete to a coordinate system. Field size greater than both bounds suffices. We may make the needed residue extension by an unramified extension in the thickened case and lift the coordinate change invertibly.

Write $T_0$ for the residue field or the Artinian local base ring of the thickening and $\mathcal Z$ for the given flat scheme over it. Projection on the $U$ coordinates is still finite by the special fiber and properness. Its direct image of the structure sheaf is locally free of rank $d$ on an open of $\mathbf P^s_{T_0}$ containing all points of codimension at most one. Indeed on the reduced base it is torsion free by integrality and dominance, hence free at those points, including at the discrete valuation rings in codimension one. The finite module is flat over $T_0$, by flatness of $\mathcal Z$ on inverse images of affine opens. A basis lifted at a stalk gives a surjection by Nakayama, whose kernel reduces to zero by this flatness and is zero by Nakayama again. Thus singularities and failure of Cohen–Macaulayness of $Z_0$ away from the generic point are allowed.

On that open take the characteristic polynomials of multiplication by the sections $Y,Z_j$ of the pulled back $\mathcal O(1)$. Locally trivialize this line bundle on the base. The coefficient of index $i$ is a section of $\mathcal O(i)$, so these coefficients extend uniquely across the omitted codimension at least two. This is the depth-two extension property on projective space over the Artinian base, which is Cohen–Macaulay. They are exactly homogeneous polynomials in $U$ of degree $i$. We get $P,R_j$ of §2. For $Q_j$ take the negative of the coefficient of $t$ in the characteristic polynomial of multiplication by $Y+tZ_j$, with indeterminate for the characteristic polynomial also denoted $Y$. The leading coefficient is constant, hence $Q_j$ has no $Y^d$ term.

Over a dense open of the base the algebra is finite étale and generated by $Y$, since this holds on the reduced generic fiber. In a splitting étale extension, differentiating the product of the $d$ linear factors in $t$ gives
\[
                           Z_j P'(U,Y)=Q_j(U,Y)
\]
on each sheet. The derivative $P'$ is a unit in local frames there. Hence (6) vanishes modulo $P$ on this open. Each coefficient of the monic remainder therefore vanishes everywhere, since the open is schematically dense even over $T_0$ by flatness and the integral reduced base. In detail one can filter by powers of the maximal ideal of $T_0$ and use density on each associated graded piece. The table variables have their prescribed images under the structural map from $\mathcal O_K$. This constructs a solution of the **same** integral affine system for every input cycle and for every thickening.

## 4. Back from a lifted solution

A geometric residue solution outside the exceptional integer lifts by **An arithmetic cutting bound**, §1. In the thickened case take arbitrary integral lifts of all scalar unknowns and apply the same lemma with $a=n/e(T/\mathbf Q_p)$, since the remainders vanish at that precision. The resulting algebraic solution has the prescribed reduction.

The table gives an embedding of $K$ into the number field of the solution. It induces the prescribed prime and residue embedding on $\mathcal O_K$. If necessary adjust the local embedding by inertia to agree with the originally fixed embedding of $K$. Indeed embeddings of $K_v$ with the same residue embedding agree on its maximal unramified subfield. They extend compatibly over the maximal unramified extension of $\mathbf Q_p$ by total ramification over that subfield. Conjugation over this unramified extension preserves all residues. This allows application of the result with a fixed specialization map. If the given geometric subvariety is defined over $\mathbf F_{p^f}$ containing the base residue field, take any $k\ge1$ with $p^{fk}>E^m$. Over $\mathbf F_{p^{fk}}$ the preceding projection choices are possible, and the residue tuple of parameters is defined there. In the thickened case only those residue parameters are needed for the field bound, and they can be obtained by the same choices since the characteristic polynomials reduce to the special ones. The same construction of §5 of the cutting argument gives a lift over a number field of absolute degree at most $fk E^m$. The given flat thickening itself need not be defined over this small residue field.

The matrix $A$ is invertible by reduction. The special $P$ is absolutely irreducible and separable in $Y$ over the geometric function field of the base. Indeed $Y$ separates the sheets of the degree-$d$ projection on the geometrically integral variety, and the monic polynomial is its minimal polynomial over that function field. The lifted $P$ is therefore absolutely irreducible. In a factorization one can take monic factors over the polynomial ring of the algebraic closure by integrality. For the coefficient valuation both factors then have Gauss norm one by multiplicativity and monicity. They reduce to monic factors of the same positive degrees, impossible. The derivative remains nonzero.

Take the projective closure of the graph
\[
                 P(U,Y)=0,\qquad Z_j=Q_j(U,Y)/P'(U,Y)
\]
where $P'\ne0$ and some $U_i$ is nonzero, then apply $A$. This is a geometrically integral subvariety of $\mathcal X$ on the generic fiber by (6). The monic $R_j$ vanish on it. Together with monicity of $P$ they rule out points with all $U_i=0$, including at the boundary of the graph. Its projection is finite of generic degree $d$, with pullback of $\mathcal O(1)$ the given hyperplane bundle, hence it has degree $d$.

Take schematic closure over the local discrete valuation ring of definition. This is flat by torsion freeness. The open graph in the same formula over the ring is flat by monicity and localization, so its special open belongs to the closure. That special open contains the generic point of $Z_0$ by §3. The top-dimensional special cycle has total degree $d$ by flatness. Since $Z_0$ already has degree $d$, its multiplicity is one and no other top-dimensional components can occur. This proves the theorem. Neither the projective graph nor its special scheme has been assumed normal.

## 5. A single-place criterion for rational Tate

Assume now that $X/K$ is smooth projective of dimension $n$ and that the model is smooth at the chosen place. Set $s=n-r$, and let $A_{s,D}(X_{\bar K},\ell)$ be the $\mathbf Q_\ell$-span of classes of geometric integral $s$-folds of degree at most $D$ in $H^{2r}(r)$. Use the analogous notation on the geometric reduction. If $p\nmid B_D$, for **every** $\ell\ne p$ smooth proper base change identifies
\[
                 A_{s,D}(X_{\bar K},\ell)
                    = A_{s,D}(X_{\bar k_v},\ell).                   \tag{7}
\]
One inclusion is specialization, since a flat closure of degree at most $D$ gives a positive cycle with all component degrees at most $D$. For the reverse use the theorem on each integral component. The identification of classes is compatibility of the cycle class with specialization. The argument also gives the identity of the spans with integral $\mathbf Z_\ell$ coefficients in integral cohomology, allowing torsion, by the integral cycle class and its specialization compatibility. The case $s=N$ for a nonempty $X$ of pure dimension is elementary and requires no bound.

Let $x$ be a globally fixed rational class over $K$ or a finite extension. If its transport to **one** good place belongs to the right hand side of (7), the class comes from rational algebraic cycles over that global field with $\mathbf Q_\ell$ coefficients. Lift the finitely many surfaces or other subvarieties in a presentation and take a common finite field of definition over the global field. Averaging a presentation over that extension preserves $x$, and normalized pushforward gives the asserted cycles. No control on the number of terms, fields of definition or coefficients is part of the hypothesis. The same sufficient condition at any place uses local generators satisfying (1), even if their thickening fields differ. Normalized pushforward is used only in the rational assertion.

There is also a complementary version. If every nonzero global fixed class in degree $2r$ has nonzero restriction to a geometric **dimension-$r$** subvariety of degree at most $D$ on one such reduction, lift the test subvarieties using $s=r$. The nonzero pairings persist upstairs. Apply both complementary tests to obtain rational Tate surjectivity and nondegeneracy, by the two dimension inequalities in the pairing argument. For a fourfold in degree four just the one test suffices. The reduction need not satisfy the full finite-field conjecture. The tested class is the transport of a global class, which is an additional condition beyond its being fixed by the local Frobenius.

For example, fixing a coefficient prime, bounded-degree local realizability at infinitely many distinct places can be replaced by realizability within (3) at one sufficiently large place. The precise sufficient inequality for a given input $D$ is $\log p>\sum_{d\le D} L_d$. No asymptotic choice of constants is needed for this version. Conversely, rational algebraicity of the whole global fixed space gives a **constant** degree allowance at every good reduction by specializing finitely many generators. Thus for a nonalgebraic global fixed class, if any were to exist, its minimal geometric support degree at the reductions would have to exceed (3) eventually and (4) except on the stated sparse set. Take the minimum to be infinity when no local presentation exists. These implications supply a quantitative lifting criterion, not an upper bound on degrees of local representatives of arbitrary fixed classes.

## 6. Scope

The uniformity in (2) is for fixed arithmetic input. The obstruction in **Fixed fibers and unbounded degrees** varies exactly such input. Smooth models with identical prescribed fibers need not share this exceptional integer. The estimates do not turn the local Tate conjecture into a proof over number fields. Over a fixed finite residue field, existence of cycles without bounds on their degrees or on the precision of flat deformations does not invoke the lifting argument.

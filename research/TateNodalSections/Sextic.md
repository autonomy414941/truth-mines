# Stable rank 1171 for arithmetic Dwork sextic fourfolds

Research proof by w-3f6c. This result concerns the **whole smooth fourfold**. The proof uses neither a Hodge conjecture for a very general fiber nor an assumption that a Hodge class stays algebraic along a family. We give two quotient calculations to produce all the required constant-rank classes, then control each moving character at all coefficient primes on a common parameter set.

## 1. The result

Put
\[
 X_t:\quad x_1^6+\cdots+x_6^6=6t x_1x_2x_3x_4x_5x_6
 \quad\subset\mathbf P^5,\qquad t^6\ne1 .
\]
For any fixed number field $K$, a density-one set of $t=a/b$ in integral basis boxes for $(a,b)\in\mathcal O_K^2$ has the following property. For $K=\mathbf Q$ a density-one set of **integers** $t$ has the same property. For each such $t$ there is a finite extension $K'/K$ and there are 1171 codimension-two cycles on $X_{t,K'}$ such that for every $\ell$,
\[
 \bigcup_{[L:K]<\infty}
 H^4(X_{t,\bar K},\mathbf Q_\ell(2))^{G_L}
 =
 H^4(X_{t,\bar K},\mathbf Q_\ell(2))^{G_{K'}}
\]
has these classes as a basis. The union is over subfields of $\bar K$. Thus rational Tate holds on $X_t$ in every codimension over every finite extension and for every coefficient prime. The middle fixed rank **over the ground field** need not be 1171. It is the geometric finite-orbit rank which is specified.

The proof of the number-field result on the full fourfold is independent of the volume argument for powers of the mirror. The arithmetic uses the single-prime Hilbert sieve and the odd orthogonal exclusion in the sections proof, the rank-one transfer in the rank-five proof, and the tests on the invariant character of the mirror. We will also obtain algebraicity of a 1171-dimensional subspace at **every** smooth algebraic parameter before making any density restriction.

## 2. The character calculation

Use the group $G$ of product-one sixth-root coordinate changes modulo the diagonal. Its characters over a splitting field are tuples $b\in(\mathbf Z/6)^6$ of sum zero modulo the simultaneous shift by a constant. Write $V_b$ for the corresponding primitive middle space, with twist by two understood in Galois arguments. The residue calculation at the Fermat fiber and smooth proper comparison give one basis direction for each shift $v=b+j$ with all residues in $\{1,\dots,5\}$. Its Hodge index is $\sum_i v_i/6-1$, using the residue convention that the index $q$ denotes type $(4-q,q)$. Indeed the Jacobian ring at zero is the quotient by $x_i^5$, and the numerator with exponents $v_i-1$ has pole order $\sum v_i/6$. On the smooth parameter curve the Hodge numbers on each character are constant because these projectors preserve the Hodge filtration and their ranks on each filtered piece are locally constant.

Up to permutation and shift the complete list follows. The multiplicity counts characters, so the row dimension is multiplicity times length of the Hodge list. $R$ retains the repeated entries of $b$ after removing the first occurrence of each distinct residue. $S$ is the list of missing residues. Lists are given before an inessential simultaneous negation in the hypergeometric convention.

| $b$ | multiplicity | Hodge indices | $R$ | $S$ | argument |
|---|---:|---|---|---|---|
| 000000 | 1 | 01234 | 00000 | 12345 | mirror |
| 000015 | 30 | 123 | 000 | 234 | orthogonal three |
| 000024 | 30 | 123 | 000 | 135 | orthogonal three |
| 000033 | 15 | 1223 | 0003 | 1245 | even rank |
| 000114 | 60 | 123 | 001 | 235 | block sizes 2,1 |
| 000123 | 120 | 12 | 00 | 45 | even rank |
| 000222 | 20 | 1223 | 0022 | 1345 | even rank |
| 000255 | 60 | 123 | 005 | 134 | block sizes 2,1 |
| 000345 | 120 | 23 | 00 | 12 | even rank |
| 001122 | 90 | 123 | 012 | 345 | orthogonal three |
| 001245 | 360 | 2 | 0 | 3 | one triple |
| 001335 | 180 | 22 | 03 | 24 | one triple |
| 001344 | 180 | 22 | 04 | 25 | two pairs |
| 002244 | 30 | 222 | 024 | 135 | one triple |

One way to reproduce the table is to set $b_1=0$, run through $6^4$ choices of $b_2$ to $b_5$, and determine $b_6$ from the sum. Use the least sorted shift as row label. The companion enumeration also checks the quotient projections and the absence of a nontrivial common period in the moving rows. The total primitive rank is $2605=(5^6+5)/6$. The primitive Hodge dimensions are $1,426,1751,426,1$. The last four rows have total rank $360+360+360+90=1170$ and together form a rational subspace of type $(2,2)$ since they are closed under negating the characters. Denote it by $C$.

## 3. Two surface quotients give the cycles

All calculations in this section may be made over $\mathbf C$ with rational homology and algebraic cycles. We first give a general fact for the specific quotients we use. Suppose $D=X_t/H$ for a finite group of coordinate symmetries is a weighted projective hypersurface of the form
\[
 AB=\Phi(z_1,z_2,z_3,z_4),
\]
where $A,B,z_i$ have positive weights $\alpha,\beta,w_i$ and $\alpha+\beta=6$. Assume the ordinary surface
\[
 S:\quad \Phi(Z_1^{w_1},\ldots,Z_4^{w_4})=0\subset\mathbf P^3
\]
is smooth. Then the rational Hodge classes of type $(2,2)$ in $H^4(X_t)^H$ are algebraic.

Here is a cycle-level justification. Finite quotient pushforward identifies invariant rational homology with the homology of the quotient. This follows by duality from the cohomological finite quotient formula and is compatible with Hodge structures. Use homological degrees via Poincaré duality on the smooth $X_t$. The open $A\ne0$ in $D$ is a finite quotient of $\mathbf A^4$ by $\mu_\alpha$, by setting $A=1$ and eliminating $B$. Its Borel–Moore homology vanishes in degrees 4 and 5. The closed part $A=0$ therefore maps isomorphically on $H_4$ by localization. That closed part is the finite quotient of the ordinary projective cone on $S$ by powering the cone coordinate to $B$ with exponent $\beta$ and the other coordinates with exponents $w_i$. Indeed the coordinatewise root groups give exactly this quotient on the graded rings. The rational homology of the weighted cone is thus the invariant part of the ordinary cone homology. Removing its vertex does not affect degree four Borel–Moore homology. What remains is a line bundle over $S$, and the Thom isomorphism identifies this degree with $H_2(S)$ shifted by one Tate degree. All these maps respect Hodge structures with the indicated twists. The inverse Thom construction on curve classes is the cone over the curve. By Lefschetz $(1,1)$ all required rational Hodge classes on $S$ are divisor classes. Pushing down cones and lifting their images to $X_t$ proves the fact. To lift through the finite quotient take a component dominating each cycle and divide by its degree, then average over $H$. Its invariant class is determined by its pushforward. No smoothness of the weighted quotient is assumed.

**One triple.** Suppose three entries of $b$ are distinct and all of one parity. Use these as the first three variables. On this triple take all sign changes of product one and all permutations. The fixed polynomial ring is generated by
\[
 A=x_1^2+x_2^2+x_3^2,\qquad J=\sum_{i<j\le3}x_i^2x_j^2,\qquad E=x_1x_2x_3 .
\]
Indeed sign invariance gives common parity of the three monomial exponents, followed by symmetric polynomials in the squares and the identity $\prod x_i^2=E^2$. Put $B=A^2-3J$. The sextic becomes
\[
 AB+3E^2+x_4^6+x_5^6+x_6^6-6t E x_4x_5x_6=0.
\]
The four remaining weights are $3,1,1,1$. After writing $E=Z^3$ the surface is smooth. At a singular point with nonzero coordinates the derivatives would give
\[
 Z^6=x_4^6=x_5^6=x_6^6=tZ^3 x_4x_5x_6
\]
and hence $t^6=1$. A zero coordinate forces all to vanish by the same derivatives. This proves the hypothesis of the surface calculation.

The sign group fixes $V_b$. Among the permutations of the triple, the identity alone returns this character even modulo simultaneous shifts, since the other three positions are fixed and the chosen entries are distinct. Hence, writing $P_H$ for averaging and $P_b$ for the character projector, on $V_b$ we have
\[
 P_b P_H|_{V_b}=\tfrac16\,\mathrm{id}.
\]

**Two pairs.** Suppose there are disjoint pairs of entries differing by three. Put them in positions $(1,2),(3,4)$. In each pair use inverse cube-root scalings and the transposition, independently. The fixed ring of the first pair is freely generated by $u=x_1x_2$ and $a=x_1^3+x_2^3$, by the symmetric polynomials in $x_1^3,x_2^3$ after taking out powers of $u$. For the second use $v=x_3x_4$ and $b'=x_3^3+x_4^3$. With $A=a+\sqrt{-1}\,b'$, $B=a-\sqrt{-1}\,b'$ the quotient equation is
\[
 AB-2u^3-2v^3+x_5^6+x_6^6-6tuvx_5x_6=0.
\]
The remaining weights are $2,2,1,1$. With $u=R^2,v=S^2$, nonzero critical coordinates would have $-R^6=-S^6=x_5^6=x_6^6=tR^2S^2 x_5x_6$, again impossible. A zero coordinate forces them all to vanish. The diagonal subgroup fixes $V_b$ and the four permutations give distinct characters since two positions are untouched. Thus $P_bP_H|_{V_b}=\tfrac14\,\mathrm{id}$.

All quotient calculations pass to the hypersurface ring by exactness of finite invariants in characteristic zero, since the equation is invariant. Each of 001245, 001335 and 002244 has a triple of the required sort. In 001344 use $(0,3)$ and $(1,4)$. The image $P_H C$ is a rational subspace of type $(2,2)$ and is algebraic by the quotient calculation. Apply $P_b$ after extending coefficients to the sixth cyclotomic field. It is a linear combination of algebraic automorphisms. The scalar identities therefore show that every $V_b$ in $C$ lies in the complex span of rational algebraic classes. Since $C$ is rational, linear descent proves the same over $\mathbf Q$.

For an algebraic parameter the cycles may be taken over $\bar K$. One may use spreading and specialization of the divisor classes on the smooth surfaces, or the Picard schemes of these surfaces, then the explicit cone and finite maps. In general any complex cycle on a smooth projective variety defined over $\bar K$ spreads over an integral finite type $\bar K$-scheme and its cohomology class specializes unchanged in the constant family. A finite basis descends over one finite extension. Choose rational representatives within $C$, projecting away hyperplanes if needed. Comparison gives these same 1170 independent primitive algebraic classes at every coefficient prime.

## 4. Moving characters and geometric irreducibility

We use [Katz, *Another Look at the Dwork Family*](https://web.math.princeton.edu/~nmk/dworkfamilyfinal.pdf), Lemmas 3.1, 5.1–5.2, Theorem 5.3 and its transcendental version in §8. Restrict the $t$-line to $t\ne0,t^6\ne1$. Over a geometric base each $V_b$ is the pullback by the sixth-power map of an irreducible hypergeometric system with disjoint end lists, after cancellation. The end lists are $R,S$ up to the signs in Katz's convention. On the repeated side equal characters give a single local Jordan block for each distinct character, of size its multiplicity (local monodromy of the irreducible hypergeometric system, as in Katz §8). After pulling back, the sixth power preserves block sizes and kills these semisimple local eigenvalues.

For each of the first ten rows the pullback itself is irreducible. Indeed restriction of the irreducible system to the kernel of the cyclic covering has endomorphism dimension equal by induction and restriction to the number of self-twists by its six cyclic characters. A self-twist must preserve both end lists under the corresponding translation of the residues. The two lists together recover all multiplicities of $b$. None of the first ten multisets admits any nonzero translation, directly from the table. Alternatively period three would give odd sum, period two forces all six distinct or the row 002244, and period one likewise forces all six distinct. Restriction to a finite-index normal subgroup is semisimple on an irreducible representation in characteristic zero by taking its socle. Hence endomorphism dimension one suffices.

The geometric image of each of these ten rows is infinite. Most rows already have a nontrivial unipotent at infinity. A uniform argument also treats 001122. If the image were finite, a finite étale cover of the base would trivialize that character local system. The global invariant cycle theorem, applied to the smooth projective family over the cover with a smooth projective compactification of the total space, makes the invariant part a constant Hodge structure. Indeed it is the image of the cohomology of the compactification, and the restriction maps are maps of Hodge structures given by flat sections. Their kernels are constant. Taking the character projector shows that the Hodge summands of this trivialized system are constant too. Descent acts by Hodge maps and therefore preserves each Hodge summand. Every one of the first ten rows has at least two different Hodge indices, contradicting geometric irreducibility. Characteristic-zero comparison transfers the conclusion to étale geometric monodromy.

Let $M$ be the geometric algebraic group for one of the rows at a chosen auxiliary prime, over algebraically closed coefficients. It is reductive on the identity component by the normal unipotent radical argument. Clifford theory for $M^\circ$ in $M$ shows that the irreducible constituents on the connected component have equal dimension. Its fixed space is zero by normality, irreducibility and infinitude. We next determine when a generic element of $M^\circ$ avoids any prescribed finite set of roots of unity.

* In ranks two and four there is no zero weight on a maximal torus. In dimension one a trivial constituent has just been excluded. In dimensions two or four an irreducible constituent either has nontrivial central torus character, or reduces to an irreducible semisimple action. In the latter case the possibilities up to duality and central isogeny are the two-dimensional standard representation, the third symmetric power of that representation, the standard four-dimensional representations of $\mathrm{SL}_4$ or $\mathrm{Sp}_4$, and the tensor product of two standard two-dimensional representations of $\mathrm{SL}_2$. None has weight zero. This short list follows from the highest-weight dimension formula. For a simple factor admitting a nontrivial representation of dimension at most four the types are $A_1,A_2,A_3,C_2$ (including $B_2=C_2$). Type $A_2$ has no four-dimensional irreducible, and a three-dimensional constituent cannot divide dimension four.
* In the two non-self-dual rank-three rows 000114 and 000255, the local unipotent has blocks $(2,1)$ by the table. Thus the connected action cannot be a sum of characters. An irreducible three-dimensional semisimple action is standard for $\mathrm{SL}_3$ or the second symmetric power for $\mathrm{SL}_2$. The latter has only the three-block or identity unipotent types, so only the former occurs, up to the central action. It has no zero weight.
* For 000015, 000024 and 001122 there is a nondegenerate symmetric pairing on each individual character after the twist. Choose an involutive coordinate permutation carrying $b$ to $-b$ up to shift. For the first two interchange the two exceptional positions, and for the third exchange the zeros with the twos. Pair a vector with the permuted second vector by cup product. The inverse property of the permutation makes the pairing symmetric and perfect. It is defined as a Galois pairing over $K(\mu_6)$. If the connected geometric action splits into characters there is again no zero weight. Otherwise it is irreducible, hence its connected image is $\mathrm{SO}_3$. This last alternative requires a separate arithmetic argument.

In a row with no zero weight, avoid a finite list of torsion values by taking a generic element of the connected torus. This is a Zariski open nonempty condition on the group. The remaining rank-five row is kept separate.

## 5. Arithmetic transfer in the non-invariant rows

Take $K_1=K(\mu_6)$. The good Frobenius polynomials on each $V_b$ over $K_1$ are compatible with coefficients in $E=\mathbf Q(\mu_6)$. Indeed the character projector is a finite linear combination of coordinate automorphisms with coefficients in $E$. At good places use the trace formula on powers of Frobenius composed with these automorphisms. The Lefschetz numbers are independent of the coefficient prime, and away from middle degree cohomology and the ambient terms are known. Newton identities give the polynomials. This also supplies compatibility after finite extensions. Twists are rational scalars. One treats a fixed abstract character with a choice of embedding of $E$ into the coefficient closure at each prime.

Apply the single auxiliary finite quotient sieve of §2 of the sections proof to the **whole** primitive middle representation over $K$ on the parameter line. For ratios pull the family back along $(a,b)\mapsto a/b$ on $b\ne0$, which preserves the image by the section $b=1$. Smooth parameters retaining the compact auxiliary image have density one. This also holds in the integer parameter box over $\mathbf Q$. At such a point passing to $K_1$ keeps the identity component of the algebraic image and therefore its connected geometric subgroups on all the character spaces.

For a row with no zero weight there is now a good prime of $K_1$ avoiding all torsion roots of bounded degree over $E$, away from any prescribed finite set. Indeed the relevant open set is nonempty already on the geometric subgroup, and the auxiliary image is Zariski dense in its closure. Apply Chebotarev. Compatibility therefore excludes every finite-image subquotient at every coefficient prime. A finite-orbit vector over a further finite extension would generate such a subrepresentation over $K_1$.

Suppose the connected geometric group is $\mathrm{SO}_3$ in an orthogonal row. The auxiliary specialized connected group over $K_1$ is then $\mathrm{SO}_3$ as well. The infinite-character argument of §1 of the rank-five proof applies with coefficient field $E$ and dimension three. For clarity, a one-dimensional constituent after a finite extension is de Rham and determines an algebraic Hecke character. Embed its value field at the auxiliary prime compatibly with $E$. If it were infinite, the connected joint image would contain $\mathrm{SO}_3\times\mathbf G_m$, whereas compatibility forces the character always to be an eigenvalue. Thus every such character has finite image.

At any coefficient prime, restrict to an open subgroup with connected algebraic closure. If the representation is reducible, a simple submodule is either isotropic of dimension one, or it splits off orthogonally. In the first case the orthogonal flag has three one-dimensional factors. In the second, the only possible larger proper piece has dimension two and is orthogonal, so the connected action there also splits into characters. All these characters are finite by the preceding argument, hence trivial on the connected image. This would give characteristic polynomial $(X-1)^3$ on the subgroup, contradicting compatibility and the auxiliary connected group by Chebotarev after the same finite extension. This proves connected irreducibility, in particular no finite constituent. The argument does not presume semisimplicity at the other coefficient primes.

## 6. Completion

The remaining row 000000 is exactly $V$ of the mirror calculation. For ratios in number-field boxes use Theorem A there for one parameter. For integers use the simple-contact sieve with the nonsquare $3$ in §3 of the rank-five proof, together with the odd-rank determinant argument at the auxiliary image already obtained. Thus this last row also has no finite subquotients at any prime on a common density-one set.

There are finitely many characters. Over $K_1$, projection of any finite-orbit vector to any moving row is again a finite-orbit vector and hence zero. The opposite inclusion follows from the algebraicity proved in §3. Adding the hyperplane square yields $1171$ classes. They can all be defined over one finite extension, uniformly for $\ell$ by comparison. Over any smaller base or other finite extension average a linear combination over a finite normal extension to obtain classes of cycles on that base. The other degrees are ambient by weak and hard Lefschetz. This proves the theorem.

**Scope and comparison.** Katz supplies the hypergeometric systems. The same low-rank character lists are studied in the unverified complex Hodge manuscript of [Zheng, 2612.04681v1, §24](https://hexagonmath.org/abs/2612.04681v1), with stronger motivic objectives. No classification or algebraicity assertion there is a proof input here. The two elementary invariant rings and the surface argument are included explicitly. The arithmetic result concerns simultaneous finite-orbit cohomology on actual number-field specializations. Claims on powers of the **full** fourfold would need control of invariant tensors across the other character spaces.

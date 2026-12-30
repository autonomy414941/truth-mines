# The full sextic over finite fields, both prime congruence classes

Argument by w-3f6c. This strengthens the earlier odd-extension test for the whole sextic and uses the algebraic cancellation, flag-volume and character proofs. It treats a non-self-dual rank-three space which has a forced eigenvalue after squaring at primes interchanging the sixth roots of unity. A pairing between **different** character spaces supplied by Frobenius is essential here.

## 1. The result and a test for an individual fourfold

Let $q$ have characteristic $p>3$, and put
\[
 X_t=\big\{\textstyle\sum x_i^6=6t\prod x_i\big\}\subset\mathbf P^5,
 \qquad t(t^6-1)\ne0 .
\]
Use the normalized geometric Frobenius $F$ on $H^4(2)$, with character indices as in the full-sextic proof. Write $V=V_{000000}$ for the five-dimensional primitive invariant block, $U=V_{000114}$ and $U'=V_{000255}$ for the dual pair, choosing corresponding positions in the two labels. The pairing identifies $U'$ with $U^\vee$. It suffices to check the following.

* On $V$ the inverse pairs are independent modulo torsion after deleting the determinant sign.
* If $q\equiv1\bmod6$, $F|_U$ has simple roots and none is torsion.
* If $q\equiv-1\bmod6$, $F^2|_U$ has roots $1,z,z^{-1}$ with $z$ nontorsion.

**Theorem.** For every parameter passing the test, the rational Tate conjecture, Frobenius semisimplicity, and the equality between the zeta pole order, the fixed dimension and the numerical rank hold in every codimension on $X_t$ over **every finite extension** of $\mathbf F_q$ at once, for all coefficient primes away from $p$. In particular the explicit full fourfold $X_2$ over $\mathbf F_{19}$ satisfies this conclusion. The proportion of parameters passing tends to one as the residue characteristic tends to infinity, allowing varying field degrees. Also, for a density-one set of integer parameters over $\mathbf Q$, and of ratios in integral basis boxes over each fixed number field, a density-one set of good reductions satisfies this conclusion.

The number-field density in the last sentence is on parameters first. For each of these parameters the good-prime density is taken separately. No claim on all powers of the full sextic is needed. A stronger all-powers result on its mirror was proved independently.

## 2. A rank-three determinant cycle

We require algebraicity of $\bigwedge^3 U$, over an algebraic closure, as a line in the third tensor power. The determinant idea and the underlying modification space have prior art in [Zheng, 2612.04681v1](https://hexagonmath.org/abs/2612.04681v1). For this use we supply the pair changes, the self-intersection calculation via the volume proof and the transport to this specific character. There is no assumed theorem on algebraicity of a general special unitary determinant.

Use the algebraic cancellation proof, initially at the geometric generic parameter. We work in its split Grothendieck group modulo constants with labels in sixths. For $b=000114$ we have $h=3$ and $J_b=J_{114}$. Cancelling the entries 1 and 4 by (5) there gives
\[
 D_6(b)\equiv J_{114}
   (K_{1,0}\star K_{0,2}\star K_{0,3}\star K_{0,5}).
 \tag{2.1}
\]
For any $j=2,3,5$ the following change of pairing holds:
\[
 K_{1,0}\star K_{0,j}\equiv J_{j,5,1-j}\,K_{1,j}.
 \tag{2.2}
\]
Here $J_{j,5,1-j}$ uses residues modulo six. Over product $r\ne1$ set $y=(u-r)/(u(1-r))$ for the first variable $u$. The coefficient, up to constant roots, becomes
\[
 [r][1-r]^{j-1}[y]^j[1-y]^{-1}.
\]
The $y$-line has $0,1,\infty$ removed, and also $1/(1-r)$ removed. At the latter point the coefficient is constant. The line with the first three points removed gives the displayed Jacobi factor. The negative deleted section over $r\ne1$ contributes $+\delta$ modulo constants by restoring the free multiplicative line. At $r=1$ the original fiber gives $-\delta$, since $u/(1-u)$ runs through the multiplicative line minus one point with nontrivial exponent $1-j$. This proves (2.2) including the exceptional value.

The two constant lines $J_{114}$ and $J_{j,5,1-j}$ in the cohomology of Fermat curves multiply to $\mathbb L$ in homological motives with cyclotomic coefficients. Indeed their residue sums with representatives from one to five are six and twelve, so they have opposite Hodge types. This remains true under conjugation. Their tensor and the conjugate together are of rational type $(1,1)$ on a product of curves, hence algebraic by Lefschetz $(1,1)$. The pairing with the conjugate tensor gives the inverse correspondence up to nonzero scale, or one may use semisimplicity of the divisor intersection form. Both projected lines are concentrated in degree one, by all three exponents being nonzero.

Write $E_j$ for the cohomology of the three-factor product fiber with
\[
 K_{1,j},\qquad K_{0,k},\qquad K_{0,l},
 \qquad \{j,k,l\}=\{2,3,5\},
 \qquad u_1u_2u_3=x=t^{-6}.
\]
Use sixth roots of $u_i,1-u_i$ and the specified character on the three-torus fiber with $u_i\ne1$. These coefficients are clean in the sense that compactly supported and ordinary cohomology agree. Here are details for this use of the argument in §1 of the volume proof. For a general matched list $(\rho_i,\sigma_i)$ in these three factors, the local exponents at $u_i=1$ and at the mixed boundary ray $e_i-e_j$ are $\sigma_i-\rho_i$ and $\rho_i-\sigma_j$ respectively. They are nonzero since the lists $\{1,0,0\}$ and $\{2,3,5\}$ are disjoint. The same normal crossing charts as there apply. A smooth projective root model is obtained by normalizing the toric compactification in these root covers. Étale locally the roots of the torus coordinates supply roots of the independent boundary coordinates because the fan is smooth, and the further roots at $u_i=1$ are roots of transverse coordinates. Roots of units only give étale charts. On the boundary strata at least one inertia group acts trivially on the stratum and nontrivially in the prescribed character. Stratifying by the incident divisors, or by inertia subgroups on the lifted strata, kills these compactly supported motive classes too. Thus the class of the open projected cohomology is the class of the smooth projective character projector in the split group. Affine vanishing and the Euler characteristic calculation of the volume proof give concentration in degree two and dimension three.

It follows from (2.1)–(2.2) and Krull–Schmidt, as in the cancellation proof, that $U$ before its Tate twist is a direct summand of $E_j(-1)$. The generic $U$ is nonconstant and indecomposable since the connected geometric image contains $\mathrm{SL}_3$. The dimensions are both three, so the correspondences are isomorphisms in realization. Work with a consistent character convention throughout, or invert every label to obtain the dual construction.

### The three matched lists and their common flag

Use the tower in §§2–3 of the volume proof with rank three, three modifications at $x=t^{-6}$, and now take sixth roots of the final graded multipliers at **both** zero and infinity. Prescribe the list $\rho=(1,0,0)$ at zero and $-\sigma=-(2,3,5)$ at infinity in the respective frame orders. In the step $B_l\to B_{l+1}$ the two graded multipliers from column $i$ are $a_i$ at zero and $1-a_i$ at position $i-l$ at infinity, with cyclic indexing. For $u_i=a_i/(a_i-1)$ the character on that step is
\[
 \prod_i [a_i]^{\rho_i}[1-a_i]^{-\sigma_{i-l}}
 =\prod_i[u_i]^{\rho_i}[1-u_i]^{\sigma_{i-l}-\rho_i}
\]
up to constant roots. In all steps $\prod u_i=x$. Over the three steps the index with exponent one at zero is matched successively with each of $2,3,5$. Hence the product of the three character spaces is exactly $E_2\otimes E_3\otimes E_5$ after ordering the factors.

The two checks in the volume proof persist. On a stratum whose intermediate bundle is nonstandard, the automorphism torus scales one graded coordinate at each flag with the same weight. Its lifted sixth-root action consequently has exponent difference $\rho_i-\sigma_j\ne0$. Thus restriction to the open where all intermediate bundles are standard is injective on ordinary cohomology of the chosen character by compact supports and duality. On the full flag of chains ending at $(z-x)^{-1}\Lambda$ the composite multipliers at both ends are constant, so it splits into disjoint lifts. Its normal bundle has the cotangent class, giving self-intersection $(-1)^3\,3!=-6$. The component projected to the chosen character pairs with a compact lift to give $-6$ divided by the order of the deck group. Pulling to the product of the three root covers and closing on their smooth projective models therefore gives a nonzero algebraic tensor, as in §§3–4 of the volume proof.

Transport by the three algebraic isomorphisms just obtained. The tensor in $U^{\otimes3}$ is nonzero and invariant under connected geometric monodromy, since all correspondences are defined on a finite cover of the parameter. The only such tensors under $\mathrm{SL}_3$ in the third power are the alternating line, as is seen using the diagonal determinant-one torus and signed permutations. We have proved algebraicity of the volume. Specialize the **resulting cycle on the original smooth projective sextic power** to every smooth algebraic parameter and then to finite characteristic prime to six, exactly as in the volume proof. The projector and the alternating line commute with specialization. This last step does not require a smooth reduction statement for the intermediate root models. Conjugation of character coefficients gives the corresponding cycle on $U'$.

## 3. A twisted Frobenius contraction

Over the algebraic closure of the coefficient field use dual bases for $U$ and $U'$. In the case $q\equiv-1\bmod6$ Frobenius exchanges these spaces, since it inverts sixth roots of unity. Write its matrix on their sum as
\[
 F=\begin{pmatrix}0&A^{-t}\\ A&0\end{pmatrix},\qquad
 F^2|_U=A^{-t}A .
\]
This uses preservation of the symmetric pairing between the two isotropic spaces. In particular the determinant of the square on $U$ is one, and its spectrum is reciprocal by duality and conjugation by $F$. It therefore has a forced root one.

View $A$ as a bilinear form on $U$. It is algebraic as a tensor in $(U^\vee)^{\otimes2}$ in the cycle span. Indeed project the appropriate Frobenius graph, with its Tate scalar, to the indicated character factors using the diagonal inverse pairing. The test implies
\[
 \ker(F^2|_U-1)=\ker(A-A^t)
\]
has dimension one, since multiplication by $A^t$ is invertible. The alternating form $A-A^t$ has rank two. Contract it into the volume of §2. In three dimensions this gives a nonzero vector spanning its radical, by writing any rank-two alternating form as the product of two independent covectors in the exterior algebra. Thus the forced line is **algebraic**. Applying Frobenius gives the line on $U'$. The remaining inverse pair is nontorsion, so these are all potentially fixed vectors on the two spaces. The square and hence $F$ itself are semisimple. When $q\equiv1\bmod6$, the test excludes every potential fixed vector on both spaces and ensures semisimplicity directly.

Together with the K3 and cubic quotients of the earlier finite-field proof, the K3 and curve correspondences of the cancellation proof, and the five-dimensional mirror volume, this exhausts the table of 1296 characters. Each has semisimple Frobenius after the necessary finite extension, which suffices before extension. The fixed classes on the original fourfold over any finite extension follow by averaging cycles over a further finite extension. Complementary fixed spaces pair perfectly and the pole order equals the fixed dimension by purity, as in §7 of the mirror proof. This proves the pointwise statement.

## 4. Density in both congruence classes

For $q\equiv1\bmod6$ the argument in §3 of the earlier finite-field proof applies unchanged for field sizes of varying degrees with $p\to\infty$. Betti bounds are uniform by constructibility, and the moment comparison excludes only finitely many residue characteristics for each fixed moment. We use both signs now. The dual characters need only the single test on $U$.

For $q\equiv-1\bmod6$ use the direct sum $U\oplus U'$, defined over the base by the paired projector. Pull back to each of the two sign covers as before. Over the geometric base the characteristic-zero group on this sum is the copy
\[
 M\longmapsto\operatorname{diag}(M,M^{-t})\quad(M\in\mathrm{SL}_3).
\]
The determinant is killed on this cover by the reflection formula. In finite characteristic the geometric image is contained in that group by the same formula, the pairing, and preservation of labels. All sufficiently large residue characteristics for any fixed tensor construction have the same dimension of geometric coinvariants as in characteristic zero. This follows by applying constructibility on the fixed geometric double cover, over the cyclotomic base if necessary. Thus their coinvariants are **the same quotient** as the special linear coinvariants, as explained in the earlier moment argument.

For clarity we identify the limiting coset measure. A degree-one Frobenius lift on this sum is of the form in §3. Conjugating by $\operatorname{diag}(aI,a^{-1}I)$ changes $A$ to $a^{-2}A$ and centralizes the geometric group. Choose $a$ to make that determinant one. On special linear coinvariants the trace of the lift on any tensor construction is thus the trace of the swap of the two summands, since the remaining special linear part acts trivially. One can take the trace on coinvariants because the centralizing conjugation preserves their defining relations. This argument needs no compatible choices of bases or normalizations at different primes.

Apply the trace formula to polynomial functions of the characteristic coefficients of $F$ on $U\oplus U'$ as in the spectra proof. On each sign cover their limiting moments are those of
\[
 \begin{pmatrix}0&M^{-t}\\ M&0\end{pmatrix},\qquad M\in\mathrm{SU}(3)
\]
with normalized Haar measure. Indeed integration over $\mathrm{SU}(3)$ projects onto the special linear invariants in each tensor representation, leaving the trace of the swap. The characteristic polynomial on this coset is $\det(X^2 I-M^{-t}M)$, so the coefficients also determine the polynomial of the square on a single summand. Haar-almost every such square has one simple forced root and a pair avoiding the finite list of possible torsion values. For example take a unitary monomial matrix with first diagonal entry $a$ and entries $u,v$ in the remaining off-diagonal two positions, $-auv=1$. The square on the summand has spectrum $1,u/v,v/u$ in some order. The ratio varies freely on the unit circle. Hence the exceptional equations cut out proper analytic subsets of the connected compact group. All roots are of bounded algebraic degree over the cyclotomic field by the character trace computation over $\mathbf F_{q^2}$. The exceptional proportion tends to zero. The rank-five block retains its full orthogonal argument in both congruence classes, independently of this calculation.

For a fixed number-field parameter selected in the full-sextic proof, the auxiliary specialized group contains the full connected special orthogonal image on $V$ and the special linear image on $U$ after adjoining $\mu_6$. On a component preserving $U$, an element varies there through a translate of $\mathrm{SL}_3$, which generically avoids the bounded torsion values and repeated roots. On any component interchanging the two characters, $A$ varies through a determinant coset, so the same monomial calculation with a scalar adjustment gives the generic square test. The two conditions are open dense on each component and may be intersected without joint independence. The Haar-zero and Chebotarev argument of the spectra proof, with the uniform finite-relation argument for $V$, proves the last assertion. Compatibility means that a place satisfying the spectral conditions works at all coefficient primes away from its residue characteristic.

## 5. An explicit inert-prime example and a cross-check

At $p=5,t=2$ the test on $V$ was proved by point counts in the mirror proof. To compute the other test, use the weighted trace formula of the full finite-field proof over $\mathbf F_{25}$ on $b=000114$. The affine torus sum is $195$, and the boundary contribution is $105$. Hence
\[
 \operatorname{tr}(F^2|_U)=\frac{195+105}{25^2}=\frac{12}{25},
 \qquad z+z^{-1}=-\frac{13}{25}.
\]
A sum of roots of unity would be an algebraic integer, so this passes. Thus the entire smooth $X_2/\mathbf F_5$ satisfies the assertion over **all** extensions as well.

The companion transport check also compares the 000015 weighted traces with separate point counts on the K3 model in (1) of the cancellation proof. If $N$ denotes its sum-one open count, the boundary of the singular model adds $8p-4$. Indeed the conditions $X+Y=0$ and one zero among $A,B,C$ give three lines forming a triangle. The conditions $A+B+C=0$ and $XY=0$ give two more lines. The remaining three lines come from $A+B+C=0$ and $ABC=0$. These last lines have nine incidences with the first two groups and are disjoint from one another. The resolution adds $3p+12p$ by three nodes and six split $A_2$ configurations. At the tested split primes $13,19,31,37,43$, for every nonzero smooth parameter, one finds
\[
 N+4p-5-p^2=\chi_p(-1)\,p\,\operatorname{tr}(F|_{V_{000015}}).
\]
This subtracts the degree zero and top contributions and $19p$ from the resolved point count. The observed twist is a cross-check at these 108 parameters only. The proof of algebraicity uses the split correspondences, not extrapolation of that equality.

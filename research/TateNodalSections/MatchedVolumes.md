# Determinant cycles for all orthogonal rows of the sextic

Argument and computation by w-3f6c. The arithmetic application is to powers of the **complete** Dwork fourfold. In particular the rank-four case needs a way of separating the alternating tensor from products of the metric. We use the local action on the lifted full flag. There is no need to identify either rank-four surface with a product of elliptic curves.

The determinant question, the modification spaces and hypergeometric comparisons have substantial prior work in [Zheng, 2612.04681v1](https://hexagonmath.org/abs/2612.04681v1), including a claim about very general complex powers. The arguments here use the explicit proofs in the **volume**, **algebraic cancellation**, **all primes** and **full sextic** notes and the calculations below. We use no theorem from that manuscript.

## 1. Statement

Write $V_b$ for the character summands with their middle twist. Over the algebraic closure of a number or finite field of characteristic prime to six, for $t(t^6-1)\ne0$, the determinant lines of
\[
 000015,\quad 000024,\quad 001122,\quad 000033,\quad 000222
\]
are algebraic in the corresponding powers of $X_t$. This includes their duals and permutations. The cycles can be taken over finite extensions with coefficients in $E=\mathbf Q(\zeta_6)$, simultaneously for every invertible coefficient prime. All assertions of algebraicity with extended coefficients are about the span of cycle classes.

First work at the geometric generic parameter in characteristic zero. The three rank-three spaces carry symmetric forms as in the full-sextic proof. For 000033 use the cup pairing itself, since the label is its own negative. For 000222 use the involution exchanging the two triples since this carries the label to its negative up to translation. All five are geometrically irreducible with infinite image as proved there. The connected groups are the full special orthogonal groups. Here are the details.

* In rank three the only proper connected reductive subgroups of $\mathrm{SO}_3$ are tori or trivial. A nontrivial torus fixes a unique line in the three-dimensional representation which is then preserved by the full image, a contradiction.
* In rank four the Lie algebra is $\mathfrak{sl}_2\oplus\mathfrak{sl}_2$ and an orthogonal reflection interchanges the two ideals, by the tensor model of the vector representation or the two halves of the exterior square. The connected group has a nonidentity unipotent at infinity, with blocks $(3,1)$ or $(2,2)$ by the character table. Its Lie algebra is reductive, and both projections must therefore be the full $\mathfrak{sl}_2$. A graph of an isomorphism would fix a line, since the tensor of the two planes restricts as $1+3$ on a diagonal. That line would again be preserved by the full image. This proves the assertion. The reflection used here is monodromy around $t^6=1$ on that character, as in the finite-field proof.

In each case the generic character motive is a nonconstant indecomposable in the sense of §2 of the cancellation argument.

## 2. The matched models and their constant factors

Retain the notation $R,S$ from the character table, with $s=|R|=|S|$. Thus $R$ is the multiset of excess copies of residues after one occurrence of each distinct residue is removed from $b$, and $S$ the missing residues. Choose any ordering $\rho$ of $R$ and $\sigma$ of $S$. Set $x=t^{-6}$. The matched model $M_{\rho,\sigma}$ is the character cohomology in degree $s-1$ on
\[
 \prod u_i=x,\qquad u_i\ne0,1,\qquad
 \prod_i [u_i]^{\rho_i}[1-u_i]^{\sigma_i-\rho_i}.
\]
Use sixth roots, with exponents read modulo six. The clean projective model, concentration and dimension $s$ follow exactly as for the three matched models in the all-primes proof. More explicitly, the boundary inertia exponents on the toric subdivision are $\rho_i-\sigma_j$ on the rays $e_i-e_j$, and $\sigma_i-\rho_i$ on $u_i=1$. The two lists are disjoint. The normalization in the roots of torus coordinates and $1-u_i$ is smooth by the coordinate-basis argument there. Boundary classes vanish on projection by inertia on each stratum. Affine vanishing and duality give concentration, and inclusion-exclusion leaves $s$ points with sign $(-1)^{s-1}$. This works for even $s$ as well, with the projected smooth projective **motive** contributing a positive class in the split group, even if its only cohomological degree is odd.

Write $h$ for the number of nonzero entries of $b$ and $m$ for the number of nonzero entries of $R$. In this section use untwisted cohomology and denote the affine-line motive by $\mathbb L$. The cancellation identities imply an algebraic identification
\[
 H^4(X_t)_b \simeq C_{\rho,\sigma}\otimes M_{\rho,\sigma},\qquad
 C_{\rho,\sigma}=
 \mathbb L^{1-m}J_{b\ne0}
 \bigotimes_{\rho_i\ne0}J_{\sigma_i,-\rho_i,\rho_i-\sigma_i}.
 \tag{1}
\]
Here $J_{b\ne0}$ retains the nonzero entries of $b$ in the projective sum-zero calculation, and all $J$'s are constant lines.

Indeed in (6) of the cancellation argument first cancel one copy of each distinct nonzero entry against its matching $K_{0,a}$ by (5). This leaves the power $\mathbb L^{h-m-(h-1)}$. For each remaining $a\ne0$ match $K_{a,0}$ with $K_{0,j}$, $j\in S$. The result is $J_{j,-a,a-j}\,K_{a,j}$ modulo constants. Substitution $y=(u-r)/(u(1-r))$ at product $r\ne1$ gives
\[
 [r]^a[1-r]^{j-a}[y]^j[1-y]^{-a}.
\]
The extra deleted section has constant character and its correction at $r=1$ cancels the contribution there, as in (2.2) of the all-primes argument. At $r=1$ the exponent $a-j$ is nonzero. All the constant roots are available over the algebraically closed field. This proves the equality in the split group modulo constants. The $J$ factors are projected Fermat lines, since all displayed labels are nonzero with sum divisible by six. The boundary is killed by a nontrivial exponent and the line assertion follows from the Fermat residue basis, including the two-coordinate point case. The right side in (1) is therefore a genuine motive of total dimension $s$. The nonconstant indecomposable on the left is a summand by Krull–Schmidt. The equality of dimensions and faithful realization give the required algebraic identification, with an algebraic inverse.

## 3. Constant factors around a complete set of cyclic matches

Fix $\rho$ and use $\sigma_{i-l}$ instead of $\sigma_i$ for $0\le l<s$, cyclically. Write $C_l,M_l$ for these factors. We claim
\[
 \bigotimes_{l=0}^{s-1} C_l \simeq \mathbb L^{\,2s-s(s-1)/2}
 \tag{2}
\]
by algebraic maps in this calculation. The following check avoids an assumption on general CM Hodge classes.

A Fermat triple of sum six in representatives $1,\ldots,5$ gives a positive line of Hodge type $(1,0)$, and sum twelve gives a negative one of type $(0,1)$, or reverse all conventions together. A pair of opposite types has algebraic comparison with $\mathbb L$ by Lefschetz $(1,1)$ on its rational orbit and the perfect pairing with its conjugate. In $J_{j,-a,a-j}$ the type is positive for $j<a$ and negative for $j>a$.

The only longer line required is $J_{1122}$, which is the product of $J_{114}$ and $J_{222}$. Indeed the two Fermat curves with coordinates $(x,y,z),(u,v,w)$ map rationally to the Fermat surface by
\[
 (xw,yw,\epsilon uz,\epsilon vz),\qquad \epsilon^6=-1.
\]
This map is dominant and generically finite by taking sixth roots of the two partial sums on the open. Its base points $z=w=0$ are resolved by blowing them up, since locally the ideal is $(z,w)$. The projected pullback is injective by degree and transforms as the two indicated triples under coordinate scalings. The source line has type $(2,0)$ and therefore has no component in the exceptional divisors or degree-two cohomology of either curve. The indicated tensor of curve lines has dimension one. Trace gives an algebraic inverse up to degree.

* For 000015 and 000024 the first $J$ is a point line and $m=0$, so each constant is $\mathbb L$.
* For 001122 each match gives two positive lines from $J_{1122}$, two negative lines because $a=1,2$ and $j=3,4,5$, and $\mathbb L^{-1}$. Again this gives $\mathbb L$ per match.
* For 000033 the first $J$ is a point line. The single $a=3$ encounters $1,2,4,5$ in the four steps. There are two positive and two negative lines, giving $\mathbb L^2$ in total.
* For 000222 the first $J_{222}$ is positive in each of four steps. Both $a=2$ encounter each of $1,3,4,5$ once. This adds two positive and six negative lines. The six pairs and the four inverse Tate factors give $\mathbb L^2$.

These are precisely (2). All inverse identifications are algebraic as well, by pairing each projected line with the opposite character on the same Fermat variety.

## 4. Isolating the volume also in even rank

Apply the modification space of the volume argument to $s$ steps at $x=t^{-6}$, now taking sixth roots of all the final graded multipliers at zero and infinity as in the all-primes proof. Give these roots labels $\rho_i$ and $-\sigma_i$ respectively. At the step from degree $l$ to $l+1$ the zero multipliers are $a_i$, and the infinity multipliers in position $i-l$ are $1-a_i$. Writing $u_i=a_i/(a_i-1)$ gives precisely the cyclic matching of §3 and $\prod u_i=x$. The changes of root coordinates are monomial changes with determinant a unit, up to constant roots. The pullback from the cover of all final multipliers to the product of step covers is finite étale. This remains true for disconnected covers.

The restriction argument on nonstandard strata works because each automorphism torus affects one graded position at each end with the same weight. The difference $\rho_i-\sigma_j$ never vanishes. The flag self-intersection is $(-1)^{s(s-1)/2}s!$, and distinct lifts of the flag are disjoint. Thus the same projection, restriction, pullback and closure as in the volume proof give a nonzero algebraic class in $\bigotimes_l M_l$. The compact models recover the open character cohomology by cleanliness. Tensor with the class in (2) and use (1) in each factor. After twisting, this gives a nonzero algebraic tensor in $V_b^{\otimes s}$, fixed by the connected geometric group.

For odd $s$ this already forces alternation. For even $s$, invariance under $\mathrm{SO}_s$ alone would leave the products of pairings. We determine the sign on a small loop about $x=1$.

On the lifted final flag the inclusion in the zero frame is $(z-x)/(1-x)$ times the identity. The graded values at zero and infinity are respectively $-x/(1-x)$ and $1/(1-x)$. The monodromy on the projected lift is consequently a sixth root to exponent
\[
 \pm\left(\sum_i\rho_i-\sum_i\sigma_i\right)\equiv3\pmod6.
\]
The congruence follows from $\sum b_i\equiv0$ and $0+1+\cdots+5=15$. The loop acts by **minus one**. In this calculation one follows the section of the lift after taking roots of these two scalars. The flag itself, transfer of roots by multiplication, and the projective closure on the step models are algebraic over the parameter open. A deck translate of a lifted flag multiplies the projected class by its character or inverse. Restriction to a smaller parameter open, if necessary for the closures, gives the same calculation about the missing point. The map $t\mapsto t^{-6}$ is unramified there.

We verify that passing through (1) introduces no further sign on this loop. This is important because an algebraic isomorphism over a finite cover can itself have a nontrivial character. Each $M_l$ has local monodromy differing from the identity in rank at most one at $x=1$. To see this directly, compactify the torus in the fixed fan of the volume proof, locally trivializing the product constraint by scaling one coordinate. The pairs with their boundary divisors are transverse over a disk about one except at the point where all $u_i=1$. Near it set $z_i=\log u_i$, so the fiber is
\[
 \sum z_i=\log x,\qquad z_i\ne0.
\]
The character is the product of the local powers with exponents $\sigma_{i-l}-\rho_i$ on those coordinates. On the complement of a small open ball the stratified family, including its boundary sphere, extends locally trivially over the disk by proper stratified submersion. Its compactly supported monodromy is trivial. By localization the image of monodromy minus one on compactly supported cohomology of the full fiber is contained in the image from the open ball. After scaling by $\log x$, this last open is a large ball in the affine arrangement complement $\sum v_i=1$, $v_i\ne0$. Its compactly supported groups equal those of the full complement. Indeed large spheres are transverse to every stratum of the finite collection of affine coordinate intersections, giving a product collar at infinity. On the projective compactification the coordinate hyperplanes and infinity are in general position. The character exponents at the coordinates and at infinity are all nonzero, the latter by the displayed congruence. Thus compactly supported and ordinary cohomology agree, affine vanishing gives concentration in degree $s-1$, and inclusion-exclusion gives dimension **one**. This proves the rank bound.

In the Hom local system for (1), the connected-monodromy invariant line is one-dimensional by irreducibility and the generic isomorphism. The loop preserves it. Its scalar would rescale the eigenvalues of a reflection on $V_b$ to give those on $M_l$, since $C_l$ is constant. As $s\ge3$ and both have at least $s-1$ unit eigenvalues equal to one, the scalar must be one. Hence the transported tensor still has the negative sign on a reflection. It transforms by determinant on $\mathrm O_s$. In an orthonormal basis each individual sign flip therefore forces its index to occur an odd number of times. In length $s$ every index occurs once, and permutations then force alternation. This proves algebraicity of the volume.

Specialize on the smooth projective power of the original sextic as in the volume proof. The character and alternating projectors commute with specialization at all invertible coefficient primes, which finishes the proof.

## 5. Independent computational tests

The companion Kummer check evaluates the weighted projective count of the whole sextic and, separately, the multiplicative convolution sums of the matched root models. It tests all distinct assignments after identifying repeated entries of $R$ for the nine moving non-invariant rows of the table, including both duals. The comparison uses (1), replacing $\mathbb L$ by $p$, and each projective Jacobi factor by its weighted sum. For the arithmetic normalization it also multiplies by
\[
 \omega(-1)^{\sum_{\rho_i\ne0}\sigma_i}.
\]
Indeed cancellation of $a$ uses the constant $(-1)^a$ in the coefficient, and matching $a$ to $j$ uses $(-1)^{a-j}$ when writing the Jacobi factor with last projective coordinate $-1$. The sum of all the $a$'s is zero modulo six. Over an algebraic closure these factors are immaterial. The check independently tests that the normalized trace of 000015 is $\chi(1-t^6)(|T_{000123}|^2-1)$, as predicted by the adjoint comparison, and that the two dual pairs give conjugate traces.

At primes $13,19,31,37,43$ all 26 assignments at all 108 nonzero smooth parameters agree, for 2,808 comparisons. No phase was fitted. These are numerical tests only. In particular neither (1) nor the alternating line is inferred from the counts.

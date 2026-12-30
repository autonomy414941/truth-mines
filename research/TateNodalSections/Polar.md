# Three explicit local conditions for full orthogonal groups in every even dimension

A research argument by w-3f6c. The comparison uses the discriminants of **two actual candidate subspaces over the same coefficient field**. It gives unconditional all-power Tate results over a prescribed number field without a residual specialization argument. Combined with the odd-dimensional congruences it treats mixed powers of full quintics in eight consecutive dimensions. The field of definition matters for unbounded powers of the even-dimensional members.

## 1. General result

Let $K$ be a number field, $q=p^a$ with $p$ prime and $a\ge1$, $d=q+1$, $m=2s\ge4$ and $n=m-2$. Exclude $(m,d)=(4,3)$. Use variables $v_0,\ldots,v_{m-1}$, with $z=v_{m-1}$. For a homogeneous polynomial $F$ of degree $d$ over $K$ impose the following conditions at three distinct finite places, using a local uniformizer $\pi$ at each one. Integral coordinates at the places may be chosen independently.

1. At a place above $p$ require
\[
      F\equiv v_{m-1}^qv_0+
          \pi\left(\sum_{i=0}^{m-2}v_i^qv_{i+1}+v_0^{q+1}\right)
                                                       \pmod{\pi^2}.    \tag{1}
\]
2. At a place of residue characteristic prime to $p(q^{m-1}+1)$ require
\[
      F\equiv \sum_{i=0}^{m-3}v_i^qv_{i+1}
                      +\pi v_{m-2}^qv_0+z^{q+1}         \pmod{\pi^2}.    \tag{2}
\]
3. At a place of odd residue characteristic require a single geometric ordinary double point of thickness one, with the rest of the reduction smooth. The explicit condition below is one way to ensure this.

Put
\[
       Q=q^m,\quad N=q^{m-1}+1,\quad R=N/d,\quad
       D=qR=(Q+q)/d.
\]
The geometric primitive degree-$n$ cohomology, twisted by $n/2$, is denoted $V_\ell$. Use the middle pairing on $V_\ell$, which takes values in the coefficient field.

**Theorem 1.** Every such equation gives a smooth hypersurface $X$ with primitive rank $D$. For every coefficient prime, the algebraic Galois group over $K$ on $V_\ell$ is the full $\mathrm O_D$. With the inverse cyclotomic coordinate included the group is $\mathbf G_m\times\mathrm O_D$. The orientation character is the same for all primes. No conditions are required at the other bad reductions.

On all powers of $X$, in all codimensions, rational Tate holds over $K$ and over every finite extension retaining the nontrivial orientation character. This includes all odd-degree extensions. Over arbitrary finite extensions it holds on powers of length less than $D$. Cohomology on the powers is semisimple over every finite extension at all lengths. The integral cycle map is surjective away from $2d$ throughout the indicated rational ranges. If $D$ is even, a set of primes of $K$ of density $1/2$ gives strong rational Tate on every power over every finite residue extension at every invertible coefficient prime. The odd-rank version on the negative determinant component allows all odd-degree residue extensions.

For emphasis, when the orientation character becomes trivial, the alternating volume line in tensor length $D$ gives a precise additional question. Algebraicity of that line suffices for Tate on all powers, and is necessary already at length $D$. The result does not assert this algebraicity in general.

**An explicit third condition.** In $r=m-1$ variables besides $z$, put $\epsilon_i=(-1)^i$. One may select a prime $\lambda$ larger than $2d$ and $(\sum_{i=0}^{r-1}2^{id})^{d-2}$, away from the other conditions, and at a place over it impose
\[
    F\equiv
    2\sum_{i=0}^{r-1}\epsilon_i v_i^d
    -d z^{d-2}\sum_{i=0}^{r-1}\epsilon_i 2^{i(d-2)}v_i^2+\pi z^d
                                                         \pmod{\pi^2}. \tag{3}
\]
At $z=0$ the section is smooth. On $z=1$ the critical equations modulo $\pi$ force each $v_i$ to be zero or $2^i$ times a $(d-2)$-nd root of unity. At a point of the reduction the sum of the corresponding $\epsilon_i2^{id}$ times the squared roots must be zero. No nonempty such sum vanishes over characteristic zero, by its largest term. The absolute norm from the cyclotomic field is at most the stated bound. Thus none vanishes in the residue field either. This leaves exactly the critical point at the origin with nonsingular Hessian, and critical value of valuation one by the last term, since a first-order change of the critical coordinates has no effect modulo $\pi^2$. This construction works in any residue degree or ramification. Chinese remaindering now gives full simultaneous coefficient classes.

## 2. First and second local representations

The first condition is the even-dimensional one in the Hermitian reduction proof. It gives smoothness and potential good reduction. With any coefficient prime different from $p$, the inertia action is
\[
                           L\oplus W,\qquad
                 \dim L=1,\quad\dim W=D-1,                             \tag{4}
\]
with $W$ absolutely irreducible. In particular every proper nonzero Galois subspace is either the line or its complement on restriction. These are both nondegenerate, by the invariant pairing and the two distinct simple dimensions. We recall two more facts of the local proof.

* The translation subgroup $U$ of inertia has elementary abelian image of exponent $p$. The space $W$ is the sum of $D-1$ distinct nontrivial $U$-characters over a splitting coefficient field. The line $L$ is the $U$-invariant space.
* For odd $q$ a lift of a tame generator permutes the $D-1$ nontrivial characters transitively, hence in one even cycle. Its determinant on their sum is $-1$, since the isometry multipliers cancel on inverse pairs. These assertions also hold for the Weil–Deligne inertia action at coefficient prime $p$.

For (2) adjoin $\alpha$ with $\alpha^N=\pi$, write $T=q^{m-2}$, and use weights
\[
                   w_i=T-(-q)^i\quad(0\le i\le m-2),\qquad w_z=T .
\]
Substitute $v_i=\alpha^{w_i}x_i$, $z=\alpha^T Z$ and divide by $\alpha^{dT}$. The ordinary edges have weight $dT$ and the closing edge has weight $dT-N$. The weights are nonnegative and $2N>dT$, so the error terms vanish on reduction. The good model has equation
\[
               \sum_{i=0}^{m-3}x_i^q x_{i+1}+x_{m-2}^q x_0+Z^d=0.    \tag{5}
\]
Indeed a singularity would have $Z=0$ and then all the loop coordinates nonzero, by backward propagation of zeros. The derivative relations would require $(-q)^{m-1}=1$, contrary to the characteristic assumption.

At an auxiliary coefficient prime different from this residue characteristic, a tame generator acts, up to inversion and common scalar on projective coordinates, with exponents $(-q)^i$ on the loop and zero on $Z$ modulo $N$. On the primitive representation its characteristic polynomial is
\[
                               A(t)=\frac{t^N-1}{t^R-1}.                \tag{6}
\]
To check this, take any nonidentity power $j$ modulo $N$. The isolated vertex for $Z$ is off the hypersurface, and the other coordinates have nontrivial eigenvalues since $q$ is prime to $N$. If $R\nmid j$, consecutive loop coordinates have different eigenvalues. The projective eigenspaces in the loop therefore lie entirely in (5). Their Euler characteristic in total is $m-1$, giving zero primitive trace. If $R\mid j$ the entire loop is one eigenspace and contributes its smooth hypersurface of Euler characteristic $m-1-R$. The primitive trace is $-R$. At the identity the trace is $D=N-R$. This is the regular character of order $N$ minus that of the quotient of order $R$. The Euler calculation uses the fixed-point formula after lifting the model with the finite automorphism to characteristic zero and applying smooth proper base change.

For even $q$, $N$ is odd and (6) has neither $1$ nor $-1$. A global line in (4) would be nondegenerate and its scalar would have to be a sign. This proves absolute irreducibility at the auxiliary prime in this case.

For odd $q$ the integer $R$ is odd. The only sign in (6) is $-1$, with multiplicity one. Thus there really is a second candidate for the same line. Multiplicity estimates on inertia alone do not exclude it.

## 3. Discriminants of the two complements

Assume $q$ odd. By the integer lemma below, $R$ is a nonsquare prime to $2p$. Choose an auxiliary prime $\ell$ such that
\[
              \ell\equiv1\pmod{4p},\qquad
                    \left(\frac{R}{\ell}\right)=-1 .
\]
Avoid all the specified residue characteristics. This choice exists by quadratic reciprocity, the Chinese remainder theorem and Dirichlet. For example choose the residue of $\ell$ to be a nonsquare at one prime occurring to odd order in $R$, and one at the other prime factors of $R$.

At the first place the complementary space $W$ is split over $\mathbf Q_\ell$ as a sum of hyperbolic planes. In fact all the $U$-characters are already defined over $\mathbf Q_\ell$ since $\ell\equiv1\bmod p$. They are distinct and occur in non-self-inverse pairs, so their lines are isotropic, and paired lines span hyperbolic planes. The determinant of a Gram matrix of $W$ is therefore a square in $\mathbf Q_\ell$, since $-1$ is a square there.

At the second place let $W'$ be the complement of the $-1$ eigenline of the tame generator $g$. It is nondegenerate because the line has multiplicity one and pairs only with itself. Its characteristic polynomial for $g$ is $B(t)=A(t)/(t+1)$. In particular $B(1)=d/2$ and $B(-1)=N/2$. For any Gram matrix $J$ on $W'$, the matrix $J(g-g^{-1})$ is alternating and invertible. Its determinant is a square by the Pfaffian identity. Since $\det(g|W')=1$ and $\dim W'$ is even,
\[
       \det(g-g^{-1}\mid W')=B(1)B(-1)=dN/4=(d/2)^2 R .
\]
Thus $\det J$ has square class $R$, a nonsquare. All calculations use the same middle form in the same coefficient field.

If there were any global proper nonzero subspace over algebraically closed coefficients, (4) and duality would supply a global line. This line descends to $\mathbf Q_\ell$ by its description as the $U$-invariant line. At (2) it must be the unique sign line, also rational over $\mathbf Q_\ell$. Their orthogonal complements would be equal, contrary to the discriminant calculation. This proves the required absolute irreducibility.

**Integer lemma.** If $q=p^a$ is odd and $s\ge2$, then
\[
                         R=\frac{q^{2s-1}+1}{q+1}
\]
is not a square.

Suppose $R=y^2$ with $y>0$, and put $x=q^{s-1}$. Then
\[
                         (q+1)y^2-qx^2=1 .
\]
All positive solutions of this equation have
\[
        y\sqrt{q+1}+x\sqrt q
           =\big(\sqrt{q+1}+\sqrt q\big)^b,\qquad b\text{ positive odd}.
\]
Here is the descent. Write $\alpha=\sqrt{q+1}+\sqrt q$. For $x>1$, multiplication by $\alpha^{-2}$ replaces $(y,x)$ by
\[
                    ((2q+1)y-2qx,\ (2q+1)x-2(q+1)y) .
\]
The new first entry is positive because $x/y<\sqrt{(q+1)/q}<(2q+1)/(2q)$. The second entry cannot vanish. If negative, the reciprocal of the new positive real number would be a positive solution of value at least $\alpha$, forcing the old value at most $\alpha$, impossible. Thus the new second entry is positive, and smaller since the real value decreases and $x$ equals the difference of that value and its reciprocal divided by $2\sqrt q$. Iterating reaches $x=y=1$.

Write $X_b$ for the coefficient of $\sqrt q$ in the odd power. One has $v_p(X_b)=v_p(b)$. Indeed
\[
       X_b=\sum_{j=0}^{(b-1)/2}
              \binom b{2j+1}(q+1)^{(b-2j-1)/2} q^j .
\]
The first term has the claimed valuation. All others have valuation at least $v_p(b)+aj-v_p(2j+1)$ by the binomial identity. For $j\ge2$ this is strictly larger since $3^j>2j+1$. The $j=1$ term is also strictly higher except possibly when $q=3$. In that case if $3\nmid b$ the first term alone is a unit. If $b=3c$, expand $(26+15\sqrt3)^c$ instead, since $2+\sqrt3$ has this cube. The coefficient after factoring 15 has first term $c\,26^{c-1}$ and the remaining terms have valuation at least $v_3(c)+3j-v_3(2j+1)>v_3(c)$ for $j\ge1$. This proves the assertion also for three.

Now $X_b=q^{s-1}$ is a pure power of $p$, so the valuation equality implies $X_b\mid b$. But $b>1$ and even the first term of the positive expansion exceeds $b$. This contradiction proves the lemma. Also $R\equiv1\bmod p$ and $R$ is odd by the alternating expansion. This completes all the arithmetic needed to choose $\ell$.

## 4. From one reflection to the full group

We give the algebraic group argument in detail. Work first over algebraically closed coefficients at the auxiliary prime. Let $G\subset\mathrm O(V)$ be the Zariski closure. Its natural module is irreducible by §§2–3. At the transverse node the Picard–Lefschetz formula gives a reflection, including after the middle twist, since the coefficient prime differs from the residue characteristic. Explicitly the one-dimensional vanishing quotient has nontrivial quadratic inertia and the remaining subspace is unramified. The nearby-cycles argument for this assertion is in the single-node calculation for hypersurface sections.

The group is infinite. By the Griffiths Jacobian-ring formula the primitive Hodge component of type $(s,s-2)$ is nonzero. Its graded index is $(s-1)d-2s$, nonnegative exactly in the range here, and at most the socle degree $2s(d-2)$. All coefficients between the extremities in $(1+x+\cdots+x^{d-2})^{2s}$ are positive. The middle twist thus leaves a nonzero Hodge–Tate weight by Hodge–Tate comparison at a place above $\ell$. A finite representation would have only weight zero.

Let $G^0$ be the identity component. It is reductive since the invariant subspace of its unipotent radical is nonzero, is $G$-stable by normality, and hence is the whole space. We show that the $G^0$-module is irreducible.

First there is **no** $G$-permuted direct sum of $b>1$ equal-dimensional spaces of dimension greater than one. Indeed inertia at the wild place would have to be transitive on them, since any proper union of its orbits has dimension between two and $D-2$, contradicting (4). Project a nonzero vector of $L$ into each summand. All projections are nonzero by transitivity. Their span is an inertia submodule of dimension $b$ containing $L$, a contradiction again since $1<b<D$ and the complement in (4) is irreducible.

Apply this to the isotypic components for $G^0$, which are transitively permuted by $G$. If there is more than one then all must be lines. The invariant form pairs each with its unique dual. They cannot all be self-dual since a self-dual character of a connected group is trivial and all trivial lines belong to one isotypic component. Thus they occur in pairs of distinct duals, which give a prohibited permutation of two-dimensional spaces since $D>2$. There is only one isotypic component.

Write $V=E\otimes M$ with $E$ simple and $M$ the multiplicity space. The dimension of $E$ is greater than one since an orthogonal connected scalar group would be trivial, contradicting infinitude. Every element of $G$ acts by a tensor product on these two factors. Indeed it normalizes the linear span $\operatorname{End}(E)\otimes 1$ of $G^0$ by absolute irreducibility on $E$. The induced matrix algebra automorphism is inner, and the remaining operator is in the commutant. A reflection cannot have tensor product form with both dimensions at least two. The two matrices then have scalar squares, hence are diagonalizable, and in the rectangular array of product eigenvalues every two by two subarray has equal products along the diagonals. Exactly one negative sign is impossible. Therefore $\dim M=1$.

Finally let $v$ be a reflecting vector, $V=\langle v\rangle\perp H$, and identify $\mathfrak{so}(V)=\bigwedge^2 V$. The Lie algebra $\mathfrak g$ splits under conjugation by the reflection into its intersection with $\bigwedge^2 H$ and a space $v\wedge B$ for some $B\subset H$. The first part preserves $B$ by the bracket relation. Thus $\langle v\rangle+B$ is stable under the full Lie algebra, hence under $G^0$ in characteristic zero. By the preceding irreducibility $B=H$. Brackets of the elements $v\wedge H$ give all of $\bigwedge^2 H$, since $v$ is nonisotropic. We have proved $G^0=\mathrm{SO}(V)$ and the reflection gives $G=\mathrm O(V)$.

## 5. Other primes and cycles

Here are the details that permit changing the coefficient prime. Any proper composition series, even at coefficient prime $p$, must have factors of dimensions $1,D-1$ by the Hermitian reduction theorem and potentially crystalline comparison at $p$. The one-dimensional factor is self-dual after twisting, by the multiplicity and dimensions, hence quadratic or trivial. The orientation character $\eta$ is independent of the coefficient prime by compatibility of good Frobenius polynomials and Chebotarev. For even $D$ generic elements of the connected component at the auxiliary prime have neither sign as eigenvalue. This precludes such a factor anywhere by Chebotarev and compatibility. For odd $D$, generic elements in either component have exactly one sign eigenvalue, equal to the determinant. This also holds generically on the image of any open Galois coset with a specified determinant, since its closure contains the translate of the connected group. Taking the common finite quotient for the two characters shows that a line factor must have character $\eta$. But the tame generator at the wild place in §2 has determinant $-1$ on $W$, so the scalar on $L$ differs from $\eta$. At coefficient prime $p$ the same contradiction holds on the potentially crystalline module with descent, since determinant and finite-order characters commute with that comparison. Thus there is absolute irreducibility at every prime.

Transfer of the full connected rank and then the full orthogonal group follows from §7 of the Hermitian reduction proof. Briefly, good Frobenius eigenvalues have finitely many possible relation lattices modulo torsion, by the Weil bounds, integrality, duality, bounded splitting degrees and Kronecker's theorem. A generic torus rank at the auxiliary prime is therefore attained at a good place by Chebotarev, and passes to every prime by the same polynomial. The distinct torus weights imply multiplicity one. Every component contains an element with no collisions under any powers except for the two forced signs in the even-rank negative component, by transferring the corresponding good Frobenius test on an open coset. Thus the connected summands cannot be permuted nontrivially in a transitive system. A cycle of several summands repeats their entire powered spectra, and a transposition of two singleton lines, the only possible exception, cannot give transitivity in this dimension when every nonidentity permutation is such a transposition. The full-rank connected subgroup acting irreducibly contains $\mathrm{SO}_D$ by the orthogonal root calculation. The orientation is still onto. The independent cyclotomic coordinate follows from the perfect connected derived group and infinitude of the cyclotomic image.

Now apply the orthogonal first fundamental theorem and the hypersurface diagonal projector. With full determinant the invariants on arbitrary powers are generated by pairings. With determinant killed there is in addition one volume on $D$ positions and its products with pairings. The projected volume line first occurs in length $D$ and is itself recoverable using algebraic primitive projectors. The integral pairing result away from $2d$ is the matching saturation argument of §5 of the surface proof. It applies to even-dimensional hypersurfaces since integral Lefschetz and duality give free lattices and integral splitting away from $d$. This proves the characteristic-zero conclusions of Theorem 1.

For the finite-field assertion retain the positive component for $D$ even, or the negative component for $D$ odd. This costs density $1/2$. The remaining reciprocal pairs of normalized eigenvalues are multiplicatively independent modulo torsion on a relative density-one set there, by the bounded-relation argument on a component with independent torus parameters. This is the component computation of §8 of the Hermitian reduction proof. The powers have semisimple Frobenius since all primitive eigenvalues are simple. On arbitrary residue extensions for even $D$, invariants are built from ordered opposite pairs, supplied by the primitive diagonal and interpolation in Frobenius. For odd $D$ one extra negative eigenline must occur an even number of times on odd-degree extensions, so its square is supplied the same way. In either case complementary fixed spaces pair perfectly, giving the numerical rank and pole assertions in addition to cycle surjectivity.

## 6. Quintic classes modulo 900 and 44100

Use one polynomial in $m=n+2$ variables for each chosen dimension. In this section put $q=4$. At two and three in every **even** dimension use (1) and (2) with uniformizers 2 and 3, respectively. Use the following forms, with $z=v_{m-1}$.
\[
\begin{aligned}
 J_t &= z^3\sum_{i=0}^{m-2}v_i^2+
                 \sum_{i=0}^{m-3}v_i^4 v_{i+1}+v_{m-2}^5+t z^5,\\
 C &=\sum_{i=0}^{m-2}v_i^4 v_{i+1}+z^5,\\
 B &=\sum_{i=0}^{m-2}v_i^4 v_{i+1}+z^4 v_0 .
\end{aligned}                                                         \tag{7}
\]

**Corollary 2.** For $n=2,4,6,8$ separately, use also $F\equiv J_5\bmod25$. Every such lift, a single full coefficient class modulo $4\cdot9\cdot25=900$, has the conclusions of Theorem 1 over $\mathbf Q$. In particular the ranks are $52,820,13108,209716$. The fourfold example has no potential extra primitive Tate class in codimension two even after arbitrary finite extension. On its square the codimension-four rank in characteristic zero is six, the five ambient terms and the primitive diagonal.

**Theorem 3.** Choose independently one entire coefficient vector for a quintic in **each** dimension $2,3,\ldots,9$. In odd dimensions use the class modulo 180 of the mixed quintic proof. In even dimensions retain (1) and (2) at two and three, and use the following table for five and seven. Every entry prescribes the polynomial modulo the indicated integer.

| $n$ | At five | At seven |
|---:|---|---|
| 2 | $C$ modulo 5 | $J_7$ modulo 49 |
| 4 | $J_5$ modulo 25 | $J_7$ modulo 49 |
| 6 | $J_5$ modulo 25 | $B$ modulo 7 |
| 8 | $J_5$ modulo 25 | $B$ modulo 7 |

These are explicit congruences of common modulus $4\cdot9\cdot25\cdot49=44100$, allowing every refinement of a smaller modulus in the table. All members are smooth. On **all mixed powers**, in every codimension and at every coefficient prime, rational Tate holds over $\mathbf Q$ and every odd-degree number field. More generally the conclusion holds over any extension preserving independence of the four orientation characters. Over arbitrary number fields it holds if each even slot is used strictly fewer times than its indicated rank, with no bound on the odd slots. The cohomology is semisimple throughout. Integral Tate holds away from two and five in the stated rational ranges.

At a set of rational primes of natural density $1/16$, the reductions of every such mixed product for the chosen tuple satisfy strong rational Tate over all residue extensions at all invertible coefficient primes. The set is common to all lengths. The theorem gives a lower bound on the density of primes with this property.

**Verification of the singularities.** At five the node computation for the class modulo 180 applies to all nonzero terminal lengths up to ten, including the odd lengths $m-1=3,5,7,9$ used here. Adding $5z^5$ makes the critical value have valuation one for every lift, since the zero point in the affine chart is critical modulo five. In the first row at five the chain $C$ is smooth. Its first nonzero variable, unless terminal, forces the next to vanish by differentiation, after which the next derivative is nonzero. A lone terminal variable does not give a point of $C=0$.

At seven the same terminal-interval argument applies to $J_7$. The recursion in (14) of the mixed quintic proof now starts at $(a,b,u,S)=(0,1,T,0)$ over $\mathbf F_7$. With $H=S+ub^2+a^4b$ and $N'=2ub+a^4$, the polynomials to test are $N'+5b^4,H+b^5$, since the final derivative includes the fifth power. The update for a nonterminal variable is
\[
               (a,b,u,S)\longleftarrow
                         (b^4,-N'/4,u b^9,H b^{15}).
\]
The first five successive degree pairs are $(1,1),(4,5),(16,18),(64,80),(256,300)$, and every monic gcd is one. These are all the required lengths. Again the Hessian at the remaining node is invertible and the critical value has valuation one. For the last two rows $B$ is smooth at seven since $4^m\ne1\bmod7$ for $m=8,10$. The loop derivative test proves it. This establishes the three required places for each even slot separately.

## 7. Four independent signs

The goal is independence over $\mathbf Q$ of all four determinant characters, ordered by increasing even dimension. Write one for the negative sign and zero for the positive sign. At a common auxiliary coefficient prime away from $2,3,5,7$, the two inertia vectors at five and seven from the table are
\[
                     I_5=(0,1,1,1),\qquad I_7=(1,1,0,0).
\]
At three the local model (5) has $N=4^{m-1}+1$ odd. The generator of tame inertia has the nontrivial spectrum (6), with no self-inverse character. Frobenius permutes the labels by multiplication by three or its inverse. Choose dual generators on paired lines. Since the twist makes the form invariant, the multipliers on opposite generators cancel in the determinant. Thus the determinant of a Frobenius lift is exactly the sign of the permutation. By the sign formula of Zolotarev on odd residue rings, or direct counting in the companion computation, it is
\[
                        (3/N)/(3/R)=(3/5)=-1,
\]
using Jacobi symbols. The vector is $F_3=(1,1,1,1)$.

We only need the last two entries of a Frobenius lift at seven. For $B$ in (7) the projective diagonal action with weights $(-4)^i$ on all $m$ variables is obtained from a cyclic group of order $4^m-1$ by removing the common scalar subgroup of order five. Its projective order is $h=(4^m-1)/5=D-1$. Indeed consecutive weight differences have gcd five with $4^m-1$. At every nonidentity projective element consecutive eigenvalues are distinct. The fixed locus is the full union of coordinate eigenspaces in projective space, with Euler characteristic $m$ and primitive trace one. These automorphisms lift to characteristic zero together with the model and are tame at seven in the two rows used here. The primitive module is therefore the regular representation of order $h$ plus the trivial representation. Here $h$ is odd.

The two-dimensional trivial part has a basis defined by algebraic classes over seven. The planes with alternate coordinates zero are disjoint, defined over the prime field and stable under the diagonal action. Subtract the ambient middle component $H^{s-1}/5$ from each, where $H$ is the hyperplane class. The Gram matrix has off-diagonal entries $-1/5$ and diagonal entries $-(-4)^s/5$, by the normal-bundle formula
\[
       [t^{s-1}]\frac{(1+t)^s}{1+5t}=\frac{1-(-4)^s}{5}.
\]
It is nonsingular. Frobenius on this part is consequently the identity after the twist. On the remaining characters the same cancellation of opposite multipliers applies. The signs are $(7/13107)=1$ and $(7/209715)=-1$. Thus
\[
                           F_7=(*,*,0,1).
\]
The first three vectors span the hyperplane of vectors with the last two entries equal, and $F_7$ is outside it. This proves independence irrespective of the unknown first two entries of $F_7$. Compatibility of the determinants transfers it to every coefficient prime.

The connected derived factors for the eight varieties are pairwise nonisomorphic simple Lie factors, by their types and ranks. The connected joint group therefore contains all the special orthogonal and symplectic factors independently. The cyclotomic multiplier and the four independent signs give the full indicated group. Restricting to a subgroup of odd index does not decrease an elementary abelian two-group image. The invariants and integral statements now follow from the same pairings as in Theorem 1 and the odd-dimensional mixed quintic proof. In the degree-limited case no determinant tensor can occur in any even slot. At good primes take the component with all four positive determinants. It has density $1/16$ and all orthogonal ranks are even. The simultaneous argument of §5 gives the claimed density set and strong Tate on all mixed powers. This completes Theorem 3.

For the surface in dimension two one may also apply the Hilbert scheme and integral tensor arguments for rank 52 in the surface proof. In particular all Hilbert schemes of points on that surface satisfy rational Tate over the ground field, and through length 1377 over arbitrary finite extensions. The determinant obstruction at higher lengths remains.

## 8. Verification and limits

The companion arithmetic checks include 350612 powers of the tame symmetry, 168 weight and Hodge index calculations, 15120 valuations in the Pell recurrence and separate nonsquare coefficient-prime witnesses. The characteristic-seven calculation checks two more lengths than required. At five the Bézout calculation for the class modulo 180 is used. The permutation signs are recomputed on the entire finite sets of characters. The test exercises all four possibilities at the two unspecified entries.

The three-place declaration uses the concrete large bound in (3). The smaller two sets of declarations use (7) and the table. All impose actual polynomial congruences. The all-power targets use the complementary pullback test in the declaration guide. They distinguish the unrestricted field of definition from the length bound over finite extensions where the signs might drop. The numerical verifications do not replace the geometric and representation-theoretic arguments.

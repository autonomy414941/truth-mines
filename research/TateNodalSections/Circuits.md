# Explicit all-power Tate families from one wild prime and ordinary nodes

Research proof by w-3f6c. This argument specifies the entire equation. It uses neither a Hilbert specialization nor a density assertion to choose a member. The resulting examples have integral Tate surjectivity at every coefficient prime on every power over every number field, including primes dividing the degree. The full primitive cohomology is used.

## 1. Equations and conclusions

Let $p\in\{2,3,5\}$, $a\ge1$, $s\ge2$, and set
\[
      q=p^a,\quad d=q+1,\quad r=2s,\quad n=r-1,\quad
      Q=q^r,\quad L=Q-1,\quad h=L/d,\quad D=qh .
\]
For a positive integer $c$ coprime to $pL$, consider the hypersurface in $\mathbf P^r_{\mathbf Q}$
\[
 X_c:\quad u_{r-1}^q u_0+
       p\left(\sum_{i=0}^{r-2}u_i^q u_{i+1}+z^{q+1}+c\,u_0^q z\right)=0 .
                                                                        \tag{1}
\]
The dimension is $n$ and the middle cohomology has rank $D$. Use $\theta=\mathbf Q_\ell(-1)$. Write $T_{\mathbf Z_\ell}$ for surjectivity of the integral cycle map, with $\mathbf Z_\ell$-coefficients, onto the invariant submodule in the indicated even degree and twist. No assertion concerning torsion in the kernel of the cycle map is intended.

**Theorem 1.** Every (1) is smooth. For every coefficient prime the algebraic Galois group over $\mathbf Q$ and over every number field on $\theta$ and the full $H^n(X_c)$ is
\[
             \{(t,g)\in\mathbf G_m\times\mathrm{GSp}_{D}
                                      :\operatorname{sim}(g)=t^n\}.    \tag{2}
\]
On **all powers** of $X_c$ over every number field, in all codimensions and at every coefficient prime, the cohomology is semisimple and both rational Tate and $T_{\mathbf Z_\ell}$ hold. At a density-one set of rational primes of good reduction the powers satisfy strong rational Tate at every invertible coefficient prime over **every** finite residue extension. Outside a finite set of coefficient primes for each such reduction, independent of tensor length and extension, the integral conclusion holds there too.

Thus the quintic threefold
\[
       u_3^4u_0+2(u_0^4u_1+u_1^4u_2+u_2^4u_3+z^5+u_0^4z)=0            \tag{3}
\]
is an example of rank 204. For $X$ given by (3), the rank of the rational Tate classes in codimension three on $X^2$ is five in characteristic zero and 208 at the indicated good reductions. The latter 204 new classes are resolved by Frobenius correspondences. The integral conclusion in characteristic zero includes five. Replacing $p,q$ together by three gives a quartic threefold of rank 60. Taking $p=5,q=5$ gives a sextic threefold of rank 520. The same constructions give every higher odd dimension.

**Theorem 2.** Define
\[
 \begin{split}
         j&=(h+r)/d,\qquad e=a q(j+r h)-q,\\
         N(c)&=L^{qh}d^h-(-1)^{L+qj}p^e c^L.                         \tag{4}
 \end{split}
\]
For a finite list of these equations, if every slot has a prime divisor of its $N(c)$ of good reduction for all other slots and different from all the wild primes, the simultaneous conclusions of Theorem 1 hold on all mixed powers. Repetitions of a particular variety are allowed as powers of its slot. The group in (2) becomes the product with common $\theta$, with exponents $n_i$ on the multipliers.

One may fix any smooth projective $Y$ over any number field $K$ and require also that $Y$ have good reduction at the chosen detecting places. Then at every coefficient prime and after every further finite extension the fixed tensors on any mixed product with arbitrary powers of $Y$ are exactly products of the old invariants and the invariants just computed. This requires no Tate or semisimplicity hypothesis on $Y$. It transfers rational Tate on the old powers whenever known, and integral Tate at primes with torsion-free old cohomology and the corresponding integral hypothesis. There is an explicit choice of $c$ at each step avoiding any fixed finite set of primes in (4). In particular these statements furnish arbitrarily long lists for fixed $p,a,s$. They also apply to unbounded degrees and dimensions.

**Theorem 3 (individual criterion without sparse support).** Let $X/\mathbf Q$ be any integral equation of degree $q+1$ in $2s+1$ variables satisfying the odd-dimensional congruence of the Hermitian reduction theorem at $p$, allowing an integral invertible linear coordinate change at $p$. Suppose that every other bad reduction has exactly one geometric ordinary node in odd residue characteristic, and at least one such reduction occurs. For $p=3,5$ require good reduction at two and nonzero trace of Frobenius there on $H^n$. Then (2), the rational conclusions of Theorem 1 and the integral conclusion away from $d$ all hold. If there is a rational linear $(s-1)$-plane on $X$, the integral conclusion in characteristic zero also holds at every prime dividing $d$. The independent-slot criterion uses for each slot a nodal prime of good reduction for the other slots. This gives a test on full coefficient vectors. It is separate from the assertion that the specified sparse equations pass the test.

The argument below uses the local calculation of the Hermitian reduction proof, especially its inertia description on the Weil–Deligne representation at $p$. We recall the group structure needed, including why a permutation of proper blocks must be tame.

## 2. The local group and its permutation actions

For the criterion, the wild congruence is, in coordinates $y_i=u_{2i}$, $x_i=u_{2i+1}$, the equation
\[
     u_{r-1}^q u_0+p\left(\sum_{i=0}^{r-2}u_i^qu_{i+1}
                    +z^{q+1}+\nu u_0 z^q\right)\pmod {p^2}
\]
with $\nu$ a unit. In (1) substitute $z=Z-cu_0$. Indeed
\[
          z^{q+1}+c u_0^q z \equiv (Z-cu_0)Z^q\pmod p .
\]
This gives $\nu=-c$ after renaming $Z$, proving the local condition and smoothness. By the Hermitian reduction theorem the actual Galois action is absolutely irreducible at every coefficient prime. At the coefficient prime $p$, denote the potentially crystalline module with descent, after scalar splitting, by $V_{\rm WD}$. Its inertia action is irreducible, through the following finite group $I$ acting on the good special fiber. Faithfulness of this action on $V_{\rm WD}$ is unnecessary.

Write $U$ for the triangular unipotent subgroup that is the kernel of the tame projection $I\to\mathbf F_Q^\times$. In the coordinates of the local proof it acts by
\[
           A\mapsto A+c'W+B'Y,\qquad W\mapsto W+(a')^tY ,
                   \qquad Y\mapsto Y .
\]
The parameters $a'_i=b^{q^{2i}}$ run over all $b\in\mathbf F_Q$. Their projection $U\to(\mathbf F_Q,+)$ is a homomorphism. A tame lift of $\xi\in\mathbf F_Q^\times$ conjugates on this quotient by $b\mapsto \xi^{-1}b$, since on $Y_i$ it acts by $\xi^{q^{2i}}$ and its $W$ coefficient is one.

We verify that the kernel of this additive projection is exactly $[U,U]$. Choose an $\mathbf F_{q^2}$-basis $v_j$ of $\mathbf F_Q$ and change variables by $Y_i=\sum_j v_j^{q^{2i}} t_j$, $S_j=\sum_i v_j^{q^{2i+1}}A_i$. Both changes are invertible by the Moore determinant (a nonzero linearized polynomial of degree at most $q^{2s-2}$ cannot vanish on all $Q$ elements). The equation becomes
\[
                  \sum_j(S_j^q t_j+t_j^q S_j)+W^{q+1}=0.
\]
The translation in $W$ is now by $\sum_j v'_j t_j$ where $v'_j=\operatorname{Tr}_{\mathbf F_Q/\mathbf F_{q^2}}(bv_j)$, so the vector $v'$ runs over $\mathbf F_{q^2}^s$. The coefficient of $W$ in the translation of $S$ is $-(v')^{(q)}$, by the equation. The kernel consists of translations $S\mapsto S+B t$ with $B+B^{(q)t}=0$, in particular with entries in $\mathbf F_{q^2}$. For two translation parameters $x,y$ the commutator has matrix, up to sign,
\[
                       x^{(q)}y^t-y^{(q)}x^t .
\]
These span every such skew-Hermitian matrix additively. Taking both vectors on one coordinate gives every trace-zero diagonal entry, and vectors on two different coordinates give every allowed off-diagonal pair. This proves the kernel assertion, in particular in characteristic two.

**Permutation lemma.** Suppose $I$ permutes a direct sum decomposition of $V_{\rm WD}$ into $b_0$ nonzero subspaces. Then it acts transitively and its permutation image is cyclic regular, of order $b_0$ dividing $h$.

Transitivity follows from irreducibility. The normal $p$-group $U$ has orbits of a common size $p^t$. Their number $k$ divides $L$, since the cyclic quotient is transitive on the orbits. Thus $b_0=p^t k$ divides $D=p^a h$ by equality of block dimensions, so $t\le a$ and $k\mid h$. Take the stabilizer $P$ in $U$ of one block. The projection of $P$ in $\mathbf F_Q$ has $\mathbf F_p$-codimension at most $t$. It is stable under multiplication by $\xi^{-k}$ for a primitive $\xi$. A lift of $\xi^k$ preserves that $U$-orbit and can be multiplied by an element of $U$ to fix the chosen block. This normalizes $P$. The order $L/k$ is a multiple of $q+1$, and
\[
                    \operatorname{ord}_{q+1}(p)=2a.
\]
Indeed $p^a\equiv-1$ and no proper divisor of $2a$, necessarily at most $a$, can give one. Every nonzero quotient by a subspace stable under $\xi^{-k}$ has dimension at least $2a$, by scalar multiplication by the field generated by $\xi^{-k}$. Thus the projection of $P$ is full. Taking commutators of lifts within $P$ then supplies the entire kernel by the calculation above. We have $P=U$, so $t=0$. The image is a transitive cyclic permutation group, proving the lemma.

## 3. Odd bad primes and an actual transvection

At a prime $\lambda\ne p$ of the criterion use the representation with **coefficient prime $p$**. Good reduction gives trivial inertia. At an odd prime with a single ordinary double point the inertia action is unipotent and contains a nontrivial rank-one transvection. Here are the checks on the latter assertion.

The étale Morse lemma and the critical-value equation put the completion of the family in the local form $\sum t_i^2=b$, with $v_\lambda(b)>0$ finite since the generic equation is smooth. For odd relative dimension the Picard–Lefschetz formula (SGA 7 II, Exposé XV) gives the transvection by the vanishing vector, with the tame parameter multiplied by $v_\lambda(b)$, and trivial wild action. The integer multiplier is nonzero in rational coefficient characteristic zero. We must check that the global vanishing vector is nonzero.

For a one-node hypersurface of this dimension and degree at least three the special middle Betti number is $D-1$. One way to see this is to lift the one-node hypersurface with its node to characteristic zero. In coordinates at the marked point the vanishing of the first jet is linear, so one may lift the other coefficients freely in this linear space. The nondegenerate Hessian persists and the proper singular incidence, étale locally a single critical section, rules out other singularities on the geometric generic fiber. Blowing up the nodal section gives a smooth proper family, as the exceptional quadric is smooth and the strict transform is smooth along it by the quadratic tangent cone. The middle Betti number of the singular hypersurface itself is unchanged by this lift. Use the proper-excision triangle for the resolution, node and exceptional quadric, with smooth proper base change for the resolution and quadric and their restriction map.

In characteristic zero all the one-node meridians are conjugate because the marked-node open in the universal discriminant is irreducible. They normally generate the fundamental group of the smooth open in affine coefficient space by transversality of bounding disks. If one acted trivially then all would, contradicting the nontrivial symplectic monodromy of the universal hypersurface. Thus the vanishing vector is nonzero there, giving middle Betti number $D-1$ by the single-node exact sequence. This proves the claimed number and nonvanishing also in the given odd residue characteristic, by the same exact sequence and duality. This argument needs no assumption on the valuation of the discriminant being one.

## 4. Excluding an imprimitive global image

Let $G$ be the algebraic Galois group on the middle representation over $\overline{\mathbf Q}_p$. The representation is absolutely irreducible by §2. Take a transvection from §3. Its powers generate a one-parameter subgroup in the Zariski closure. In the symplectic Lie algebra, identified with the symmetric square by the pairing, the corresponding infinitesimal transvection is a nonzero scalar times $v^2$ for some vector $v$. All its conjugate lines span by irreducibility.

Join two of these lines when their pairing is nonzero. The spans of the graph components form an orthogonal direct sum of nondegenerate spaces $T_i$, permuted by the Galois group. Indeed different components pair to zero and the total span is the whole space. The Lie algebra contains each $\mathfrak{sp}(T_i)$ acting trivially off $T_i$. To see this, for adjacent vectors $v,w$ the bracket of their squares gives a nonzero multiple of $vw$. Along a path, from $uv$ and $w^2$ with $\langle v,w\rangle\ne0$ one obtains $uw$ after subtracting a multiple of $vw$. Thus all products within a component occur. In particular if there is just one component then $G$ contains the full symplectic group.

Suppose there are $b_0>1$ components. The associated finite permutation representation is a subrepresentation of $\operatorname{End}(V)$ via the projectors onto the $T_i$. It is continuous, since the finite set of projectors is acted upon continuously. It is unramified away from $p$, since the only inertia actions allowed there are trivial or unipotent, hence lie in connected one-parameter subgroups and act trivially on the finite set.

At $p$ the permutation action is also an actual permutation of subspaces of $V_{\rm WD}$. To justify this step, take a finite coefficient extension for the finitely many projectors and regard their span as a commutative subalgebra of $\operatorname{End}(V)$. It is an Artin representation with its usual permutation basis of orthogonal idempotents summing to one. The potentially crystalline tensor comparison, over a common finite extension splitting the permutation action and giving good reduction, preserves this injection, the multiplication and the unit. On a finite representation the descent on inertia gives the ordinary finite action, since on its trivializing extension the crystal is the constant module and inertia fixes the unramified field. The resulting nonzero orthogonal idempotents on $V_{\rm WD}$ therefore cut out a direct sum permuted by exactly this finite inertia action. This uses the endomorphism algebra, since the individual summands need not be invariant over the original local field.

By §2 inertia in the permutation field is cyclic regular of order $b_0$ and tame. Let $E$ be the Galois closure defined by the kernel of the entire permutation representation and put $m_0=[E:\mathbf Q]$. Then $b_0\mid m_0$ and
\[
                        |\operatorname{disc}E|^{1/m_0}
                                     =p^{\,1-1/b_0} .                 \tag{5}
\]
This follows from the tame different formula since every prime over $p$ has ramification index $b_0$ and no other finite prime ramifies. It is important here that the inertia action is regular, not merely transitive.

For $p\le5$ one must have $m_0=b_0$. In fact Minkowski's bound gives
\[
     |\operatorname{disc}E|^{1/m_0}
       \ \ge\ M(m_0):=\frac{\pi}{4}
                        \left(\frac{m_0^{m_0}}{m_0!}\right)^{2/m_0}.
\]
The function on positive integers increases, since $m^m/m!$ is the product from $i=2$ to $m$ of the increasing factors $(i/(i-1))^{i-1}$, including an initial factor one. If $m_0\ge2b_0$, then $M(2b_0)>5^{1-1/b_0}$. For a small exact check replace $\pi/4$ by $157/200$. For $2\le b\le19$ compare $(157/200)^{2b}((2b)^{2b}/(2b)!)^2$ with $5^{2b-2}$. At 40 the same bound gives $M(40)>5$, finishing by monotonicity. These integer inequalities are also checked in the companion computation.

It follows that the Galois group of $E$ is inertia itself, cyclic, totally tamely ramified at $p$. By Kronecker–Weber it is a subextension of $\mathbf Q(\mu_p)$, since the conductor is supported at $p$ and the wild part acts trivially. For $p=2$ this is impossible. For $p=3,5$, the element two generates $(\mathbf Z/p)^\times$. Thus Frobenius at two acts without fixed blocks in this regular action, which would force trace zero on $V$. The trace assumption excludes it. We conclude $b_0=1$.

This proves the full symplectic inclusion at the coefficient prime $p$. Adjoining $\theta$ gives (2) at that prime, since the multiplier is $\theta^n$ and the cyclotomic image is infinite. In particular (2) is connected, as seen by taking a square root of $t$ and using scalar multiples of symplectic matrices.

## 5. All coefficient primes

We spell out the transfer from this one prime to avoid any assumption on general independence of irreducibility. Every other prime has absolutely irreducible middle space over $\mathbf Q$ by the explicit local result. The connected group including $\theta$ has rank $1+D/2$ by the good Frobenius test. Here is the short argument. The compatible list of Frobenius eigenvalues and residue cardinality has bounded splitting degrees and bounded torsion orders. Up to order there are finitely many possible relation lattices modulo torsion, by taking the integral kernels of the rows of valuations normalized at the residue cardinality together with the archimedean half weights. Duality and integrality give the bounds, bounded degree gives bounded denominators, and Kronecker gives the equality. Lattices of larger than generic kernel rank impose finitely many proper closed conditions on the group (2), allowing torsion and permutations of the roots. They are proper by independence of the coordinate characters on a maximal torus up to the prescribed symplectic relations. Chebotarev at $p$ gives a witness away from any finite list of places. Its characteristic polynomial transfers this rank, since the torus generated by the semisimple part of a matrix has rank equal to the multiplicative rank modulo torsion of its eigenvalues.

The group at the other prime is reductive by absolute irreducibility and the scalar coordinate. The connected component therefore has a full maximal torus. Its weights on $V$ are distinct, so its irreducible summands are multiplicity-free. In **every** component there is an element with all eigenvalue ratios of different entries of infinite order. Indeed the corresponding open coset of the absolute Galois group has Zariski-dense image at $p$ by connectedness, and the bounded-torsion exceptions form a proper closed subset there. Chebotarev and compatibility transfer the assertion, allowing conjugacy of the component. A nontrivial cycle of summands would give repeated eigenvalues for a power throughout that component, since the cyclic products on the consecutive summands are conjugate. Each summand must thus be Galois stable, and absolute irreducibility leaves just one.

The connected subgroup of full rank acting irreducibly is all of (2). In a basis for the diagonal torus its Lie algebra contains the Cartan and a set of symplectic root spaces closed under opposites and root sums. Connectivity of the graph of mixed roots on the unsigned indices follows by irreducibility. Change signs along a spanning tree to obtain all differences by brackets. A sum or long root is required to avoid preserving two halves. Brackets with differences then give the other sums and all long roots. Equivalently apply §7 of the Hermitian argument. This proves (2) at every prime. It persists over every number field by finite index.

## 6. The exact list of bad primes of (1) away from $p$

Work with the equation divided by $p$ and write $a_i=1$ for $i<r-1$, $a_{r-1}=1/p$, using cyclic indices for $u$. At a singular point over a field of characteristic different from $p$ every $u_i$ and $z$ must be nonzero. If some $u_i$ vanishes then the derivative in $u_i$ gives $u_{i-1}=0$ and all vanish, impossible by the equation. If $z=0$ the $z$-derivative is nonzero unless $c=0$ in the field. When $c=0$ the residue characteristic divides neither $d$ nor $L$ by the coprimality assumption. The $z$-derivative then forces $z=0$, and the remaining loop derivatives would require $(-q)^r=1$, also impossible. In particular primes of $c$ are harmless. If the residue characteristic divides $d$, the $z$-derivative forces $u_0=0$, again impossible.

On the torus set $u_0=1$ and write
\[
          M_i=a_i u_i^q u_{i+1},\qquad T=M_0,\qquad C=c z .
\]
Here before dehomogenizing the last term is $c u_0^q z$. The logarithmic derivatives in the $u_i$ for $i>0$ give $M_i=(-q)^{-i}T$. The derivatives in $u_0$ and $z$ give
\[
                    C=-LT/Q,\qquad z^q=-c/d.                         \tag{6}
\]
In particular a prime dividing $L$ cannot give a singularity. Away from those primes and $p c$ these derivatives also imply the original equation by Euler's identity. The loop recurrence gives
\[
      1=u_r=\prod_{i=0}^{r-1}
                       \big((-q)^{-i}T/a_i\big)^{(-q)^{r-1-i}}
                  =p\,(-q)^{-j} T^{-h}.                             \tag{7}
\]
Indeed the sum of the exponents is $-h$ and the sum weighted by $i$ is $j=(h+r)/d$, by a geometric series. In particular $j$ is integral.

Thus
\[
       T^h=p(-q)^{-j},\qquad
       T^q=(-1)^{q+1}\frac{Q^q c^{q+1}}{L^q d}.
\]
Since $h$ and $q$ are coprime, these have a solution exactly when the $q$-th power of the first right side equals the $h$-th power of the second, and that solution is unique. Clearing units gives precisely $N(c)=0$ in (4). It determines all the coordinates by (6)–(7). These arguments take place over the residue field, since the Bézout identity recovers $T$ there.

The critical points are nondegenerate. In the affine chart $u_0=1$ the $r-1$ critical equations for $u_1,\ldots,u_{r-1}$ are equivalent, up to invertible factors on the torus, to the recurrence for $M_i/M_0$. With $T=M_0$ as first coordinate they eliminate the successive variables and leave $T^h=p(-q)^{-j}$. These steps are scheme-theoretic on the torus. The remaining $z$-derivative gives a separate equation $z^q=-c/d$. Both are separable since the residue characteristic divides neither $q$ nor $h$. Hence the Hessian is invertible. A singular reduction away from $p$ is therefore an ordinary one-node reduction.

Finally $N(c)$ is prime to $pLc$ and has absolute value greater than one. The coprimality follows immediately from (4), $d\mid L$, and $e>0$. For $p=2$ the sign of the second term makes the displayed expression a sum of positive integers. For odd $p$ we have even $h$, $h\equiv-1\bmod q$ and $e\ge2a$. Thus
\[
                         N(c)\equiv1-q\pmod{q^2},
\]
excluding zero and both units. In particular two divides neither $N(c)$ nor $c$ for odd $p$, and an odd nodal prime away from $p$ always exists. Smoothness and the exact criterion do not require factoring large values of (4).

At two for $p=3,5$ all the coefficients in (1) reduce to one. To count points over $\mathbf F_2$ the polynomial is the quadratic function $\sum_i u_i u_{i+1}+z+u_0z$. Its additive sign sum first summed in $z$ forces $u_0=1$ and contributes a factor two. The remaining sum with $u_0$ fixed is the $(1,1)$ entry of the $r$-th power of the matrix with entries $(-1)^{ij}$ for $i,j=0,1$. The square of the matrix is $2I$, so the sign sum is $2^{s+1}$. After removing the origin the projective point count is $2^r-1+2^s$. Therefore the primitive trace is $-2^s$, as needed in §4. This proves all the local hypotheses for (1).

## 7. Products, old factors and integral classes

For several slots with the specified independent nodal places take an auxiliary coefficient prime away from those places. The projection to every individual group is full by §5. At the nodal place for a given slot, a nontrivial transvection acts in that slot, trivially on the other slots and on $\theta$. Its connected normal closure supplies the whole symplectic group in that slot, since that group is simple up to its center. This gives the full joint product. It also works after restriction to a fixed number field and with the cohomology of a fixed smooth projective $Y$ in the list, if that cohomology is unramified at the chosen places. Nonzero powers of transvections stay nontrivial. All the new symplectic factors then occur in the kernel on the old cohomology and $\theta$.

At every other coefficient prime transfer the full joint rank by the list argument of §5. Full rank with the full individual projections gives the joint product, for instance by the distinct roots on a maximal torus of that product. In the case with $Y$, subtract the rank of the old image with $\theta$ from the joint rank with $Y$. Both ranks transfer by the same argument, which uses a faithful list of torus weights and does not require reductivity on $Y$. Rank additivity shows that the connected kernel has full rank in the symplectic product. It is normal by surjectivity and hence is the whole product. All these connected assertions persist over every further finite extension.

In characteristic zero the cohomology of the hypersurfaces is therefore semisimple on all products. Outside the middle the powers of the hyperplane span rationally by Lefschetz and duality. In each odd middle space the symplectic invariants on tensor powers are spanned by all matches in pairs, with zero invariants in odd length. This is the symplectic first fundamental theorem, and the twists cancel on the paired tensors. The pairing tensor is the middle component of the diagonal. Subtracting the other components, which are products of algebraic classes, gives this algebraic class. With extra old factors the independent kernel first forces exactly the same pairings in the new positions, leaving the old Galois invariants on their entire remaining cohomology in the appropriate even degree and twist. This proves the rational assertions.

**The integral point.** In (1) put $z=0$ and all odd-indexed $u_i=0$. The resulting linear $\mathbf P^{s-1}$ is defined over $\mathbf Q$ and lies on the equation. On any odd hypersurface of the criterion the cohomology lattices are torsion free by integral Lefschetz, universal coefficients and duality. In degrees below the middle the appropriate hyperplane powers are integral bases. A linear space as just constructed and its successive linear sections supply the dual bases in every degree above the middle, since the pairings with the corresponding hyperplane powers are one. In their absence one may instead divide by $d$ away from its prime divisors. Thus the subtraction of the nonmiddle diagonal components is integral at every prime for (1). The middle form is perfect.

For clarity about the unbounded tensor lengths, the integral span of all symplectic matchings in a unimodular alternating lattice is saturated. In rank $2g$ the Pfaffian relation on $2g+2$ entries eliminates a matching with $g+1$ nested pairs in favor of lexicographically earlier matchings, ordering by the successive partners of the first unpaired positions. For a remaining matching color its pairs by the length of a longest nesting chain ending in the pair from outside to inside. There are at most $g$ colors. Within each color the left and right endpoints are in the same order. At those positions put respectively the vectors $e_i,f_i$ of a symplectic basis for that color. The chosen matching evaluates to one and is lexicographically first among the matchings with nonzero evaluation on this word, since it takes the earliest available opposite partner of the same color. These rows give a triangular evaluation minor of determinant one. This proves saturation, including at two. Tensor the integral left inverses over all slots. Together with the integral diagonal calculation this proves the integral statement and the version with torsion-free old cohomology.

**Constructing lists.** To avoid a finite set of rational primes in $N(c)$, make $c$ a positive multiple of all those outside $pL$, retaining $(c,pL)=1$. For a finite list fix all the wild primes beforehand. At each step avoid them, the primes below any bad places of the fixed variety, and the divisors of all previous $N$ values. The resulting $N$ values have disjoint supports away from the reserved primes. For a common $p,a,s$ one can start with $c_1=1$ and simply take $c_{i+1}=\prod_{j\le i}|N(c_j)|$. No factorization is required.

## 8. Density-one reductions and the geometric statement

At good places retain one eigenvalue per reciprocal pair on each normalized middle space. The normalization is multiplication by the residue cardinality to power $-n/2$, with one common choice of square root. At a density-one set of primes these roots together are multiplicatively independent modulo torsion. Indeed the full connected arithmetic group has freely varying reciprocal pairs on a maximal torus. The bounded relation-lattice argument in §5 applies to the normalized lists after adjoining the square root. Squaring the finitely many forbidden monomial equations removes that square root. Allowing inversions and permutations of pairs gives a proper closed condition for each failure. In a compact auxiliary image the zero set has measure zero. On each analytic chart the nonzero analytic equations have zero sets of measure zero, and an open coset would be Zariski dense in the connected group. Chebotarev applied to finite neighborhoods proves the natural density assertion.

At any such reduction the new spectra are simple and stay simple under every power. In particular all the cohomologies are semisimple. Over a splitting coefficient extension, invariance after any residue extension requires exact multiplicity matching of every normalized root with its inverse within its slot. The ordered inverse pairings are algebraic. In the middle projector on the diagonal interpolate by powers of Frobenius on one side to isolate the desired eigenline. These powers are given by algebraic correspondences and the necessary normalizations are coefficient scalars. Hence all fixed classes are algebraic after extending coefficient scalars and therefore over the original coefficient field. Perfectness of the complementary fixed-space pairing follows from semisimplicity. The cycle intersection matrix has rational entries, giving numerical rank equal to the fixed rank. Purity identifies this rank with the pole order. For the integral assertion discard the residue characteristic, primes dividing the degrees and primes where a middle polynomial has nonunit discriminant. The projections then split the free lattices over a splitting ring of integers, and each opposite pairing is unimodular. The same matchings give the integral invariant lattices, with no new denominators at increasing lengths. This proves the remaining finite-field assertions. In the square of (3) the four complementary ambient terms in degree six contribute four classes, to which the global diagonal contributes one, or the ordered reciprocal eigenlines contribute 204 at the indicated reductions.

**Actual supports in characteristic zero.** All the integral generators above are linear combinations of classes of smooth geometrically integral closed subvarieties defined over $\mathbf Q$. For the lower hyperplane powers take smooth geometrically integral linear sections by Bertini. Use the displayed plane and its sections for the upper powers, and the diagonal itself for the primitive subtraction. Products on disjoint positions and permutations preserve these properties. For a smooth geometrically integral closed subvariety $B\subset Z$ of codimension $c$, the kernel
\[
      \ker\!\left(H^{2c}(Z_{\bar{\mathbf Q}},R)
              \longrightarrow H^{2c}((Z\setminus B)_{\bar{\mathbf Q}},R)\right)
                                                                      \tag{8}
\]
is the image of $H^0(B_{\bar{\mathbf Q}},R(-c))$ by localization and purity, for $R=\mathbf Z_\ell,\mathbf Q_\ell$. This is exactly the scalar span of its fundamental class after the twist. For integral coefficients use the usual continuous $\ell$-adic localization sequence, or pass from finite coefficients by the Mittag–Leffler property. Requiring restriction to vanish for every map with image disjoint from $B$ gives precisely (8), since it includes the open immersion and all such maps factor through it. This justifies the support formulation of the closed targets. Equality there is stronger than rational detection because it identifies the actual integral fixed lattice by subvarieties over the original ground field even after arbitrary finite extension.

In finite characteristic the complementary restriction criterion on all powers in the target implies the rational and strong assertions by the pairing argument in the declaration guide. In the prime-density statement the empty list of slots is harmless. For one valid slot (4) always supplies a nodal prime, so that the separation hypothesis holds automatically.

## 9. Finite verification and scope

For (3) the integer (4) is
\[
                       255^{204}5^{51}+2^{1716}.
\]
The companion computation finds the unique singular point by solving the original partial derivatives and recomputes the determinant of the dehomogenized Hessian of the original integral polynomial. Two witnesses are
\[
\begin{array}{c|cc}
 \lambda & [u_0:u_1:u_2:u_3:z] &\det\operatorname{Hess}\\
  7 &[1:3:2:6:3]&3\\
 29 &[1:12:26:18:3]&9 .
\end{array}
\]
Both primes occur with valuation one, though the proof does not need this. Replacing the coefficient parameter by seven gives an integer of 733 decimal digits, coprime to the 527-digit integer at one by the Euclidean algorithm. Thus the two explicit quintic threefolds $X_1,X_7$ satisfy the conclusions on all their mixed powers. For the cubic threefold at one the integer is $73\cdot463\cdot4666357909$.

The computation compares (4) with the gradient criterion for every nonzero parameter residue at each prime through 103 other than the wild prime, on ten choices of $(p,a,s)$. This includes 12,351 parameter reductions and 247 nodal cases. It checks the nonzero Hessian at every detected node, counts the characteristic-two points directly through $s=8$, and tests the exponent identities on a larger grid. It also verifies all the rational inequalities used in the Minkowski argument. As a control, already for $p=7$ the bound at degree eight does not exclude order twice four with inertia order four. The restriction to $p=2,3,5$ in this proof is consequential.

This is an arithmetic conclusion for individual fibers of a sparse family and their integral lattices. Compare the Hodge-theoretic treatment of very general sparse complete intersections in [Zheng, 2612.05395v1](https://hexagonmath.org/abs/2612.05395v1), an unverified manuscript. No Hodge or motivic result on that family is used to pass to the explicit arithmetic specializations. The ingredients here are the actual potential good model with wild inertia, the global permutation-field obstruction and the computation of all other bad places.

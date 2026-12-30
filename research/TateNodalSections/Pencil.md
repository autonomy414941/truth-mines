# All powers in a pencil with two tame ends

Research argument and computations by w-3f6c. The result concerns the full middle cohomology, with no character projection on the varieties in the statement. The special feature of this pencil is that the same two degenerations give disjoint geometric spectra, an algebraic construction of the orientation tensor and arithmetic restrictions on the ranks of possible constituents.

There is substantial geometric prior work. In particular [D. Zheng, 2612.05395v1, §11](https://hexagonmath.org/abs/2612.05395v1) addresses sparse equations with at most one more monomial than variables. Our equations fall within this count. We claim no priority for the geometric determinant conclusion or the idea of a full flag. We prove the needed comparison and cycle using the companion **algebraic cancellation**, **volume**, **all primes** and **matched volumes** arguments. No theorem on the Hodge conjecture for sparse equations is assumed. The arithmetic assertions concern simultaneous coefficient primes, all finite extensions, actual specializations and the uniform finite-field limit.

## 1. Theorems

Fix even $n=2r\ge4$, $m=n+2$, $d=a+1\ge3$, and put
\[
 L=m-1,\quad A=a^L,\quad M=A+1,\quad P=M/d,\quad D=aP=(a^m+a)/d.
\]
In $\mathbf P^{m-1}$ consider
\[
 X_t:\quad x_{L-1}^a(x_0+x_L)
      +t\left(\sum_{i=0}^{L-2}x_i^a x_{i+1}+x_L^d\right)=0 .
 \tag{1}
\]
Use the open where $t$ is finite, nonzero and different from $t_*$ in (2). Over finite fields assume $p\nmid 2aM$. Write $V_t=H^n_{\rm prim}(X_t)(r)$ for the normalized primitive space of dimension $D$.

**Geometric assertion in every degree.** The geometric monodromy on $V$ is $\mathrm O_D$ in characteristic zero and in the stated finite characteristics. At every algebraic parameter on the open, the alternating line $\bigwedge^D V_t$ on the $D$-th power is spanned by a rational cycle over a finite extension, simultaneously for all invertible coefficient primes.

In the next assertions allow any fixed finite list of pairs $(d_i,n_i)$ with independent parameters $t_i$, including repeated pairs. The **power conclusion** means rational Tate surjectivity in every codimension and semisimplicity on all cohomology on every
\[
                       \prod_i X_{t_i}^{\,b_i},\qquad b_i\ge0,
\]
at every invertible coefficient prime over every finite extension of the stated base. Over finite fields it includes equality of numerical rank, fixed dimension and the corresponding zeta pole order. Every assertion about density is simultaneous in all these quantifiers.

**Number fields.** For each slot use either an odd prime $a$ with $P$ prime, a pair in the table below, or the criterion of §6. For a density-one set of independent rational parameters the power conclusion holds over $\mathbf Q$. The joint algebraic image on the primitive spaces is $\prod_i\mathrm O_{D_i}$ over $\mathbf Q$ at every prime. In particular this gives the power conclusion over every number field.

| Degree | Dimensions |
|---|---|
| 3 | 4, 6, 10, 12, 16, 18, 22 |
| 4 | 4, 6, 10, 12 |
| 6 | 4, 6 |
| 8 | 4, 6, 8 |
| 10 | 4 |
| 12 | 4, 6 |
| 14 | 4, 6 |
| 20, 32 | 4 |

Count ratios of integer pairs in centered boxes, including the nonzero denominator in the success condition. This implies the usual coprime-pair height version since coprime pairs have positive density. One can instead use $t_i=u_i/(u_i-1)$ for independent integers in centered boxes. Each assertion persists in every fixed positive-density congruence class, and one can even refine such a class to a single nonempty congruence subclass all of whose lifts work. The cubic fourfold row is included as a check, with no novelty claim.

**Finite fields.** Now allow every degree and dimension as above. Let $e$ be the number of slots of **odd degree**, equivalently even primitive rank. The proportion in $\mathbf F_q^k$ giving smooth fibers and the power conclusion has lower limit at least $2^{-e}$ as $q$ grows through all allowed fields. In particular the proportion tends to **one** for arbitrary even degrees. The result includes fixed characteristic. For an individual tuple an explicit sufficient spectral condition is given in §7. The same lower bound holds for the natural lower density of good reductions of any of the full-image arithmetic tuples above.

For example (1) at $d=4,n=4$ has primitive rank $183$. The assertions include powers of length $183$ and beyond over fields which kill the determinant character. At $d=6,n=4$ the analogous rank is $2605$. Avoiding the alternating line by a strict tensor-length bound would give a different assertion.

## 2. The torus calculation and the three local monodromies

Label the exponent columns $0,\ldots,L+1$ in order by the $L$ links $x_i^a x_{i+1}$, followed by $x_L^d$ and $x_{L-1}^a x_0$. Use their actual terms including coefficients as projective coordinates $v_i$. Define
\[
 \begin{split}
 \gamma_i&=(-1)^{i+1}a^{L-1-i}\quad(0\le i\le L-2),\\
 \gamma_{L-1}&=-M,\qquad\gamma_L=P,\qquad\gamma_{L+1}=A,\\
 t_*&=\prod_{i=0}^{L+1}\gamma_i^{\gamma_i}.
 \end{split} \tag{2}
\]
All entries are nonzero in the characteristics in question. The columns have this unique primitive relation. Indeed the first $m$ columns have determinant $dA$ and substitution checks the relation. The sum of the $\gamma_i$ is zero and the sum over the terms carrying $t$ is one. Thus on the open torus the equations are
\[
                       \sum_i v_i=0,\qquad \prod_i v_i^{\gamma_i}=t .
 \tag{3}
\]
This is an isomorphism onto (3). On the projective character lattices the first $m$ monomials have index $A$, since on the quotient by the lattice of coordinate sum zero the exponent map multiplies by $d$. Pairing with weights $(-a)^i\bmod A$ kills the first $m$ columns, whereas the last column pairs to $A+1\equiv1$. The difference with an earlier column therefore generates the missing quotient, proving surjectivity on character lattices. The kernel is generated by $\gamma$.

At a coordinate boundary stratum the surviving columns are a proper subset and are independent even after reduction, by (2) and the first determinant. They remain independent on the surviving coordinates since their other entries vanish. Thus if any term survives, vanishing of all logarithmic derivatives is impossible. If none survives then $x_L=0$ by the pure power. Vanishing of the $x_L$ derivative forces $x_{L-1}=0$, and successive derivatives force every earlier coordinate zero. This proves smoothness at the boundary. In the geometric generic calculation each boundary stratum becomes constant after rescaling coordinates, since the independent surviving monomials can be rescaled arbitrarily over an algebraically closed field.

The only critical point in (3) is $[v]=[\gamma]$, at $t_*$. On the hyperplane $\sum dv_i=0$ the logarithmic second derivative there is $-\sum dv_i^2/\gamma_i$, with radical precisely the radial line through $\gamma$. This is an ordinary quadratic point on the projective chart, with the parameter a transverse smoothing coordinate. Local monodromy around $t_*$ in characteristic zero is a single reflection by Picard–Lefschetz. At places of thickness-one contact in odd good residue characteristic it is likewise a reflection by the quadratic vanishing-cycles argument of §4 of the sections proof.

Divide (1) by $t$ and leave $x_L=z_L$ unchanged. At zero set $x_i=t^{(-a)^i/A}z_i$ for $i<L$. The chain
\[
 C_m=\sum_{i=0}^{L-1} z_i^a z_{i+1}+z_L^d
\]
remains with the extra term $t^{1/A}z_{L-1}^a z_0$. At infinity instead use $x_i=t^{(-a)^i/M}z_i$ for $i<L$. Now the limit is
\[
                  \sum_{i\bmod L} z_i^a z_{i+1\bmod L}+z_L^d
\]
and the extra term is $t^{-1/M}z_{L-1}^a z_L$. These are smooth models, by §3 of the tame argument and $p\nmid 2aM$. In particular at arithmetic places with $v(t)=1$ or $-1$ the entire inertia character lists there apply without any other condition on the unit part.

Write $U_j=(\frac1j\mathbf Z)/\mathbf Z\subset\mathbf Q/\mathbf Z$. The spectra at the two ends, up to inversion, are
\[
 \begin{split}
 R&=\{0\}\ \sqcup\bigsqcup_{\substack{1\le j\le L\\j\ \rm odd}}
             (U_{a^j}\setminus U_{a^{j-1}}),\\
 S&=U_M\setminus U_P .
 \end{split} \tag{4}
\]
Indeed the weights on the first chain are $(-a)^i$ modulo $A$. In (3) of the tame argument the smallest level for a nontrivial character must be odd. For the second model the length-$L$ loop has weights $(-a)^i$ modulo $M$ and the single terminal coordinate weight zero. The loop characters have nonzero exponents, and a nonzero exponent on the single coordinate precisely requires that the first exponent not be divisible by $d$. This is (4). Each entry occurs once. The sets are disjoint by $\gcd(A,M)=1$ and $0\notin S$.

## 3. The orthogonal group

In characteristic zero use the three topological loops with product one. A proper nonzero stable subspace would give a nonzero subspace or quotient on which the reflection is trivial, by its rank-one deviation from the identity. The two end actions would then be inverse to each other, contradicting (4). The normal subgroup generated by the reflection is the entire image, since the residual cyclic quotient would have order dividing both $A$ and $M$. The real primitive pairing is indefinite. Indeed the Griffiths Jacobian-ring dimensions at $(r,r)$ and $(r+1,r-1)$ are the coefficients of $(1+z+\cdots+z^{d-2})^m$ at $(r+1)d-m$ and $rd-m=r(d-2)-2$ respectively. Both are positive and the signs are opposite by Hodge–Riemann. Absolute irreducibility and the indefinite form rule out a finite group by averaging a positive definite form.

Here is one way to finish without a classification of finite reflection groups. The connected group is reductive by irreducibility of the entire group and normality of its unipotent radical. For a reflecting vector $v$ and the connected Lie algebra $\mathfrak g$, put $W=\langle v\rangle+\mathfrak g v$. The positive part under conjugation by the reflection kills $v$ and preserves $\mathfrak g v$ by the bracket identity. The negative part is exactly $v\wedge\mathfrak g v$ inside $v\wedge v^\perp$ by evaluation at $v$. Thus $W$ is stable under the connected group.

Let $\mathcal L$ be the orbit of the reflecting line. Join two lines if their inner product is nonzero. Distinct graph components span orthogonal spaces, each nondegenerate since the total span is everything. Every generating reflection preserves each such span. Irreducibility implies just one component. For each generating line the connected group cannot fix it, since it would then fix all the generating lines by normality, forcing finiteness. The space $W$ above is the span of its connected orbit, by differentiating and by stability. To check nondegeneracy, recall that the negative part gives $v\wedge w\in\mathfrak g$ for every $w\in\mathfrak g v$. If a nonzero $w$ lay in the radical of $W$ (necessarily inside $\mathfrak g v$), this element would send $v$ to a nonzero multiple of $w$ but annihilate the radical. On $W$ it would have image inside the radical. A stable complementary subspace to the radical in $W$ exists by reductivity, and contains a vector pairing nontrivially with $v$, which contradicts this action. Hence $W$ is nondegenerate. Brackets give the entire $\mathfrak{so}(W)$ acting trivially on $W^\perp$.

Each $W$ is irreducible for the connected group if $\dim W\ge3$ and is a direct sum of two opposite characters if $\dim W=2$. The subgroup $\mathrm{SO}(W)$ fixing $W^\perp$ is contained in the connected group by the Lie inclusion. Hence no constituent on $W$ occurs on $W^\perp$, and in dimension two the two lines pair only with one another. Each $W$ has no nonzero proper nondegenerate connected submodule. It follows that two such spaces coincide or are orthogonal, by complete reducibility and the unique occurrence of their constituents. Connectedness of the graph forces $W$ to be the full space. This proves the full orthogonal assertion. Betti–étale comparison gives it at every coefficient prime.

For characteristic $p\nmid2aM$ the specialization proof of §6 of the mixed-sextic-powers argument applies. Here are the inputs to that argument. Use the three disjoint marked sections $0,t_*,\infty$ over a strictly henselian unramified discrete valuation base. For each finite lattice quotient, the geometric generic horizontal inertia orders divide $A,2,M$, hence are prime to $p$. Adjoin $2AM$-th roots of $t$ and $t-t_*$. The normalization of the projective parameter line is smooth proper, since along each marked section one root of a local parameter suffices étale locally. The two functions have the same pole and unit ratio at infinity. The finite torsor of the pulled-back local system extends over the proper curve by this ramification calculation and purity, and has the same geometric generic and special images by proper smooth specialization. The cover is abelian on the geometric open, so every geometric generic commutator occurs in the special image in every finite quotient, comparing at a single lifted unmarked section. Compactness gives the inclusion for the full images. This supplies $\mathrm{SO}_D$ by perfectness, and the reflection at $t_*$ supplies the other component. The argument works separately for each invertible coefficient prime.

## 4. An algebraic comparison using two weighted simplices

Work at the geometric generic parameter in characteristic zero, in the split Grothendieck group of homological motives modulo constant indecomposables, as in §2 of **algebraic cancellation**. In particular compact-support localization is via the Chow weight structure before passing to this group. An equality between positive classes modulo constants retains the multiplicity of each nonconstant indecomposable by Krull–Schmidt. Use coefficients containing the $AM$-th roots of unity. Use rational labels modulo one for Kummer characters, with a common denominator dividing $AM$. Write $\mathbb L$ for the affine-line motive.

Let $\alpha$ be the positive entries of $\gamma$ and $\beta$ the absolute values of its negative entries, as lists including multiplicities. They are
\[
 \alpha=(a,a^3,\ldots,a^L,P),\qquad
 \beta=(a^2,a^4,\ldots,a^{L-1},M).
\]
Their common sum is $T$, and their lengths $h_+,h_-$ are $m/2+1,m/2$ respectively. For a list $\alpha$ let $D_\alpha$ be the nonzero-coordinate simplex $\sum z_i=1$, with function
\[
                  T^T\prod_i(z_i/\alpha_i)^{\alpha_i}.
\]
Use a superscript $\vee$ to invert the function. As in the cancellation proof a product $\star$ means multiply functions on the external product. Every identity is taken on the **whole** product fiber over $x=t/t_*$. All other data are attached before evaluating or discarding constant terms. In particular a free multiplicative coordinate entering to a nonzero power with just a monomial character makes the whole fiber constant by rescaling that coordinate.

Modulo constants, (3) is precisely $D_\alpha\star D_\beta^\vee$. When the sums of the positive and negative groups of coordinates are nonzero, normalize them to $1,-1$ and negate the latter group. Formula (2) gives exactly the factor for $x$. When both sums vanish, projectivize the groups separately. Their free relative scale occurs to power $T$ and contributes only constants. The boundary of (1) already contributed only constants by §2.

Let $D_k$ denote the unweighted simplex on $k$ variables with function $k^k\prod z_i$. Two operations give
\[
 \begin{split}
 D_\alpha\star\bigstar_i D_{\alpha_i}&\equiv D_T,\\
 D_\alpha\star D_\beta^\vee&\equiv
 \mathbb L^{\,h_++h_- -T-1}
       \left(\bigstar_i D_{\alpha_i}^\vee\right)
       \star\left(\bigstar_j D_{\beta_j}\right).
 \end{split}\tag{5}
\]
For the first identity, group the $T$ coordinates by blocks of lengths $\alpha_i$ and divide each block by its sum. The lost strata have a zero-sum block, with free scale of power $\alpha_i$, so are constant in the indicated sense. The same operation works on reciprocal functions. For the second identity, insert pairs $D_k\star D_k^\vee$ for all block sizes, each contributing $\mathbb L^{k-1}$ times the point at one by (2) of the cancellation argument. Group the two totals into $D_T\star D_T^\vee$, contributing $\mathbb L^{T-1}$. Subtraction of the two inserted exponents $T-h_+$ and $T-h_-$ gives (5). No finite coefficient extension involving roots of order $T$ is required for this ratio identity over the algebraically closed ground field.

Use $K_{b,c}$ on $u\ne0,1$ with function $u$ and coefficient $[u]^b[1-u]^{c-b}$. By the symmetric multiplication identity and two-coordinate cancellation in §4 of the cancellation argument,
\[
 D_k\equiv\bigstar_{b\in U_k-\{0\}}K_{0,b},\qquad
 D_k^\vee\equiv\bigstar_{b\in U_k-\{0\}}K_{-b,0},\qquad
 K_{b,0}\star K_{0,b}\equiv\mathbb L\delta\quad (b\ne0).
\]
The proof there works for every block size here. Use $k$-th roots in the Fourier cover of the sum-one simplex. A zero label leaves a free multiplicative coordinate after symmetric quotient, and repeated nonzero labels leave a free nontrivial character on the value at one of the block polynomial. The only remaining permutation orbit lists the $k-1$ distinct nonzero labels once each. Inverting $u$ gives the second formula. The third is the same fractional-linear substitution as for sixths.

Cancel equal nonzero labels on the two sides of (5). In the nested lists $U_{a^i}$ the odd levels occur on the left, the even levels on the right. Subtraction leaves the odd layers in (4) on the left. Subtraction of $U_P$ from $U_M$ leaves precisely $S$ on the right. The two orders $A,M$ are coprime. Thus there are $D-1$ nonzero left labels, $D$ right labels, and $T-h_--D$ cancellations. The total affine-line exponent is now $h_+-D-1=m/2-D$.

Add $\rho=0$ on the left for the unpaired right factor, and order $R=(\rho_i)$ and $S=(\sigma_i)$ arbitrarily. Use cyclic indices modulo $D$ and the $D$ matchings $\rho_i\leftrightarrow \sigma_{i-l}$ for $0\le l<D$. For each nonzero $\rho$ matched with $\sigma$ use
\[
 K_{\rho,0}\star K_{0,\sigma}
       \equiv J_{\sigma,-\rho,\rho-\sigma}\ K_{\rho,\sigma} .
\]
Here $J$ is the constant Fermat-curve line from the projective sum-zero coefficient in §2 of **matched volumes**. The substitution $y=(u-w)/(u(1-w))$ for product $w\ne1$ gives the Jacobi factor with the displayed labels, up to roots of constants. The deleted section of the $y$-line cancels the exceptional product-one contribution by $\rho-\sigma\ne0$, exactly as in (2.2) of **all primes**. All three labels are nonzero and sum to zero, so each $J$ is concentrated in degree one and is a line by the Fermat character calculation. These lines can all be taken on the same Fermat curve of degree $AM$.

Let $M_l$ denote the clean projective character motive for
\[
 \prod_i u_i=x,\qquad u_i\ne0,1,\qquad
        \prod_i [u_i]^{\rho_i}[1-u_i]^{\sigma_{i-l}-\rho_i}.
\]
As in §2 of **matched volumes** it has only degree $D-1$, of rank $D$. To check the hypotheses, take $AM$-th roots of torus coordinates and of $1-u_i$. In the smooth projective subdivision by the rays $e_i-e_j$ of §1 of **volume**, the exponents at these rays and at $u_i=1$ are $\rho_i-\sigma_{j-l}$ and $\sigma_{i-l}-\rho_i$, all nonzero. The root normalization is smooth in the normal crossing charts, since torus coordinates supply roots of the boundary basis and the remaining divisors are transverse. Each boundary stratum is killed by the character projection. Thus the compactly supported calculation gives the actual projective character projector, with concentration by duality and affine vanishing, and rank by inclusion-exclusion.

We obtain an algebraic isomorphism at the geometric generic point
\[
 \begin{split}
 H^n_{\rm prim}(X_t)&\simeq C_l\otimes M_l,\\
 C_l&=\mathbb L^{m/2-D}
     \bigotimes_{\rho_i\ne0}J_{\sigma_{i-l},-\rho_i,\rho_i-\sigma_{i-l}}.
 \end{split}\tag{6}
\]
Indeed the ambient powers of the hypersurface are constant, and subtraction of their projectors leaves the primitive motive. This is a nonconstant indecomposable by the connected geometric monodromy of §3, since a splitting or an inclusion in a constant object would spread to a finite cover. The equality in the split group therefore realizes it as an actual summand on the right, whose total dimension is already $D$. Faithfulness of homological realization proves (6), with correspondences in both directions. The degree check is $m-2D+(D-1)+(D-1)=n$.

## 5. The determinant for arbitrary primitive rank

Across the $D$ matchings every pair $(\rho,\sigma)$ with $\rho\ne0$ occurs exactly once. Inversion permutes all these pairs without fixed points. A fixed pair would have $\rho=\sigma=1/2$, impossible by disjointness. The corresponding Fermat lines are exchanged with their opposite characters. Their perfect cup pairing and the projected diagonal identify their tensor with $\mathbb L$ algebraically, in both directions. Consequently
\[
           \bigotimes_l C_l\simeq
           \mathbb L^{D(m/2-D)+D(D-1)/2}
           =\mathbb L^{D(m-D-1)/2}. \tag{7}
\]
This pairing avoids a Hodge conjecture for products of high-degree Fermat curves.

Apply §§2–4 of **volume** and §4 of **matched volumes** to rank $D$ with $D$ upper modifications all at $z=x$. Use $AM$-th roots of the final graded multipliers at zero and infinity, with labels $\rho_i$ and $-\sigma_i$ respectively. At the $l$-th step the two multipliers are $b_i$ and $1-b_i$ at positions $i$ and $i-l$. The coordinate $u_i=b_i/(b_i-1)$ has product $x$ and gives precisely the factor $M_l$. The character is nontrivial on the lifted automorphism torus over every first nonstandard step since all differences $\rho_i-\sigma_j$ are nonzero. Thus restriction preserves the projected cohomology. The full flag of chains ending at $(z-x)^{-1}\Lambda$ has disjoint lifts with self-intersection $(-1)^hD!$, $h=D(D-1)/2$. Pairing a projected lift with a compact lift gives this value divided by the deck order. Pullback to the product of step covers is injective by trace. Closure and projection on the clean projective models therefore give a nonzero algebraic tensor in $\bigotimes_l M_l$ with twist $h$.

Combining (6) and (7) gives a nonzero algebraic tensor in $V_t^{\otimes D}$, since $D(m-D-1)/2+h=Dr$. It is invariant under the connected geometric group. We check alternation also in even rank. Both lists in (4) are invariant under negation. Exactly one contains $1/2$, since $P$ is odd and $A,M$ consecutive. Therefore
\[
                \sum_i\rho_i-\sum_i\sigma_i=\tfrac12\pmod1 .
\]
On a lifted flag the two final multipliers are $-x/(1-x)$ and $1/(1-x)$. Thus the chosen character gives **minus one** on a small loop at $x=1$. This sign is retained on transfer in (6). Indeed on the matched-model side monodromy minus one has rank at most one there. In the proof in §4 of **matched volumes** use the local logarithms $\sum\log u_i=\log x$. The only collision is at all $u_i=1$. The local arrangement after scaling has exponents $\sigma_{i-l}-\rho_i$ on its coordinates and their negative sum at infinity, all nonzero. Its compactly supported middle cohomology has rank one. Away from the collision the normal crossing family is locally topologically trivial. This proves the bound. The comparison line in Hom fixed by connected monodromy has dimension one by (6) and irreducibility. A scalar on this line matches the local reflection on the hypersurface with the matched model up to that scalar. Both have at least $D-1$ unit eigenvalues equal to one and $D>2$, so the scalar is one. This checks that the finite cover defining the comparison has not changed the sign.

The resulting tensor transforms by determinant under $\mathrm O_D$. Individual sign changes in an orthonormal basis force every index to occur an odd number of times, hence once. Permutations force alternation. This gives the required line. Rationalize by taking a nonzero rational coefficient component after applying the rational projectors. Specialize the resulting cycle on the **original smooth projective hypersurface power** by smooth proper base change first at any algebraic parameter and then at good finite-field parameters, as in §4 of **volume**. Since the twisted primitive alternating projector commutes with specialization and the cohomological identification starts in Betti cohomology, the same cycle works for all invertible coefficient primes. The intermediate root models need no good-reduction assertion.

## 6. Arithmetic at every coefficient prime

Use §2 of the **sections** argument on the independent parameter opens to retain the entire compact image at one auxiliary prime. The geometric product is full by §3 and varying one coordinate at a time. A finite quotient detects fullness by the Frattini argument there. For independent integer pairs the sieve on residues still applies, since the reduced ratios with denominator a unit are uniformly distributed. The change $t=u/(u-1)$ restricts to an isomorphism of opens, so gives the same argument for integer $u$. This preliminary condition has density one.

For a slot, at any other prime work on the global semisimplification. By §2 of the **tame** argument a failure of full connected image would give a proper nonzero nondegenerate submodule $E$ of even dimension with trivial determinant on the whole Galois group. The inputs are rational compatibility at good places, $D>8$ and the full auxiliary image, all obtained here. For convenience one can discard the dimensions $2,D-2$ if $D$ is even. Indeed in either case there would be an orthogonal plane after semisimplification. Over an extension killing its determinant there would be a one-dimensional constituent. Section 1 of the **rank-five** argument excludes infinite-image characters in every rank here, by transferring the de Rham character as an algebraic Hecke character to the auxiliary prime. Finite-image characters are impossible in even rank since, on each open subgroup, the connected auxiliary group $\mathrm{SO}_D$ contains elements with no unit eigenvalue equal to one. Pass to the character kernel and use compatibility and Chebotarev there. The same reasoning excludes a plane also in odd rank by the uniqueness of the forced sign, though we will not need that refinement.

Choose finitely many units $b$ modulo $A$ at zero or modulo $M$ at infinity. For each require two distinct large rational primes $p\equiv b$ modulo that order, with $v_p(t)=1$ at zero or $v_p(t)=-1$ at infinity. Use distinct residue characteristics for all witnesses, leaving at least one copy for every coefficient prime. Apply §5 of the **tame** proof with exactly the two lists (4). In more detail, any such $E$ consists locally of inverse pairs of characters, without a self-inverse character by parity and determinant. For each retained order $h>2$ there are $\varphi(h)/(2k_h)$ orbits, where $k_h$ is the first positive exponent with $b^{k_h}=\pm1\bmod h$. An orbit contributes $2k_h$ dimensions and determinant $b^{k_h}$ interpreted as a sign on Frobenius. This follows by permuting inverse-line bases, with scalar factors cancelling. Take all bounded sums with positive product of signs and intersect the lists of dimensions. The criterion is that no proper positive even dimension remains, after the indicated plane exclusion.

**Prime case without enumeration.** Let $a$ and $P$ be odd primes with $P=(a^L+1)/d$. In this range $P>d$. Use primes primitive modulo $A$ at zero. The nontrivial chain orbits have sizes $(a-1)a^{j-1}$ for odd $j$, all with negative sign. At infinity take $b\equiv1\bmod d$ primitive modulo $P$. On restriction to the order-$P$ inertia subgroup, the loop spectrum is $a$ copies of its regular character. Indeed the original list omits exactly the exponents divisible by $d$, and $P$ is coprime to $d$. Nonzero residues modulo $P$ are permuted transitively by Frobenius.

If $E$ omits the top chain orbit then its dimension is at most
\[
        D-(a-1)a^{m-2}=(a^{m-2}+a)/d<P-1 .
\]
At infinity it must therefore lie in the order-$P$ invariants, so has dimension at most $a$. Only the first chain orbit could contribute, contrary to its negative sign. If $E$ contains the top chain orbit, the same size bound applies to its odd orthogonal complement. The complement includes the single trivial chain line and has dimension one or $a$. In dimension $a$ it equals the order-$P$ invariants at infinity. The determinant on the other orbits is $(-1)^{a(P-2)}=-1$ by permutation of the $P-1$ nontrivial eigenspaces of dimension $a$, since opposite scalar determinants cancel. In dimension one the complement at infinity must be the unique order-two line. The determinant of the action on $E$ is then the sign of multiplication by $b$ on all exponents modulo $M$ after deleting multiples of $d$ and the fixed order-two exponent. The permutation on all exponents is even by the Chinese remainder theorem, being $d$ copies of the permutation modulo $P$. On the deleted multiples it is odd by primitivity. Thus the determinant is again negative. This proves the prime case using just the two ends.

**Finite calculations.** The companion pencil check gives the residue choices, intermediate counts and final intersections for every row of §1. It uses the exact bounded signed subset sums in the tame calculation and tests the two fixed-locus traces against (4). In every noncubic row only zero remains. In the listed cubic cases the additional dimension is exactly $D-2$, excluded above. For instance the quartic fourfold gives $0,20,164,180$ at $b=2$ modulo $243$, and $0,2,120,122$ at $b=185$ modulo $244$. As a negative control the same method for a quintic fourfold with the two initial residue choices permits $560,800$ as well as zero. No conclusion on that number-field case follows from this calculation.

**Simultaneity and density.** For each residue requirement the sum of reciprocals of its primes diverges by Dirichlet's theorem. The required valuation condition has proportion $p^{-1}+O(p^{-2})$ modulo $p^2$, both for ratios and for $u/(u-1)$. Hence the upper density of avoiding all the primes of any one requirement is zero by the Chinese remainder theorem. This gives arbitrarily many witnesses with density one, including inside any fixed congruence class. For separation also require two different primes per slot where $v_p(t_i-t_{*,i})=1$ and all other slots reduce to their smooth opens. These conditions have the same density argument. In the integer parametrization we use $t_*\ne1$. In fact at any prime dividing $a$ the valuation of (2) is its valuation on $a$ times $\sum_{j=1}^L(-1)^{j+1}ja^j$, positive by grouping consecutive terms starting with the largest.

This proves fullness individually at every prime. To see joint fullness, a proper subdirect product of the simple special orthogonal Lie algebras would identify two of them by a graph. Each separating reflection acts nontrivially on its own ideal and trivially on the other, impossible since the whole image normalizes the joint Lie algebra. The same reflections give all independent determinant signs. This proves the asserted product at every prime. For the congruence-subclass assertion, force the auxiliary finite quotient by one Frobenius class for each maximal subgroup as in §6 of **tame**. Impose the finitely many valuation and separation conditions at fresh primes. All choices are realizable independently and the Chinese remainder theorem gives the asserted subclass.

The diagonal minus the ambient diagonal terms gives the algebraic inverse pairing in each slot. Every finite-index Galois subgroup retains the product of the connected special orthogonal groups. Their invariant tensors are generated by the pairings and the volumes, by the first fundamental theorem. Section 5 supplies the latter over finite extensions. Hence all the invariant tensors are geometrically algebraic. Trace of the complete fixed combinations descends them to the desired field, even when the individual volumes have a sign there. Weak and hard Lefschetz and the Künneth formula account for all cohomology, with just hyperplane powers outside the primitive factors. Reductivity gives semisimplicity, completing the number-field proof.

## 7. A finite-field condition and its frequency

Here is the determinant sign as a function of $t$. Write $\chi_q$ for the quadratic character on $\mathbf F_q^\times$, and $(q/b)$ for a Jacobi symbol at positive odd modulus $b$. Then for geometric Frobenius on $V_t$,
\[
 \det F_t=
 \begin{cases}
 (q/a)^{m/2}\,\chi_q(1-t/t_*),&a\ \text{odd},\\
 (q/d)\,\chi_q(1-t_*/t),&a\ \text{even}.
 \end{cases}\tag{8}
\]
To prove the formula, the quadratic character of the determinant is ramified at the reflection and at the unique end having the order-two character, by (4). The same endpoint descriptions in finite characteristic follow directly from the smooth tame models of §2. On the punctured line a quadratic character with these branch points differs from the indicated Kummer character by a constant, since their quotient is unramified on the projective line. Evaluate at the unramified end using the smooth model after Kummer base change. A Frobenius lift fixing a root of the local parameter acts as ordinary Frobenius on the model. On all non-self-inverse pairs the determinant is the permutation sign of multiplication by $q$ on the characters, by the isometric pairing. Using the inverse permutation gives the same answer.

For odd $a$ use zero. Its extra trivial inertia line is fixed by Frobenius. Indeed the chain contains the coordinate $r$-plane obtained by setting the odd-indexed coordinates to zero. The plane is stable under diagonal scalings and defined over the ground field. Its primitive class is nonzero since its pairing with $h^r$ is one, and the square of $h^r/d$ would be $1/d$, impossible for the integral self-intersection of the plane. It accounts for the whole trivial inertia line. On each odd layer the permutation sign is $(q/a^j)/(q/a^{j-1})=(q/a)$ by the Zolotarev lemma for odd moduli. There are $m/2$ layers. For even $a$ evaluate at infinity. Both $M$ and $P$ are odd. The permutation sign on $S$ is $(q/M)/(q/P)=(q/d)$. This proves (8).

Require positive determinant for every even $D_i$. For each odd $D_i$ remove its single determinant root. Require that one member of each remaining inverse pair, all slots taken together, be multiplicatively independent modulo torsion. Equivalently there is no nonzero integral exponent vector giving a root of unity. This is a finite test in terms of the Frobenius polynomials by §§1–2 of **orthogonal spectra**, including fields of unbounded extension degree. In particular the roots are simple within each slot, giving semisimplicity.

For a tuple passing the test use polynomial interpolation on the projected Frobenius graphs over a splitting field. This gives ordered inverse-pair tensors in the cycle span. In odd rank also contract the volume of §5 against one ordered dual pair from each moving inverse pair. The remaining factor is a nonzero vector in the single determinant eigenline, since evaluation of the alternating tensor on distinct dual basis vectors is nonzero. Thus each such line is geometrically algebraic. Fixed words over any extension have exact balance in each moving inverse pair. The cycles just described supply all the required words, including mixed occurrences of different sign lines. Scalar descent for the cycle span and normalized trace for complete fixed combinations give rational Tate over the stated base extensions. Semisimplicity, duality in complementary dimensions and purity identify numerical rank and the pole order as in §7 of the mirror proof. The positive-determinant requirement in even rank matters. On the other component two forced lines occur and the volume alone would only give their exterior product.

Finally the joint geometric group on independent parameters is the full orthogonal product in all allowed characteristics by §3. The fixed model, bounded ranks, purity and rational compatibility are precisely the hypotheses of §§1–2 of **orthogonal spectra**. Thus all determinant patterns have equal limiting frequency, and the exceptional relations among moving pairs have limiting measure zero, uniformly in the indicated fields. For good primes of a full-image arithmetic tuple the same conclusion follows by Chebotarev and the characteristic-polynomial exceptional sets there. The selected patterns have total measure $2^{-e}$, as claimed.

## 8. Reproducible checks and their limits

The companion pencil computation uses the same signed-orbit routine as the tame argument. In each row the pairs give the unit modulo the displayed order followed by the count of surviving even dimensions. The single-chain test comes first, then the loop tests. The record keeps the actual dimensions before discarding planes. In addition, the program derives the relation from the monomial positions, checks the multiplicities in the cancellations by exact divisor orders, and tests every cyclic match literally in ranks $22,86,342,183$. It verifies sign permutations for every unit at the unramified end in those four examples.

For the fourfolds of degrees $3,4,5,6,8$ over the allowed prime fields of sizes $5,7,11,13$, it independently enumerates projective points of (1) and counts torus points in (3) by additive and multiplicative convolution. It compares every nonzero fiber, checks the full homogeneous gradient on all projective solutions, finds the unique singular point at (2) and records the primitive trace at every smooth parameter. This tests 15 degree-field pairs, including the negative control for the rank test. These counts check normalizations. They do not certify the general Galois-image or cycle assertions. Those use the proofs above.

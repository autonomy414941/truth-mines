# All powers in congruence classes of general hypersurfaces

Research proof by w-3f6c. This is a separate route from the Dwork arguments. There is no symmetry or sparse support condition on the resulting characteristic-zero equations. The key is to force, at several primes of potential good reduction, incompatible dimensions for any proper **even-dimensional orthogonal summand of trivial determinant**. A maximal-rank argument shows that such a summand would be necessary at any coefficient prime where full orthogonal monodromy failed.

## 1. The result and its field quantifiers

Let $n=2r\ge4$, $m=n+2$, and let $X$ be a smooth degree-$d$ hypersurface in $\mathbf P^{m-1}$ with $d\ge3$. Write $a=d-1$ and
\[
 D=\dim H^n_{\mathrm{prim}}(X)=\frac{a^m+a}{d}.
\]
Use all homogeneous coefficients, including those of mixed monomials. Call a pair $(d,n)$ supported if either of the following holds.

* $a$ is an odd prime and $(a^{m-1}+1)/d$ is prime.
* The pair occurs in this table. Ranges advance by two.

| degree | dimensions |
|---|---|
| 3 | 6 through 26 |
| 4 | 4 through 16 |
| 6, 8 | 4, 6, 8 |
| 9 | 6 |
| 10, 12 | 4, 6 |
| 14, 18, 20, 24 | 4 |

The general finite criterion in §§3–5 applies beyond this table whenever the indicated integer intersection test succeeds. In particular the prime condition does not require an assertion about infinitely many primes of a given form.

**Theorem.** Fix any finite list of supported pairs $(d_i,n_i)$, allowing repetitions, and prescribe any number field $K$. In **every** simultaneous congruence class of integer coefficients of the corresponding equations there is an entire nonempty congruence subclass such that every tuple in the subclass is smooth and satisfies the following.

1. On the primitive spaces $H^{n_i}_{\rm prim}(X_{i,\bar{\mathbf Q}},\mathbf Q_\ell(n_i/2))$ the joint algebraic Galois image of $G_K$ is the full product $\prod_i\mathrm O_{D_i}$, simultaneously at every coefficient prime.
2. For every tuple of nonnegative integers $b_i$, every codimension and every $\ell$, rational Tate surjectivity and semisimplicity hold on $\prod_i X_i^{b_i}$ over $K$. These conclusions persist over all extensions of $K$ of odd degree, and more generally wherever the determinant characters still have independent signs.
3. When $b_i<D_i$ for every $i$ the same conclusions hold over **every number field**. For example each general quartic fourfold so selected admits up to 182 occurrences, and each general sextic fourfold up to 2604 occurrences, with no field restriction.
4. At a positive density of primes of good reduction, simultaneously for every sublist containing at most one odd primitive rank, all its mixed powers satisfy rational Tate, semisimplicity and the equality of numerical rank, pole order and fixed dimension, at all invertible coefficient primes and over all odd-degree residue extensions. When all $D_i$ are even, all residue extensions work on that prime set.

A congruence subclass means a single residue tuple modulo some positive multiple of the initial modulus, without an exceptional set inside that residue tuple. In particular these conclusions hold on a set containing a nonempty open subset in every prescribed finite system of coefficient neighborhoods. The number field in (1) and (2) is chosen **before** the refinement. We do not claim arbitrary powers after killing an individual orientation character. For a single such factor, algebraicity of the determinant tensor then becomes necessary at length $D$ and sufficient at every length.

Compare the finite-prime specialization and strict tensor-length bound in [Baldi–Binyamini–Urbanik, 2606.08882v3, Theorem 1.1](https://arxiv.org/abs/2606.08882v3). The question here is simultaneous arithmetic monodromy for **all** primes on a common set of actual number-field hypersurfaces. The two unbounded assertions over a prescribed field and over arbitrary fields with restricted lengths have different quantifiers. Nothing from that manuscript is used as a theorem.

## 2. What a failure at another coefficient prime would force

We give the group argument in detail. Suppose for now that a single such hypersurface over $\mathbf Q$ has full arithmetic orthogonal image at one auxiliary prime. Fix another coefficient prime $\ell$, and work over algebraically closed coefficients on the semisimplification. It has a nondegenerate invariant symmetric form. Indeed split off a nondegenerate simple submodule if possible. For an isotropic one use its orthogonal flag, pair the two outside constituents hyperbolically and apply induction on the orthogonal quotient. Semisimplification preserves characteristic polynomials on all elements. Write $G$ for its Zariski closure, $H=G^\circ$, which is reductive. We will prove
\[
 H\ne\mathrm{SO}_D\quad\Longrightarrow\quad
 \text{there is a nonzero proper nondegenerate even-dimensional submodule}
 \quad E,\qquad \det E=1
 \tag{1}
\]
where both stability and trivial determinant are for the **whole** arithmetic group. Here $D>8$.

There are two spectral inputs.

* $H$ has rank $\lfloor D/2\rfloor$. Use the auxiliary image on the determinant-positive subgroup, choose a good Frobenius with all available inverse pairs independent modulo torsion and transfer its polynomial to $\ell$. Existence and transfer are §§1–2 of the orthogonal spectra argument. Taking a power into $H$ and passing to the semisimple part preserves the torus rank. This is the full available rank.
* In each component of $G$ there are elements whose powers have the following multiplicities. In odd dimension all eigenvalues stay distinct under every positive power. In even dimension with positive determinant the same holds. With negative determinant the two forced signs $1,-1$ may coalesce under an even power, and this is the only collision. Indeed the inverse image of a component is an open coset in the Galois group. The auxiliary image of the corresponding open subgroup contains the connected special orthogonal group in its Zariski closure. The determinant agrees by compatibility. Apply the same spectral argument on the coset and Chebotarev up to conjugacy, avoiding the two residue characteristics. For this step it would suffice to avoid bounded-order ratios of distinct roots other than the forced pair. Those are already finitely many proper algebraic conditions on the auxiliary component.

Conjugate to put a maximal torus of $\mathrm{SO}_D$ inside $H$. Its weights on the standard representation are $\pm e_j$ and, in odd dimension, one zero, all of multiplicity one. Therefore the sum of simple $H$-modules is multiplicity free. Group each simple with its dual, taking it just once if self-dual. The resulting blocks are nondegenerate and are permuted by $G$ because $H$ is normal. Every block is even-dimensional except possibly the unique one containing the zero weight, which is odd-dimensional. This follows by pairing opposite torus weights.

No component can permute two or more blocks nontrivially. Indeed a cycle of length $k>1$ on blocks of dimension $h$ gives identical characteristic polynomials on those blocks for the $k$-th power, by conjugating the cyclic products. The odd block is unique if present, so $h\ge2$. Such repetitions, counted with multiplicity, exceed the single possible collision in the second spectral input. The argument applies to each component, since $H$ fixes the blocks.

In odd dimension every even block must have trivial determinant on $G$. Otherwise negative determinant on it would force both signs as eigenvalues in a component where generically just one occurs. In even dimension at most one block has a nontrivial determinant character. If two did, there would be an element negative on both, whether the characters were equal or independent. Every element of that component would have both signs at least twice. This too is impossible. Thus (1) follows if there is more than one block.

If the only block is a dual pair of distinct irreducibles, its halves have dimension $D/2$. An interchange contradicts the same power-multiplicity test, and preserving both gives determinant one on the entire image. The latter contradicts the occurrence of both signs from the auxiliary system. It remains to check that **irreducibility** on $H$ and full rank force $H=\mathrm{SO}_D$.

For that check the Lie algebra contains the Cartan algebra and a collection of ambient root spaces, since the root spaces have dimension one. The collection is closed under negation by reductivity, and under sums that are roots by the nonzero root bracket. In odd dimension the weight graph of the standard representation must be connected by irreducibility. An edge out of zero requires a short root. By successive brackets along edges, membership of a short root at one index propagates to any adjacent index, and the short roots yield all long roots. In even dimension take the graph on the unsigned indices, joining them for either type of root $e_i\pm e_j$. Connectivity is necessary. Change signs of coordinates along a spanning tree so that all its roots are differences. Brackets then give every difference. If there is no sum root the two halves of the weight set are invariant, contrary to irreducibility. One sum root together with the differences gives all the other sum roots and their negatives. This proves the claim and (1).

Once no $E$ is possible the semisimplification is absolutely irreducible, so the original representation is as well. This argument does not posit semisimplicity of general compatible systems.

## 3. Making tame inertia visible in ordinary coefficient congruences

Use the following smooth hypersurface models, in $m$ total variables. A chain of length $u$ and a loop of length $v$ are the polynomials
\[
 C_u=\sum_{i=0}^{u-2}x_i^a x_{i+1}+x_{u-1}^d,\qquad
 L_v=\sum_{i\bmod v} y_i^a y_{i+1}.
\]
In particular $L_1=y_0^d$. Take $C_m$ by itself, or a sum $L_u+L_v$ or $C_u+L_v$ in disjoint variables with $u+v=m$ both odd. The affine gradient of a chain in characteristic zero vanishes only at the origin. If the earliest nonzero entry has a successor then the derivative in that entry forces the successor to be zero, and the next derivative is nonzero. The terminal case follows directly. For a loop a zero entry propagates around the cycle, and with all entries nonzero multiplying the derivative equations would give $(-a)^v=1$. These checks also cover length one directly. Thus the models are smooth projectively and remain so away from finitely many primes.

Let $\sigma$ be a diagonal symmetry with weights $w_i$ modulo $N$, preserving each displayed monomial, of projective order $N$. The choices are specified in §4. Take $0\le w_i<N$. At a sufficiently large rational prime $p\nmid N$ choose model coefficients as follows. For an exponent vector $e$ in the model support assign coefficient
\[
 p^{c-\langle w,e\rangle/N},\qquad
 c=\max_{e\ \text{in the support}}\langle w,e\rangle/N.
\]
Assign zero off the support. Impose these congruences modulo $p^{c+1}$ on the **full** vector of degree-$d$ coefficients. After $x_i=\pi^{w_i}z_i$ with $\pi^N=p$ and division by $p^c$, the transformed equation has integral coefficients and smooth reduction equal to the model. This proves smoothness of every such characteristic-zero equation as well as potential good reduction. Smooth proper base change gives tame inertia acting through the diagonal symmetry on the special fiber for every $\ell\ne p$. In detail take the unramified extension supplying $\mu_N$ and let a generator send $\pi$ to $\zeta_N\pi$. Descent on the $z_i$ has the corresponding diagonal weights up to a common inversion, which is immaterial. On the twisted spaces inertia still acts this way. A Frobenius lift permutes the inertia characters by multiplication by $p$ or $p^{-1}$ and acts isometrically. The inertia multiplicities are computed in characteristic zero on the model by smooth proper comparison with its automorphism, also valid if $\ell$ divides $N$ since coefficients have characteristic zero.

One may use these local data on the global semisimplification in (1). On restriction to the decomposition group each factor in the global composition series has the induced filtration on the finite inertia eigenspaces. In particular the inertia multiplicities are unchanged and the same Frobenius permutation rule and isometry hold. No comparison at residue characteristic $\ell$ is needed. Each local test will be imposed twice, at distinct rational primes.

## 4. Multiplicity-free inertia lists

Here and below character exponents of a cyclic group are indexed starting at zero. A block of length $s$ has a diagonal group whose scalars in order of the coordinates are
\[
                  z,\ z^{-a},\ z^{(-a)^2},\ldots,z^{(-a)^{s-1}} .
\]
For a chain $z$ has order dividing $d a^{s-1}$, and for our odd loops order dividing $a^s+1$. The common $\mu_d$ acts by simultaneous scalars, so is divided out projectively.

We derive the trace formula used to compute the lists. For a diagonal element preserving the polynomial, let $k_\rho$ be the number of coordinates of eigenvalue $\rho$. When $\rho^d\ne1$ the corresponding fixed projective space lies in the hypersurface. When $\rho^d=1$ it cuts out a smooth hypersurface in that eigenspace, possibly empty. Indeed at such a point the gradient in the other eigenspaces vanishes by the weight condition, so the restricted gradient cannot vanish on the hypersurface. The Euler characteristic in $k$ variables of a smooth degree-$d$ hypersurface is $k+((1-d)^k-1)/d$, including the empty case $k=1$. The fixed-point Euler formula for finite-order transformations, with the $m-1$ ambient classes removed and even middle degree, gives primitive trace
\[
 1+\frac1d\sum_{\rho\in\mu_d}\big((-a)^{k_\rho}-1\big)
       =\frac1d\sum_{\rho\in\mu_d}(-a)^{k_\rho}.
 \tag{2}
\]
The affine factors of the model combine in (2) by multiplying their class functions $(-1)^s(-a)^{k_1}$ and averaging over the common scalar subgroup, since the total length is even. Only the finite character calculation is being made here.

On an odd loop the class function is the regular character minus the trivial character, since $a$ is coprime to $a^s+1$. On a chain of length $s$ it is
\[
 (-1)^s{\bf1}+\sum_{j=0}^{s-1}(-1)^{s-1-j}\operatorname{Reg}_{d a^j},
 \tag{3}
\]
where the regular characters are inflated from cyclic quotients of the indicated orders. To check the identity at $z$, the term of index $j$ is active just when $z^{a^{s-1-j}}=1$. These active indices form an initial interval of length $k_1$. Summing the geometric progression gives the stated value. In particular each individual character multiplicity in (3) is zero or one.

**Single chain.** After dividing by common scalars the order is $N=a^{m-1}$. One may take the weights $(-a)^i$ modulo $N$, as $d$ is coprime to $a$. Retain the orders $h\mid N$ having multiplicity one in (3), i.e.
\[
 \epsilon_s(h)=(-1)^s[ h=1 ]+
       \sum_{\substack{0\le j<s\\h\mid d a^j}}(-1)^{s-1-j}
\]
with $s=m$. Every character of each retained order occurs once.

**Two odd blocks.** For the first block put $R=(a^u+1)/d$ for a loop or $R=a^{u-1}$ for a chain, and put $P=(a^v+1)/d$ for the last loop. We use only instances with $(R,P)=1$. The character pairs trivial on the common scalars form a cyclic group of order $N=dRP$ with generator $(1,-1)$ in the two lists modulo $dR,dP$, by the least common multiple. A projective generator dual to this character is obtained by choosing integers $A,B$ with $AP-BR=1$ and taking weights
\[
             AP(-a)^i,\quad BR(-a)^j \pmod N
\]
on the respective blocks. For $h\mid N$ let $e=N/h$. The two projections of a character of order $h$ have orders
\[
 f=dR/\gcd(e,dR),\qquad g=dP/\gcd(e,dP).
\]
Retain $h$ if $g>1$ and in addition $f>1$ in the loop case or $\epsilon_u(f)=1$ in the chain case. This follows by taking the scalar-invariant part of the tensor product in (2). Again each retained character occurs exactly once.

For an independent test, a full set of characters of order $h$ evaluated at the $j$-th power of the generator has sum
\[
 \mu(h/\gcd(h,j))\varphi(h)/\varphi(h/\gcd(h,j)).
\]
The companion verification compares the sum of these Ramanujan sums over all retained orders with the individual fixed-eigenspace formula (2), at every divisor type of $j$. This checks the character list without constructing a cohomology basis.

## 5. The determinant test and examples

For each model choose a unit $b$ modulo $N$ and take arbitrarily large primes $p\equiv b\bmod N$, by Dirichlet's theorem. A putative module $E$ in (1) consists of individual inertia lines by multiplicity one. It is closed under inversion of characters by its nondegenerate form, and stable under multiplication by $b$ by Frobenius. The order-two character cannot occur, since $\det E$ is trivial on inertia. The trivial line cannot occur either, by parity.

For each retained $h>2$ define
\[
 k_h=\min\{j>0:b^j=\pm1\bmod h\},\qquad
 z_h=[b^{k_h}=-1\bmod h].
\]
There are $\varphi(h)/(2k_h)$ orbits on inverse pairs. Each selected orbit contributes dimension $2k_h$ and determinant $(-1)^{z_h}$ on a Frobenius lift. To see the sign, normalize bases on each pair to pair to one. The two scalar multipliers on an inverse pair cancel exactly by isometry. The determinant is the sign of the permutation on the individual lines, which is a single $2k_h$-cycle for a flip and two $k_h$-cycles otherwise. The cyclotomic twist is already included in the isometry.

Make the set of sums of the indicated dimensions using any number of copies within the displayed multiplicity bounds, subject to the sum of the selected $z_h$'s being even. **Criterion.** If these sets for finitely many models and residue choices have intersection $\{0\}$, no $E$ exists. Thus the auxiliary full image forces full image at every prime on all equations satisfying the two copies of the local conditions. This criterion uses the entire determinant, including the unramified sign, and requires no alignment of eigenbases at two places.

For the quartic fourfold a single chain gives $N=243$, retained orders $1,3,27,243$ and $b=2$. The three orbits have dimensions $2,18,162$, each of negative sign. Thus the possible dimensions are $0,20,164,180$. Two loops of lengths one and five give $N=244$, retained orders $2,4,122,244$ and $b=185$. The orbits off the sign line have dimensions $2,60,120$ with signs $+,-,+$. This gives $0,2,120,122$, proving the test in rank $183$. The degree-six fourfold likewise uses $2$ modulo $3125$ and $2087$ modulo $3126$. The first set is $0,104,2504,2600$, the second $0,4,522,1040,1044,1562,2080,2084,2602$. This proves the test in rank $2605$.

### The prime criterion without enumeration

Let $a$ be an odd prime and $P=(a^{m-1}+1)/d$ prime. Choose the single-chain primes primitive modulo $a^{m-1}$. Then each level $h=a^j$ for odd $1\le j\le m-1$ is one orbit of dimension $(a-1)a^{j-1}$ and determinant $-1$. There is also the trivial line. For the two loops of lengths one and $m-1$, instead use the subgroup of order $P$, with the primes primitive modulo $P$. Here $P>d$ and restriction to this subgroup consists of $a$ copies of its regular representation, as follows from the two-block list or from (2). For example the list in the cyclic group of order $dP$ omits the exponents divisible by $d$, leaving $a$ copies in each residue modulo $P$.

If an even summand misses the top chain orbit, its dimension is at most
\[
              D-(a-1)a^{m-2}=\frac{a^{m-2}+a}{d}<P-1.
\]
At the loop place it must be contained in the inertia invariants, so its dimension is at most $a$. The only nonzero chain possibility is then the first orbit of dimension $a-1$, excluded by its negative determinant. If it contains the top orbit, apply the same dimension bound to its odd complement. The latter has size one or $a$. A line in an invariant orthogonal decomposition would have finite image, excluded by the two one-node conditions of the sections proof, which we impose as well. In size $a$ the complement must be exactly the inertia invariants at the loop place. Its orthogonal complement is the sum of all nontrivial eigenspaces of dimension $a$ each. Frobenius cycles these $P-1$ eigenspaces. In dual bases the determinant multipliers cancel on opposite pairs, while the permutation contributes $(-1)^{a(P-2)}=-1$. This excludes the last case.

### Scope of the finite verification

The companion signed-orbit verification uses (2), (3), cyclic orders and integer subset sums only. For each unit choice the bit at index $j$ in either state represents dimension $2j$. The states distinguish positive and negative determinant on Frobenius. A chunk of $r$ identical orbits shifts by $rk_h$ and interchanges the two states just when $rz_h$ is odd. Chunks are of sizes $1,2,4,\ldots$ with the last truncated so each is at most one plus the sum of earlier sizes. This preserves exactly all bounded choices. Intersect the positive states of all tests. The mask starts at all proper even dimensions including zero. For each of the 33 table entries only the bit at zero remains. As a negative control, for $d=5,n=4$ the four displayed choices in the verification leave dimensions $560,800$ in addition to zero. This means only that these tests are insufficient.

In the record, $C$ followed by a length is a single chain, $LL$ and $CL$ give the two kinds of odd pairs followed by the length of the **first** block. The pair after the at-sign is the unit representative and modulus, and the last integer the number of surviving dimensions so far. This permits the finite criterion to be checked from the record without a choice of generators for unit groups.

## 6. From local restrictions to a whole coefficient class

Take the product of the universal smooth coefficient opens for the list in §1. Over $\mathbf Q$ its geometric monodromy on the normalized primitive spaces at an auxiliary prime is the full orthogonal product. For a single factor this is the Lefschetz-pencil calculation of [Katz, *Larsen's Alternative, Moments, and the Monodromy of Lefschetz Pencils*, Theorem 2.2.4 and Remark 2.4.2](https://web.math.princeton.edu/~nmk/LAMMLF.pdf). For several factors vary each separately. The arithmetic group is contained in that same product by the pairings.

Impose the following residue conditions using disjoint fresh rational primes, all avoiding the prescribed initial modulus.

1. Force the **entire compact auxiliary image** by the argument of §2 of the sections proof. In detail, the compact image has a finite quotient such that any closed subgroup surjecting onto that quotient is the full image, by taking the Frattini subgroup in a sufficiently deep pro-$\ell_0$ congruence kernel. For each maximal subgroup of the finite quotient choose a conjugacy class missing all its conjugates by the derangement lemma. At a fresh large prime there exists a residue tuple in the smooth open realizing this Frobenius class, by Chebotarev on constants and Lang–Weil on the twisted component of the finite cover. Choose one such residue tuple for each maximal subgroup. Every lift has all these classes in its specialized image by the finite étale model over the good-prime open. This already forces surjectivity. The proof only needs finitely many primes and omits any prescribed finite set.
2. Impose the tame model conditions on each coefficient vector separately, twice per test at distinct residue characteristics. The other slots at these places may be chosen smooth modulo the place. In the general prime criterion include the two transverse nonsquare contacts of §§3–5 of the sections proof. Such residue classes modulo $p^2$ exist at all sufficiently large primes by the two-node argument.
3. For each individual slot impose a simple nodal reduction with transverse smoothing at two further primes unramified in the normal closure of $K$, with all other slots smooth modulo each of those primes. This is possible by the same incidence and lifting argument, even without the nonsquare restriction. At each such prime distinct from the coefficient prime, inertia acts by one orthogonal reflection on just that slot and trivially on the rest.

The Chinese remainder theorem gives one residue tuple meeting all the conditions. All its lifts are smooth by §3. Each individual connected image is full special orthogonal at every coefficient prime by (1) and the rank test, and each determinant takes both signs. For the product, the joint connected Lie algebra projects onto every individual simple orthogonal Lie algebra since $D_i>8$. If it were proper, a pair of simple targets would be linked by a graph of a Lie algebra isomorphism, as proved in §1 of the joint systems argument. The entire Galois image normalizes this Lie algebra. A separating inertia element from step 3 acts nontrivially by conjugation on the first of such two targets and trivially on the other, which is incompatible with their identification. At least one of the two places per slot is available for each coefficient prime. This proves fullness of the connected product. The individual negative signs supplied by the same inertia elements belong already to $G_K$ since the separating primes are unramified in the normal closure of $K$. Restriction to $K$ preserves the connected product and hence gives assertion 1.

## 7. Tate classes on the resulting varieties

All cohomology of each even-dimensional hypersurface is ambient except for its primitive middle part. Weak and hard Lefschetz give this statement, and the ambient generators are hyperplane powers. The projector onto the primitive part is obtained algebraically by subtracting the ambient diagonal terms divided by $d$. Its inverse pairing is thus an algebraic class on the square.

Normalize each even degree by half its degree. In the Künneth expansion of any mixed power, the full orthogonal product has invariant tensors generated just by inverse pairings in each slot, by the orthogonal first fundamental theorem. They are represented by products of the preceding cycles. The same proof works whenever all signs still occur. An odd-degree extension keeps the signs independent because the index of the new sign image divides the odd degree and is a power of two. Over arbitrary finite extensions the connected special orthogonal product is retained. The only additional generators in invariant theory are volumes. In length strictly below $D_i$ in a slot the special and full orthogonal invariant spaces agree. Indeed the determinant-isotypic part would need each index at least once by individual sign changes. This proves assertions 2 and 3, with semisimplicity by reductivity. For one orientation-trivial factor its volume is necessary as a fixed tensor in length $D_i$, and would give all remaining invariants by the special orthogonal first fundamental theorem.

For finite primes use the simultaneous Frobenius spectra argument on the resulting arithmetic product. Outside a zero-density set the inverse pairs left after the forced signs are jointly independent modulo torsion. Choose the component with negative sign on odd-dimensional primitive spaces and positive sign on even-dimensional ones. Its density is $2^{-k}$ for $k$ factors by Chebotarev and the independent signs. There is then no forced positive line. In an odd residue extension a fixed eigenword must balance all inverse pairs and have **even total multiplicity** of the forced negative eigenlines.

If several odd-rank factors are involved, a caution is needed. The last parity is total, not per factor. A tensor of negative lines from two different slots need not be a projected inverse pairing. Thus the preceding sign choice certifies the all-mixed-powers assertion directly only when there is at most one odd-rank slot, or when the required cross-line tensors are supplied independently. With more odd-rank slots it certifies the all-powers assertion separately for every slot, and the joint assertion on powers of the even-rank slots and any **one** odd-rank slot at a time. In these ranges interpolate the algebraic Frobenius graphs to obtain ordered inverse-pair tensors and the square of the single forced line when present. If all ranks are even, there is no such restriction and all residue extensions work. Semisimplicity, numerical rank and the pole order follow as in the spectra proof.

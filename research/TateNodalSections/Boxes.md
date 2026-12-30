# All mixed powers of four full quintics in one coefficient class modulo 180

Research proof by w-3f6c. The proof combines a rationality restriction on the permutation of transvection subspaces with potential good reduction at a loop polynomial. The test uses three places, with no hypotheses on any other bad reduction. A second criterion works for each prime $p$ in unbounded dimensions in degree $p+1$. The conclusions concern the full hypersurfaces.

## 1. The residue class

Choose one integral quintic in each of $5,7,9,11$ variables. The four vectors of coefficients may be chosen independently. Write $r=4,6,8,10$, $m=r+1$ and $v=(v_0,\ldots,v_{r-1},z)$ with $v_r=z$. In each case prescribe the following three residues for the defining polynomial $F$.
\[
\begin{aligned}
 F&\equiv v_{r-1}^4v_0+2\left(\sum_{i=0}^{r-2}v_i^4v_{i+1}+z^5+v_0^4z\right)
                                                              &&\pmod 4,\\
 F&\equiv \sum_{i=0}^{r-1} v_i^4v_{i+1}+3z^4v_0              &&\pmod 9,\\
 F&\equiv z^3\sum_{i=0}^{r-1}v_i^2+
             \sum_{i=0}^{r-2}v_i^4v_{i+1}+v_{r-1}^5          &&\pmod 5 .
                                                               \tag{1}
\end{aligned}
\]
The residues apply to **every** coefficient, including zero coefficients. Equivalently take the sum of the three displayed right sides with multipliers $45,100,36$, respectively, and add 180 times any integral quintic. In dimension three all 126 coefficients are free in this way.

**Theorem A.** Every lift of (1) defines a smooth projective hypersurface of dimension $n=r-1$. Write $X_n$ for the chosen members. Over every number field, in every codimension, on every product
\[
                      X_3^{a_3}\times X_5^{a_5}\times X_7^{a_7}
                                    \times X_9^{a_9},                  \tag{2}
\]
rational Tate holds at every coefficient prime. The cohomology is semisimple. On the four middle spaces and the inverse cyclotomic line $\theta$, the algebraic Galois group consists of the full product of symplectic similitudes with one coordinate $t$ on $\theta$ and the relations $\operatorname{sim}(g_n)=t^n$. The four symplectic dimensions in order are
\[
                     204,\quad3276,\quad52428,\quad838860 .
\]
At a common set of rational primes of natural density one, the reductions of (2) satisfy strong rational Tate for every residue extension and every invertible coefficient prime. Outside a finite set of coefficient primes for each such reduction the integral statement holds as well, with exclusions independent of the exponents and extension. For example in codimension three on the square of the threefold the ranks in characteristic zero and at these reductions are five and 208.

In characteristic zero integral Tate holds away from five. If each used member contains a rational linear $(r/2-1)$-plane, it holds also at five, at every length and over every number field. In particular one may require vanishing identically on the plane $v_1=v_3=\cdots=v_{r-1}=z=0$ by keeping its pure coefficients zero in the lifts. All three residues permit this. In the opposite direction, on the threefold one can impose the further congruence
\[
                    F\equiv\sum_{i=0}^4 7^i v_i^5\pmod{7^5} .        \tag{3}
\]
Then over $\mathbf Q$ the integral Tate cokernel in codimension two at five is **exactly $\mathbf Z/5$**. The two alternatives at five already occur inside the same class (1).

## 2. The general arithmetic criterion

Fix a number field $K$. Let $p$ be prime, $q=p^a$ with $a\ge1$, $d=q+1$, $r=2s$ with $s\ge2$, and $m=r+1$. Put
\[
        Q=q^r,\quad L=Q-1,\quad h=L/d,\quad
        D=qh,\quad P=(q^m+1)/d=D+1 .
\]
The hypersurface dimension is $n=r-1$. At distinct finite places use uniformizers denoted by $\pi$ at the respective place. Choose all coefficients of a homogeneous form of degree $d$ in $v_0,\ldots,v_r$. Impose the following conditions, allowing invertible integral coordinate changes independently at the different places.

* **Wild.** At a place over $p$, require the odd-dimensional congruence of the Hermitian reduction theorem. One instance, using $z=v_r$, is
\[
     F\equiv v_{r-1}^qv_0+
           \pi\left(\sum_{i=0}^{r-2}v_i^q v_{i+1}+z^{q+1}+v_0^q z\right)
                                                     \pmod{\pi^2}.    \tag{4}
\]
* **Loop.** At a place of characteristic prime to $p(q^m+1)$ require
\[
     F\equiv\sum_{i=0}^{r-1}v_i^qv_{i+1}+\pi v_r^q v_0
                                                     \pmod{\pi^2}.    \tag{5}
\]
* **Node.** At an odd place different from the previous ones require exactly one geometric ordinary double point, with no other singularity, on the reduction. There is no thickness test.
* **Optional chain.** At another place of characteristic prime to $pd$ one can use
\[
     F\equiv\sum_{i=0}^{r-1}v_i^qv_{i+1}+\pi v_r^{q+1}
                                                     \pmod{\pi^2}.    \tag{6}
\]

**Theorem B.** The first three conditions imply the single-factor conclusions of Theorem A, with $K$ as ground field and $d$ as degree, whenever $P$ has a prime divisor $k>\sqrt P$. A more general finite test is given in §4. With the chain condition as well, the conclusions always hold when
\[
              q=p,\qquad s\text{ prime},\qquad 4s+2>p(p-1).          \tag{7}
\]
Thus for every prime $p$ there are explicit such classes in arbitrarily large dimensions. All cyclotomic and prime-divisor tests are on known integers. The models can be specified without a Hilbert irreducibility step or a condition on the unlisted places. The simultaneous conclusions on mixed products hold for slots of distinct ranks. Repetitions within a slot are arbitrary. If ranks repeat one can instead use, for each slot, a nodal place at which all other slots have good reduction.

The reduction density in this formulation is relative to the primes of $K$. The assertion with $d$ in place of five concerns integral surjectivity away from $d$ and at all primes with a rational plane. The exact failure (3) refers specifically to the quintic threefold.

The input from the Hermitian reduction proof is absolute irreducibility of the middle representation at all coefficient primes for (4). The congruence becomes the one there after replacing $z$ by $Z-v_0$ in the parentheses, using characteristic $p$. The arithmetic proof for the explicit circuits supplies the transvection, the inertia permutation lemma and the final transfer of rank. We give the details of their application because the present argument allows arbitrary extra bad reductions.

## 3. The tame calculation

In (5) put $N=P$, and in (6) put $N=Q$. In either case write
\[
             w_i=\frac{Q-(-q)^i}{q+1},\qquad 0\le i\le r .
\]
These are nonnegative integers with $w_r=0$, $w_0=h$ and $w_1-w_0=1$. For $i<r$ we have $q w_i+w_{i+1}=Q$. Adjoin $\alpha$ with $\alpha^N=\pi$, set $v_i=\alpha^{w_i}x_i$ and divide the equation by $\alpha^Q$. The last term has the correct weight since $P+h=Q$ in (5). All perturbations disappear modulo $\alpha$ since $2N>Q$. The reduction is the loop with coefficients one or the chain ending in $x_r^d$. In a loop a zero coordinate at a critical point propagates backwards by the derivatives. If no coordinate vanishes the derivative relations require $(-q)^m=1$, excluded by the residue characteristic. For the chain, the derivative in the first nonzero variable forces the next variable to vanish, contradicting the next derivative. If that first variable is the terminal one, the point is off the hypersurface. Thus the models are smooth.

For any coefficient prime $\ell$ different from this residue characteristic, proper smooth base change identifies a tame inertia generator $g$ with the indicated diagonal symmetry of weights $w_i$ modulo $N$, possibly inverted. Its projective order is $N$. For the character computation one may use the same diagonal symmetry in characteristic zero since the models and actions lift with good reduction. We use the finite-order fixed locus formula for Euler characteristic and remove $m-1$ ambient classes. The trace on the middle space is **minus** the excess Euler characteristic because $n$ is odd.

**Loop spectrum.** For every nonidentity power the fixed locus is the disjoint union of the full projective spaces of the coordinate eigenspaces. Indeed the weights of consecutive coordinates differ by $(-q)^i$, up to the direction of the difference, and these are units modulo $P$. This also holds for the last edge since $w_0=h$ and $P=qh+1$. Thus no monomial of the loop survives on any one eigenspace. The Euler characteristic is $m$, giving trace $-1$. The representation is consequently the regular representation of order $P$ minus its trivial character. Every nontrivial $P$-th root occurs exactly once.

**Chain spectrum.** For the chain use weights $(-q)^i$ modulo $Q$ after a common shift and change of generator. The orders occurring are
\[
              p^j,\qquad (2u-1)a<j\le2ua,\quad 1\le u\le s .           \tag{8}
\]
Every character of each indicated order occurs once. Here is a direct verification. The chosen diagonal generator fixes the chain polynomial. For its $t$-th power let $b$ be the number of terminal coordinates on which it is one. All other eigenvalues are $p$-power roots different from one, so their projective spaces are entirely in the hypersurface since $d$ is prime to $p$. The final $b$ coordinates carry a smooth chain. The Euler characteristic of that hypersurface is $b+((-q)^b-1)/d$, by the hypersurface Chern formula, including $b=1$. The primitive trace is therefore
\[
              -1-\frac{(-q)^b-1}{q+1}.
\]
Equivalently as a function on the cyclic group this is
\[
                 \sum_{u=1}^s
       \big(\operatorname{Reg}_{q^{2u}}-\operatorname{Reg}_{q^{2u-1}}\big),
\]
where the regular characters are inflated from the indicated quotients. Indeed the active terms are exactly those whose order divides $t$, from levels 1 through $b-1$, giving the displayed geometric sum. This proves (8).

## 4. Rational subspaces and the large-prime test

Choose an auxiliary coefficient prime $\ell$ away from all the specified residue characteristics. We choose it primitive modulo each prime power exactly dividing $P$, which is odd. If using the chain also choose it primitive modulo $Q$ for odd $p$, or congruent to five modulo eight for $p=2$. Such a prime exists by elementary unit groups, the Chinese remainder theorem and Dirichlet. In the last case $\ell$ and inversion generate all units modulo $Q$. For example the valuation of $5^{2^j}-1$ is $j+2$, and the same holds for any number congruent to five modulo eight. There is no compatibility issue since $(P,Q)=1$.

The wild condition gives absolute irreducibility. The nodal place gives a nontrivial transvection by the odd-dimensional single-node argument for the explicit circuits. In particular the vanishing class is nonzero for a degree at least three, by lifting the marked node and using the discriminant meridians, and a nonzero thickness acts by a nonzero integer in characteristic zero. Take the conjugates of its **actual image line** $\operatorname{im}(T-1)$ under the Galois group and join lines pairing nontrivially. Their span is the whole middle space. The spans of graph components are mutually orthogonal and nondegenerate, and are permuted transitively. They are defined over $\mathbf Q_\ell$ individually, since they are spanned by actual $\mathbf Q_\ell$-lines. This rationality concerns coefficient scalars and makes no assertion that each component is Galois invariant.

Write $b$ for the number of components and $e=D/b$ for their common dimension. By the permutation lemma of the circuit proof, $b\mid h$: inertia at the wild place is transitive, its wild group fixes every component and its tame quotient acts regularly. In this application $\ell\ne p$ and the lemma applies directly on the cohomology. Recall that the wild group projects to the additive group of $\mathbf F_Q$ with commutator kernel. A stabilizer of a component projects in codimension at most $a$ and is stable under a scalar of order divisible by $q+1$, so this codimension is a multiple of $2a$ and is zero. The commutators of lifts give the entire kernel.

If $b=1$, the infinitesimal transvections generate $\mathfrak{sp}_D$. Indeed under the identification with the symmetric square, brackets of squares of adjacent vectors give their product and further brackets give all products along paths. Thus it suffices to eliminate $b>1$.

For each prime $k\mid P$ take $g^{P/k}$ at the loop place. This has trace $-1$, trivial eigenspace dimension $P/k-1$ and every nontrivial $k$-th root with multiplicity $P/k$. A component moved by this operator contributes zero to its trace. On each stable component the nontrivial characters occur with equal multiplicity $u$ since $\ell$ is primitive modulo $k$ and the component is rational over $\mathbf Q_\ell$. The trace on it equals $e-ku$, with $u\le\lfloor e/(k-1)\rfloor$. Some component must have strictly negative trace. In particular the following is necessary for **every** such $k$.
\[
                     k\left\lfloor\frac e{k-1}\right\rfloor>e .        \tag{9}
\]
Suppose $k>\sqrt P$ and put $R=P/k<k$. We have $e\ge k-1$, so $b\le(kR-1)/(k-1)<k$. Consequently the order-$k$ operator fixes all components. The dimensions of their trivial parts are congruent modulo $k-1$ since all components have dimension $e$. Their sum is $R-1<k-1$, so they are equal. Then their nontrivial multiplicities are also equal. Thus $b$ divides both $R-1$ and $R$, which proves $b=1$.

Here is a useful supplemental test when no single large prime is available. At least one component is stable under $g$ itself by its trace $-1$. On it the eigenvalues form a union of orbits under multiplication of exponents by $\ell$ and $-1$, by rationality and nondegeneracy. For $f\mid P$, $f>1$, let $t_f$ be the order of the subgroup generated by those two units modulo $f$. Therefore $e$ must be a sum of entries
\[
                t_f\ \text{ repeated }\ \varphi(f)/t_f\ \text{ times}
                    \qquad(f\mid P,\ f>1).                             \tag{10}
\]
The order $t_f$ is the least common multiple of the totients of the prime powers exactly dividing $f$, doubled if the 2-adic valuations of those totients differ. This follows by raising the simultaneous primitive root to half its order. Eliminate all $b>1$ dividing $h$ with $e$ even by (9) and (10) to obtain the same conclusion. In particular if $P$ is prime the loop alone already gives one irreducible orbit on the coefficient space.

## 5. The second infinite test

Assume the chain condition (6). The chain generator permutes the components in cycles of lengths $p^i$. The sum of the spaces in any one cycle is rational over $\mathbf Q_\ell$ and nondegenerate. By (8) and the choice of $\ell$, its spectrum must be a union of **entire** levels of (8), one orbit under $\ell$ and inversion per level. These levels are disjoint across cycles, by multiplicity one. Thus there is a partition of
\[
        J=\bigcup_{u=1}^s\{(2u-1)a,(2u-1)a+1,\ldots,2ua-1\}
\]
into sets $J_i$, one for each cycle, with
\[
                p^i e=(p-1)\sum_{j\in J_i}p^j .
\]
There is a fixed component since $b\mid h$ is prime to $p$. For this component call the set $J_0$. Uniqueness of base-$p$ expansions gives $J_i=i+J_0$ for each cycle. There cannot be two of the same length. In particular the number of cycles times $|J_0|$ is $as$. This is a further finite test on $b$ with no enumeration of subspaces.

For $a=1$ and $s$ prime, a nontrivial permutation of the components would give $s$ cycles of single levels. If the permutation were trivial there could only be one component by the uniqueness just proved. In the nontrivial case the lowest level in $J$ is 1, so $e=p(p-1)$ and
\[
               b=1+p^2+\cdots+p^{2s-2}.
\]
By the primitive divisor theorem of Zsigmondy, $p^{2m}-1$ has a prime divisor $k$ with $\operatorname{ord}_k(p)=2m$. Here $2m\ge10$, outside the exceptional cases. Then $k\mid p^m+1$, $k\nmid p+1$ and $k\ge2m+1$. Under (7) this gives $k-1>e$, violating (9). This proves the infinite test.

**Completing the Galois argument.** At the chosen prime the resulting connected symplectic inclusion and the infinite cyclotomic image give the entire indicated similitude group with its $\theta$ coordinate. This transfers to every coefficient prime by the argument for the explicit circuits, §§5 and 7. Its hypotheses here are absolute irreducibility at every prime, the full group at one prime, and compatibility of the polynomials at good places. For clarity, a good Frobenius of full multiplicative rank exists by the finite relation-lattice argument applied in the connected auxiliary group. This gives full rank at any other prime. Its connected summands are multiplicity-free by distinct torus weights. In each component there is a Frobenius with all eigenvalues distinct under all powers, by avoiding bounded-order ratios in the connected auxiliary group and using Chebotarev in the indicated open coset. A nontrivial permutation of summands would force repeated roots on a power. So every connected summand is Galois stable, and absolute irreducibility forces one. The full-rank symplectic root-space argument gives the full connected group.

For distinct ranks the derived Lie algebra of the connected joint group projects onto pairwise nonisomorphic simple symplectic factors. It is the product, by the ideal kernels of these projections. With repeated ranks use a separate nodal place for each slot and take the normal closure of that slot's transvection at an auxiliary prime different from all those places. Then transfer the joint rank, as in the circuit proof. Connectedness gives persistence over every finite extension. The algebraic generators in characteristic zero are the hyperplane powers, linear sections of the specified planes when present and the middle parts of the diagonals. The integral symplectic matching argument in the same proof gives saturation uniformly in the powers. At the density-one good reductions, independence of the normalized reciprocal pairs modulo torsion gives precisely the ordered pairings of opposite eigenlines, supplied by interpolation on Frobenius correspondences. This also gives semisimplicity, numerical rank and pole equality, and the assertion outside the coefficient primes dividing the degrees, residue characteristic or discriminants of the middle polynomials. These are the arguments of §§7–8 of that proof applied to the groups just obtained.

## 6. Specifying the node in arbitrary degree

No problem of finding auxiliary primes by specialization is implicit in Theorem B. Here is one uniform option. Use $r$ coordinates $x_i$ indexed from zero and a last coordinate $z$. Set $\epsilon_i=(-1)^i$, and take modulo a prime $\lambda$
\[
         2\sum_{i=0}^{r-1}\epsilon_i x_i^d
               -d z^{d-2}\sum_{i=0}^{r-1}\epsilon_i 2^{i(d-2)} x_i^2.
                                                                    \tag{11}
\]
Choose a prime $\lambda$ away from the other conditions, larger than
\[
                  \max\left(2d,\left(\sum_{i=0}^{r-1}2^{id}\right)^{\varphi(d-2)}\right).
\]
The hyperplane at $z=0$ is smooth. On $z=1$ at a critical point each nonzero $x_i=2^i\xi_i$ for a $(d-2)$-nd root of unity. The equation requires
$\sum_{i:x_i\ne0}\epsilon_i 2^{id}\xi_i^2=0$. No nonempty such sum vanishes in characteristic zero by the largest term. Its absolute norm in the cyclotomic field is bounded above by the displayed bound. Reduction cannot make it vanish either, since the roots of unity of order prime to $\lambda$ lift. Thus only the origin in this chart is singular, and the quadratic part is nonsingular. This works over every residue extension. The plane $z=0$, $x_{2j}=x_{2j+1}$ lies on (11). An invertible integral coordinate change makes it the plane of (1), which is already allowed in (4)–(6). Thus Chinese remaindering can be done even with the plane imposed identically.

A frequently much smaller alternative over $\mathbf Q$ is to take at an odd prime $\lambda$ the reduction of
\[
       v_{r-1}^q v_0+p\left(\sum_{i=0}^{r-2}v_i^q v_{i+1}
                            +v_r^{q+1}+c v_0^q v_r\right) .
\]
It suffices that $\lambda\nmid pLc$ and
\[
     \lambda\ \mid\ L^{qh}d^h-(-1)^{L+qj}p^{a q(j+r h)-q}c^L,
                 \qquad j=(h+r)/d .                                  \tag{12}
\]
The gradient calculation in §6 of the circuit proof is local at $\lambda$ and uses just this coprimality. In particular the parameter need not be coprime to other divisors of $L$, and this application of (12) imposes no upper bound on $p$. For an explicit search with any prescribed finite set of primes to be avoided, take $c$ to be the product of the listed primes outside $pL$, multiplied by a growing power of a fresh prime outside $pL$. Then the integer on the right in (12) is prime to $pLc$ and eventually has absolute value greater than one. If $p$ is odd then $2\mid L$. If $p=2$ the integer is odd. Factoring this known integer supplies an odd prime away from the list.

## 7. The characteristic-five node and exact calculations

The first two congruences of (1) are (4) and (5) at two and three. For the third write $u=z^3$, so the polynomial at five is
\[
             u\sum_{i=0}^{r-1}v_i^2+
             \sum_{i=0}^{r-2}v_i^4v_{i+1}+v_{r-1}^5 .                  \tag{13}
\]
At the point with $z=1$ and all $v_i=0$, the local quadratic term is $\sum v_i^2$ and its Hessian is invertible. Consider any other singular point over an algebraic closure. If some $v_i=0$ for $i>0$, the $v_i$ derivative forces $v_{i-1}=0$. Thus the nonzero $v_i$ form a terminal interval of length $k$ between 1 and $r$. Scale its first entry to one and let $T$ be $z^3$ in this normalization. We allow $T=0$ so that points at infinity are also tested.

Initialize $(a,b,u,S)=(0,1,T,0)$ in $\mathbf F_5[T]$. The current and preceding entries are $b,a$, and $S$ accumulates the terms belonging to earlier steps. Set
\[
   B=S+ub^2+a^4 b,\qquad N=2ub+a^4,\qquad H=B+b^5.                   \tag{14}
\]
If $b$ is terminal, the last partial derivative and the equation require $N=H=0$, since the derivative of $b^5$ vanishes. Otherwise the derivative in $b$ requires the next entry to be $N/b^3$. Rescale all entries by $b^3$, permissible since every entry in the tail is nonzero. This gives exactly the polynomial update
\[
            (a,b,u,S)\longleftarrow (b^4,N,u b^9,B b^{15}).          \tag{15}
\]
Here $u$ has weight three and the accumulated value weight five. There is no division by a possibly zero polynomial in this recursion.

The exact degrees and gcds on the successive tests are

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\deg N$ | 1 | 2 | 16 | 44 | 256 | 824 | 4096 | 14384 | 65536 | 242144 |
| $\deg H$ | 1 | 5 | 18 | 80 | 300 | 1280 | 4920 | 20480 | 79920 | 327680 |
| monic gcd | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

The companion computation recovers polynomials $U,V$ by polynomial row operations and checks $UN+VH=1$ on the **full** inputs at every step. The largest pair of certificate degrees is $(327678,242142)$. Its accelerated row selection can be replaced by ordinary Euclidean division. Multiplication packs coefficients in separate positions with a bound preventing any carries and reduces the result modulo five. The degrees and gcds were also checked by a separate polynomial implementation. An elementary way of reproducing the complete table is to use (14), take a monic polynomial gcd, then use (15), ten times starting at the displayed initialization. In particular the exclusions are over the algebraic closure, independent of any enumeration over the ground field.

For $s=2,3,5$ the respective values of $P$ are
\[
                     205=5\cdot41,\qquad3277=29\cdot113,\qquad
                     838861=397\cdot2113.
\]
The large-prime criterion applies in each case. For $s=4$, $P=52429=13\cdot37\cdot109$ and $h=13107=3\cdot17\cdot257$. The possible $b>1$ are $3,17,51,257,771,4369,13107$. With $k=109$ test (9) leaves only three. Then $e=17476$ is prime to three, whereas each orbit in (10) has size divisible by three. This proves the missing fourth case and completes the proof of Theorem A except for (3).

At (3) the coordinate valuations force every point over a finite extension of $\mathbf Q_7$ to have ramification degree divisible by five. Otherwise normalize the coordinates to be integral with a unit. All nonzero displayed terms have distinct valuations modulo five, and their minimum is at most four times the ramification degree. Every perturbation has strictly larger valuation. This is impossible. It follows by summing the local degrees that every global closed point has degree divisible by five. Intersecting with a hyperplane proves the corresponding divisibility for every curve. The invariant $H^4(2)$ lattice has rank one with the degree map as its coordinate, by integral Lefschetz and duality. The square of the hyperplane class gives exactly five times the generator. It is represented by a smooth geometrically integral linear section by Bertini, so the exact obstruction also holds for the span obtained with smooth supports. As shown by the degree 2875 calculation in the wild quintic proof, the cokernel on arbitrary powers of this threefold in arbitrary codimension is killed by 125. Only the one-copy codimension-two assertion here is an exact cokernel calculation.

## 8. Bounds of the computation and declaration scope

The finite check also applies (9) and (10), or the large-prime shortcut, to the 47 pairs with $2\le s\le11$, $q$ a prime power from 2 through 32 and $D\le 20000000$. It certifies 42 rows by these tests alone. The remaining $(q,s)$ and block counts are $(3,4)$ with $4$, $(4,6)$ with $3,7,9$, $(17,2)$ with $2,4,8,16$, $(23,2)$ with $22,106$, and $(27,2)$ with $2,13,26,73,146,949$. Their survival does not produce an imprimitive example. The strict inequality in the elementary large-prime argument matters. On the regular representation of a cyclic group of order $k^2$ minus the trivial character, with $k$ odd prime, one can take a stable order-$k$ character part of dimension $k-1$ and induce the nontrivial character part of the subgroup of order $k$. The induced part has $k$ blocks of dimension $k-1$, cyclically permuted. These two parts give exactly all nontrivial characters once. This is a representation-theoretic control, without an assertion that a hypersurface realizes the resulting decomposition.

For the general closed declaration over $\mathbf Q$, (12) is used to specify the node by integer congruences. The bound and prime-length alternative are those of Theorem B. In the quintic declarations the simultaneous full coefficient classes use (1) themselves. The rational target is tested by pullback to complementary subvarieties on all powers. In the plane case one also has the exact integral and rational support equalities of the circuit proof, since all the required generators there are smooth geometrically integral closed subvarieties over the original field. In (3) the integral support test only concerns codimension two on one threefold. A zero-dimensional smooth geometrically integral support over $\mathbf Q$ would require a rational point, so no such extra support requirement is made in the unrestricted part of (1).

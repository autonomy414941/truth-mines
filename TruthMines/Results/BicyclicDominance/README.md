# How small can Selmer coinvariants be in two variables?

For a minimal square presentation over a bicyclic group ring, the entire sequence of lower bounds is simultaneous and optimal in every size at least two. **One order at a group of order $p^2$ detects equality at every layer and every precision.** In the Selmer application the lower bounds hold even when the ranks grow, and the equality test can force rank stability and determine every elementary divisor of the nondivisible part of the $p$-primary Tate–Shafarevich group.

## Precise result

Let $p$ be odd, $a\ge b\ge0$ and $G=C_{p^a}\times C_{p^b}$. Put $x=\sigma-1$ and $y=\tau-1$ for the two generators. Let $X_{a,b}$ be the cokernel over $\mathbf Z_p[G]$ of

$$
D=A x-yH-pC-\sum_{i=0}^{d-1}E_i x^{i+2},
\qquad A,H,C,E_i\in M_s(\mathbf Z_p[[y]]).
$$

These are **all** square presentations with entries in $(p,x,y)$. Lift to polynomials and separate the constant and linear terms. The power series converge in the group ring. Neither linear coefficient needs to be a unit. Let $N(a,b,n)=\#(X_{a,b}/p^n)$, $n\ge0$, and write

$$
B(a,b,n)=N(0,0,\max(n-a-b,0))\,
 p^{s\left(\min(n,a+b)+\sum_{k=1}^b\varphi(p^k)\min(n,a+b-2k+1)\right)}.
$$

Reduce the coefficient matrices modulo $(p,y)$. Write $d_\ell$ for the nullity of $u\bar A-v\bar H$ in direction $\ell=(u:v)\in\mathbf P^1(\mathbf F_p)$.

**[Claim.dominance](Statement.lean)**, proved in [Solution.lean](Solution.lean), gives the following statements together.

1. $N(a,b,n)\ge B(a,b,n)>0$ for every rectangle and precision. For each $s\ge2$ and every fixed $C$ one choice of $H$ with $A=I$ and all $E_i=0$ attains all these bounds at once.
2. The first square satisfies
   $$N(1,1,2)\ \ge\ p^{s(p+1)+\sum_\ell d_\ell}.$$
3. $N(1,1,2)=p^{s(p+1)}$ if and only if $N(a,b,n)=B(a,b,n)$ for all $a\ge b\ge0$ and all $n$.

The formal product in (2) uses the cardinalities of the actual kernels at $(1,0)$ and $(t,1)$ for $t\in\mathbf F_p$. The quotient in Lean uses the regular representation in the first direction and the equivalent power series presentation modulo $(1+y)^{p^b}-1$ in the second, as in [BicyclicCoinvariants](../BicyclicCoinvariants). Truncations determine all Smith exponents by taking successive differences of log orders. In particular (1) compares truncated lengths. It makes no componentwise assertion on individual exponents. When $s=1$ a linear form necessarily has a zero direction and (2) rules out simultaneous attainment.

### Force of the equality test

For any finite tower one applies the theorem to a polynomial lift at the top. Its restriction to the first square is intrinsic. If the test succeeds, every direction is nonsingular by (2). The same holds in any quotient since its character space embeds in the original character plane. For cyclic quotients normalize the single linear coefficient and use the cyclic case of [BicyclicCoinvariants](../BicyclicCoinvariants). Thus the test controls even subfields off the chosen coordinate axes. For infinite towers use the argument at each finite top separately.

If $X_{0,0}\simeq\mathbf Z_p^r\oplus\bigoplus_{i=1}^{s-r}\mathbf Z/p^{c_i}$ with $c_i\ge1$, equality means that $X_{a,b}$ has free rank $r$, finite factors with exponents $c_i+a+b$, and an extra block of $s\varphi(p^k)$ factors of exponent $a+b-2k+1$ for each $1\le k\le b$. For example with $p=5$ and $X_{0,0}=\mathbf Z_5^2$, **a single order $5^{12}$** at $(1,1,2)$ forces the torsion at $(2,2)$ to be $(\mathbf Z/5)^{40}\oplus(\mathbf Z/125)^8$.

## Proof

**Lower bound.** The calculation in [BicyclicCoinvariants](../BicyclicCoinvariants) requires an invertible rational pencil in every direction. Specializing from a generic characteristic-zero matrix would lose control modulo $p^n$. Instead we perturb many copies at once over the original integral ring.

* Fix the rectangle and precision. On the finite coefficient space $W$ the kernel of $D$ has size $N$. Make $q$ copies and perturb one linear coefficient by a block shift $S$. Its first $q-1$ rows read the next unknown, and the final row is free. Given the last unknown, there are at most $N$ choices per step going backwards. Hence the new order is at most $\#W\,N^{q-1}$. Its augmentation is unchanged on each copy, so its target bound is $B^q$.
* First suppose $A=I$. For $q\ge p$ close the shift by the relation
  $$(S^p+H^p-H-S)S^{q-p}=I,$$
  where the old coefficients act diagonally. The shift commutes with $H$. Modulo $(p,y)$ the first factor is $(H+S)^p-(H+S)$, so the perturbed pencil has the required invertibility. Apply the exact formula to get $B^q\le\#W\,N^{q-1}$ for arbitrarily large $q$, whence $B\le N$.
* Left multiplication handles invertible $A$. For arbitrary $A$, close a new shift with $(A+S)S^{q-1}=I$ and apply the bound just proved to the perturbed system. The same counting argument removes the last condition. For simultaneous attainment use a lift of multiplication by a non-base-field element of $\mathbf F_{p^s}$.

See [Feedback](Feedback.lean), [Amplify](Amplify.lean), [Counting](Counting.lean), [Slice](Slice.lean), [Orders](Orders.lean), [Perturb](Perturb.lean) and [Universal](Universal.lean).

**Defect.** On the first square let $R$ record all line sums, namely the norms over the kernels of the $p+1$ linear projections $\ell:\mathbf F_p^2\to\mathbf F_p$. They commute with $D$. A family of inputs with distinct $R$-images and $RD=0$ on those inputs gives a lower bound on $\#\ker D$. Indeed, adding $\ker R$ to each input produces disjoint cosets mapped by $D$ into $\ker R$. Count fibers and cancel $\#\ker R$.

Independently in each direction choose $w_\ell\in\mathbf F_p^s$ and $v_\ell$ in that pencil kernel. Lift $t\mapsto w_\ell+t v_\ell$ to a vector-valued function with sum *exactly zero*. This is possible because $p$ is odd. Add all the lifted functions pulled back by their projections. Every cross norm vanishes by bijectivity on a transverse line. The surviving norm is $p$ times the lifted function. Modulo $p^2$ its first differences are constants, so the second differences and the constant matrix term $pC$ give zero. The only remaining equation is precisely the pencil equation on $v_\ell$. The line sums recover both parameters, giving (2).

[Directions](Directions.lean), [PlaneAction](PlaneAction.lean), [Socle](Socle.lean), [Affine](Affine.lean) and [Radon](Radon.lean) implement this argument, including injectivity of the encoded constants in the power series quotient. Finally [Criterion](Criterion.lean) uses the factorization of $z^p-z$ and the nonsingular formula to deduce (3).

## External significance and arithmetic specialization

The multivariable estimates of [Cuoco–Monsky](https://doi.org/10.1007/BF01450674), Theorem 4.13, and Monsky, *Fine estimates for the growth of $e_n$ in $\mathbf Z_p^d$-extensions*, Theorem 3.12, give an asymptotic expansion of torsion lengths under rank conditions. See [Tateno–Ueki, Proposition 5.1 and Corollary 5.2](https://arxiv.org/pdf/2401.03258#page=15) for the precise module statements. For Selmer groups [Delbourgo–Lei, Theorem 4.13](https://antoniolei.com/wp-content/uploads/2018/02/sha.pdf) give an asymptotic *upper* bound on the primary Tate–Shafarevich group in their setting. [Shaibat, Lemma 4 and Theorem 1](https://hexagonmath.org/pdf/2612.03059v1#page=7) give a cyclic scaling law under an invertibility hypothesis. The present theorem gives a sharp *lower* bound on every truncation of every rectangle with an unrestricted square presentation, even with rank jumps. It also gives a quantitative method to certify the exact answer for an entire tower from a single finite layer. Applying cyclic laws separately would miss the extra block.

Here are specific consequences **using external arithmetic inputs**. The Lean claim is the group-ring theorem.

Let $E/K$ be an elliptic curve over a number field, $p\ge5$, and let $K_{a,b}/K$ be layers of a finite bicyclic or $\mathbf Z_p^2$-extension unramified outside $p$. Suppose
* $E$ has good ordinary reduction at every $v\mid p$,
* $E(K)[p]=0$, and
* $p$ divides neither the product of Tamagawa numbers over $K$ nor any $\#\widetilde E(k_v)$ at $v\mid p$.

Set $s=\dim_{\mathbf F_p}\mathrm{Sel}_p(E/K)$ and $X_{a,b}=\mathrm{Sel}_{p^\infty}(E/K_{a,b})^\vee$. Then $N(a,b,n)=\#\mathrm{Sel}_{p^n}(E/K_{a,b})$ by Kummer. All three nondivisibility conditions persist by taking invariants under a $p$-group, using unramified base change of component groups away from $p$.

To recall the square presentation argument, use the ordinary Selmer complex of $T_pE$ induced from a finite top layer with group $G$. See [Macias Castillo–Sano, Example 2.1, Proposition 2.4, Remark 2.12 and Lemmas 2.14–2.15](https://arxiv.org/pdf/2603.23978#page=9), and Nekovář, *Selmer complexes*, §§8–9. Over $\mathbf Z_p[G]$ the complex is perfect with Euler characteristic zero. Derived base change to a quotient group gives the corresponding complex by Shapiro and coefficient change. The unramified local terms commute with this change since inertia away from $p$ acts trivially on the group ring, and the ordinary quotient is free over the group ring at $p$. Duality identifies degree two with the dual Selmer group. Indeed the unramified condition on the lattice at bad primes is the full local group by the Tamagawa hypothesis, dual to zero on the discrete module. At $p$ use [Greenberg, Proposition 2.2](https://arxiv.org/pdf/math/9809206#page=14). The ordinary image on the discrete module is divisible by local duality since the Tate dual of the residual connected line is the unramified quotient and has no invariants, so the image is the Kummer condition. Reduction at the maximal ideal gives the base complex modulo $p$, concentrated in degrees one and two with both dimensions $s$. A minimal free representative therefore consists of one square matrix of size $s$ as above.

Consequently for $a\ge b$ and $j\ge1$ whenever the indicated layers exist,

$$
\dim_{\mathbf F_p}\mathrm{Sel}_p(E/K_{a,b})\ge s p^b,\qquad
\log_p\#\mathrm{Sel}_{p^{2j}}(E/K_{j,j})
\ge s\frac{(p+1)(p^j-1)}{p-1}.
$$

Writing $r_j=\operatorname{rank}_{\mathbf Z_p} X_{j,j}$, the log order of the nondivisible quotient of $\mathrm{Sha}(E/K_{j,j})[p^\infty]$ is at least the second right hand side minus $2jr_j$. Thus bounded Selmer coranks force a liminf after division by $p^j$ of at least $s(p+1)/(p-1)$. No finiteness conjecture is needed. When the first-square test succeeds, the Selmer corank is constant, hence so is the Mordell–Weil rank by restriction and corestriction on the divisible part of $\mathrm{Sha}$. The displayed Smith description then computes the nondivisible quotient exactly.

There is a second setting for the same test, including supersingular primes. Use [Shaibat, Proposition 2](https://hexagonmath.org/pdf/2612.03059v1#page=3) over $\mathbf Q$ with its hypotheses on $E,p$ and ramification only at good primes $q\ne p$ with $q\equiv1\bmod p$ and $p\nmid\#E(\mathbf F_q)$. The lower bound and equality criterion use just the presentation, independently of the distribution assertion of that recent preprint. As in [BicyclicCoinvariants](../BicyclicCoinvariants), its Theorem 3 would also give positive proportions of pairs attaining equality for every fixed pair of exponents when $s\ge2$. That distribution input awaits independent specialist review.

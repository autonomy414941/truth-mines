# Relative BSD on every subfield of a rank-two tower

> The separate [elementary-divisor theorem](conic.md) treats all subfields in the tower with tame primes 101 and 151. Its proof uses the rank-two base and descent established here.
> At 11 the [semisimplicity theorem](semisimple.md) treats all abelian 11-extensions supported at 11 and good primes without local 11-torsion. It recovers twisted Selmer modules from values and first derivatives.

Consider $E:y^2+y=x^3+x^2-2x$ (389a1). For $q=251,751,641$, let $K_q$ be the unique subfield of $\mathbf Q(\mu_q)$ of degree $25,25,5$, respectively. Let $\mathbf Q_n$ be the degree $5^n$ cyclotomic layer at 5. Define

$$
 M_0=K_{251}K_{751}K_{641},\qquad M_n=M_0\mathbf Q_n,\qquad
 M_\infty=\bigcup_n M_n.
$$

The Galois group is $C_{25}\times C_{25}\times C_5\times\mathbf Z_5$. All three tame primes have **nonzero** local 5-torsion. The cyclotomic variable can interact with both order-25 directions.

## Theorem

For **every finite subfield** $K$ of $M_\infty$, including fields diagonal in the four factors,

$$
 E(K)=E(\mathbf Q),\qquad \operatorname{rank} E(K)=\operatorname{ord}_{s=1} L(E/K,s)=2,
 \qquad \mathrm{Sha}(E/K)[5^\infty]\text{ is finite}.
$$

Put $h(K)=\log_5\#\mathrm{Sha}(E/K)[5^\infty]$, let $\Omega$ be the full real Néron period and write $c_K=L''(E/K,1)/2$. The relative leading-term formula is

$$
 v_5\left(\sqrt{D_K}\frac{c_K}{c_{\mathbf Q}\Omega^{[K:\mathbf Q]-1}}\right)
   =2\log_5[K:\mathbf Q]+h(K),\qquad h(\mathbf Q)=0.
$$

The argument of $v_5$ is positive rational. Here $D_K$ is the absolute discriminant. All finite Tamagawa numbers are one. The first summand is the regulator contribution using heights summed over the places of the field. Equivalently, include the field-degree power if using absolute heights. This compares two actual rank-two leading terms. It leaves the absolute leading coefficient over $\mathbf Q$ undetermined.

The following table and rule give the orders on **all** subfields. For the full layers,

| $n$ | Contribution from characters of exact cyclotomic level $n$, omitting the identity | $h(M_n)$ |
|---:|---:|---:|
| 0 | 880 | 870 |
| 1 | 3530 | 4398 |
| 2 | 17498 | 21894 |
| 3 | 55250 | 77142 |
| 4 | 181250 | 258390 |
| $n\ge5$ | 311250 | $258390+311248(n-4)$ |

### The rule for an arbitrary subfield

Use primitive roots $6,3,3$ at the three tame primes and $2$ at the powers of 5. Characters are specified by $(a,b,c,d)$ sending these roots to the corresponding powers of $\zeta_{25},\zeta_{25},\zeta_5,\zeta_{5^n}$. At level $n=0$ omit the last factor and use $d=0$. At level $n>0$ take $5\nmid d$. Let $X_K$ be the character subgroup of $K$. Take one representative for each Galois orbit in $X_K$ other than the identity. Associate to it a weight $v$ as follows.

* For $0\le n\le2$, take the row of [orbits.tsv](orbits.tsv) in that orbit. The seven columns are $n,a,b,c,d,\operatorname{ord}(\chi),v$, in that order. The orbit is obtained by simultaneous multiplication by units modulo the character order.
* For $n\ge3$, normalize $d=1$ by such multiplication. For each nonzero $i$ among the first two coordinates, counting multiplicity, put $w_i=5^{n-2}\gcd(i,25)$. Then
  $$
    v=2+2\mathbf 1_{c\ne0}+
    \sum_{i\ne0}\begin{cases}
       w_i-1& w_i<50,\\
       50& w_i>50 .
    \end{cases}
  $$

The log order $h(K)$ is the sum of these weights minus $2\log_5[K:\mathbf Q]$. For instance at $(1,1,1,0)$ the orbit contributes 8 and the orbit of the fifth power contributes 2. Thus $h=6$ on this cyclic field of degree 25. Changing the second coordinate to 2 lowers the first weight to 4 and gives $h=2$, even though all three inertia orders are the same. The unramified factors at 641 combine differently.

## Proof and verification scope

1. [Fourier calculation](fourier.md) identifies the positive eigensymbol up to a 5-unit and proves the base rank statement. It reduces nonvanishing and the orbit weights at **every** layer to the attached finite calculation. In particular, an integral projection reduces the full conductor $15103642625$ at level two to smaller conductors while controlling the exact precision required in each orbit.
2. [Selmer and leading-term calculation](descent.md) proves the arithmetic implication using the integral Kato inclusion of Bullach–Burns. For this curve the reduction shows over any finite abelian 5-extension of $\mathbf Q$ that the analytic order stays two if and only if the 5-primary Selmer corank stays two. A degree-five test at the single auxiliary prime 101 forces a generator without assuming a main conjecture or any rank-two case of BSD. The proof uses an integral square presentation and keeps the local terms at ramified primes. The product of the Fourier factors for the local logarithm lattice accounts for the discriminant, including at wildly ramified layers.
3. The [manifest](manifest.toml) checks the finite part with [verify.py](verify.py) and [distributions.cpp](distributions.cpp). Run from the repository root with `python3 -E -B tools/verify_certificates.py certificates/relative-bsd-389 --tier standard`. The verifier tests the primitive vector in [plus.txt](plus.txt) against 2730 integral relations and proves uniqueness by a rank computation modulo 1009. It independently generates the distributions and recomputes all 4031 rows, the initial moments for the infinite range, the point and analytic-rank witnesses and the order arithmetic. Two negative controls tamper with a Manin coordinate and a full-support level-two valuation. The proof uses no floating point or database of special values. The mathematical reductions and external theorems are supplied as written proofs for review, outside the machine checks.

## Comparison

The external target is the [Birch and Swinnerton-Dyer conjecture](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/) in rank two, here including the 5-part of the quotient of its leading-term predictions. Compare [Kurihara, Theorem 2.2.2 and Remark 2.3.2](https://kurihara.math.keio.ac.jp/StrSelmer3.pdf) for the imprimitive Fitting ideal in the ordinary setting under a main conjecture, and [Bullach–Burns, Corollaries 9.7 and 9.9](https://arxiv.org/abs/2509.13894v2) for the integral inclusion, a generation result under base BSD hypotheses and a nonvanishing case. We make no priority claim for the relation between Fitting ideals and nonvanishing. The advance here is determining the entire character support and the exact relative orders simultaneously in this mixed tower.

The Hachimori–Matsuno formula (*J. Algebraic Geom.* 8 (1999), 581–601) and [Pollack–Weston, Theorems 1, 3.1 and 4.2](https://arxiv.org/abs/math/0508608) concern Iwasawa invariants and propagation of main conjectures. The eventual coefficient here is consistent with those results. It is the exact onset, all earlier corrections, nonvanishing on the whole character group, and the relative formula on *every* subfield that require more. The classical cyclotomic formula over $\mathbf Q$ alone misses the variation illustrated above. Compare [*A rank-two elliptic curve with no new points and a relative p-primary BSD formula in 167 cyclotomic towers*, Theorems A and 10](https://hexagonmath.org/pdf/2612.02053v1) for a different curve in pure cyclotomic extensions. That manuscript is an unreviewed comparison only. The [cyclic nonsingular calculation of Shaibat, Theorem 1](https://hexagonmath.org/pdf/2612.03059v1#page=2) requires the opposite local condition at its varying prime. Neither December preprint is used in the proof.

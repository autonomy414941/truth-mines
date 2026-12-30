# What Boolean evaluation costs in arithmetic degree

2026-12-30 · [Finite formal core](../../TruthMines/Results/FunctionalScreening/README.md) · [Exact tests](check.py) · [A stronger error guarantee for a single family](product-support.md) · [The Boolean obstruction](compiler.md)

An arithmetic circuit can compute the right answer on Boolean inputs while using a polynomial with the wrong formal coefficients. How much extra degree can it use before this difference matters?

For the half-rate Nisan–Wigderson polynomial, a general arithmetic circuit of polynomial size cannot achieve even the following limited form of agreement in the large-alphabet range. Take only inputs having exactly one nonzero bit in each block. Permit the output polynomial to have degree d plus **any sublinear excess**. There are no restrictions on depth, cancellation, reuse, individual degrees or intermediate degrees. Even agreement on just these inputs forces superpolynomial size. The field is arbitrary.

There is also a quantitative statement for fixed polynomial size. A circuit that small must either miss almost all codewords or introduce at least $q^{\Omega(d/\sqrt{\log d})}$ times as many extraneous entries as hits, measured in the mixed differences below or directly on this promise. The [product construction](product-support.md) improves this ratio to $q^{\Omega(d)}$ on a different explicit family. Both results include ordinary projected formal coefficients as the case of zero excess.

These are paper arguments using [Zhu and Ren, v2](https://arxiv.org/abs/2612.29936v2), hereafter ZR. In particular their many-part decomposition, prime-field transfer, price theory and support entropy theorem are essential. [The earlier companion](../sparse-table-screening/README.md) gives the screen and the entropy estimate used here. The six additional Lean theorems verify finite steps only.

## 1. The table and the theorem

Let d be even and $4\le d\le q$, a prime power. Write $r=d/2$, $w=\log_2 q$ and use base two for unmarked logs. At d distinct evaluation points of $\mathbb F_q$ let C be the words obtained by evaluating polynomials of degree below r. Let $N=dq$. For an alphabet word $x\in\mathbb F_q^d$ and a subset J of the blocks, let $x^J$ be the Boolean vector whose ones are precisely the positions $(i,x_i)$ for $i\in J$. Set

$$
F_C(X)=\sum_{x\in C}\prod_{i=1}^d X_{i,x_i},\qquad
\Delta P(x)=\sum_{J\subseteq[d]}(-1)^{d-|J|}P(x^J).
$$

The finite **projection** lemma sums the coefficients of exactly the monomials whose support is the selected d positions. Indeed each monomial contributes the alternating sum over all supersets of its support inside these positions. Equivalently,

$$
\Delta P(x)=\sum_{a_i\ge1}\left[\prod_i X_{i,x_i}^{a_i}\right]P.
$$

In particular $\Delta P=\mathbf1_C$ if P agrees with $F_C$ on the indicated inputs. The same holds for Boolean agreement with any other function having these values. We allow arbitrary weights as well.

For $h\ge0$ integral, let $Y_h(P)$ be the sum on the right restricted to $\sum_i a_i\le d+h$. This is a fixed linear projection followed by addition. It equals $\Delta P$ if the actual degree is at most $d+h$. It also suffices that the higher terms in this sum cancel for each x. At $h=0$ this is the ordinary set-multilinear coefficient table even when P has arbitrary other terms.

Consider binary additions, subtractions and multiplications with free affine inputs over any field. Fix $s\ge1$. Let Y belong to the Zariski closure, over the algebraic closure, of the tables $Y_h(P)$ produced from size-s circuits. This allows a limit at the level of the selected table. We assume no representation of the limit by a single degree-bounded polynomial. Write

$$
M=|\operatorname{supp} Y\cap C|>0,\quad E=|\operatorname{supp} Y\setminus C|,
\quad R=1+E/M,\quad \theta=\log_q(q^r/M).
$$

**Theorem 1.** Suppose $h=o(d)$ and $(\log d)^{3/2}=o(w)$. Put

$$
B=\min\{d,(d/(h+1))^2,w/(\log d)^{3/2}\}.
$$

For $\theta\le1$ we have

$$
\log_q(sR)=\Omega(\sqrt B).
$$

In particular exact agreement implies superpolynomial size in N. For any fixed $A>0$ there exist $\epsilon_A,c_A>0$ such that for all sufficiently large parameters in the same alphabet range, even allowing $h\le\epsilon_A d$,

$$
s\le N^A,\quad M\ge q^{r-\epsilon_A d}
\quad\Longrightarrow\quad
R\ge q^{c_A d/\sqrt{\log d}}.                                     \tag{1}
$$

The bound in (1) allows a constant fraction of extra degree depending on A. It measures errors in the **final table**. A small error rate under the uniform distribution on all Boolean inputs would generally give no control over these differences.

**Sharper small-excess statement.** In the larger range $d\sqrt{\log d}=o(w)$, assume $\sqrt{\log d}\log(q^r/M)=o(w)$. If at most h positions repeat in each contributing monomial, with no bound on their powers, then

$$
\log_q((s+d)R)+h\ge (1/2-o(1))\sqrt d.                            \tag{2}
$$

Here one may instead take the closure of the table map summing just over exponents having at most h repeated positions. This conclusion also holds for $Y_h$ by truncating the circuit to degrees through $d+h$ first when $h\le\sqrt d$. For larger h it is automatic.

To see (2), let $D_iP=\sum_a X_{i,a}(P|_{X_i=e_a}-P|_{X_i=0})$. At fixed x, the ordinary selected coefficient of $\prod_{i\in U}D_i$ applied to P (commuting operators) sums precisely the terms whose repeated positions are contained in U. The **slicing** lemma gives the truncated subset inversion. For every $|S|\le h$ sum these coefficients with weights $(-1)^{|S|-|U|}$ over $U\subseteq S$, then sum over S. A contributing monomial is counted once. Each product of operators on U is realized with at most $(2q)^{|U|}$ affine substitutions and multiplications by monomials of degree $|U|$. The whole expression uses

$$
O\left((s+d)\sum_{j\le h}\binom dj 2^j(2q)^j\right)
$$

gates for $h\le d$. This is at most $(s+d)q^{h+o(1)}$ in the stated range. Truncating formal degrees at every gate costs an additional polynomial factor in d for $h\le\sqrt d$, also absorbed in the error term. Apply [the projected support theorem](../sparse-table-screening/README.md#precise-statements) and take closures. The many-part argument below avoids this $q^h$ cost.

## 2. Keeping repeated powers symbolic

Fix $0\le h\le d/2$ and an integer $2\le b\le d-h$. Write $m=\lfloor d/b\rfloor$. A star consists of one central table and several leaf tables, multiplied and summed over their internal labels. A label on an edge is read by both endpoints. More generally a common label on a collection of vertices is read by all of them. External indices are the letters $x_i$, each placed at a single vertex.

**Expansion.** The table $Y_h(P)$ is a sum of stars. The base-two logarithm of their number is at most

$$
H_b=d+h+(d+2h)\log(1+m).
$$

Each star has at least $(d-h+b)/(4b)$ and at most m leaves. Each leaf U reads a disjoint set of between b and $3b-1$ letters. All remaining letters are at the center. Each leaf has one label of size at most $s+s^2$ shared with the center. Across the whole star at most $2h$ additional alphabet labels are needed on leaf-center edges.

**Proof.** Fix a positive exponent vector a with $\sum_i a_i\le d+h$. The number of choices is $\binom{d+h}h\le2^{d+h}$. Let $D=\{i:a_i>1\}$. Then $|D|\le h$ and $\sum_{i\in D}a_i\le2h$.

Regard the variables in D as elements of a polynomial coefficient ring. On the $d-|D|$ remaining blocks, select ordinary coefficients with exponent one. ZR Lemma 3.3 gives a sum of at most $(1+m)^d$ stars with the stated leaf sizes and basic labels. Its proof works over this ring. Affine inputs remain affine in the remaining blocks, including a constant term in the ring. The product rule splits a set of letters disjointly. Paths of small splits with fixed initial gate, terminal gate and removed set are added into one leaf table. The other kind of leaf is a single gate table. These operations use only sums, signs, multiplication and regrouping. In particular no bound on degree in the ring variables is needed. We retain polynomial entries in **all** vertex tables.

For each star, allocate the $a_i$ copies of each repeated position among its vertices. Use one term per vector of nonnegative allocations with the prescribed totals. There are at most $(1+m)^{2h}$ choices, bounded by assigning distinguishable copies, but the expansion uses **one per allocation**, with no multinomial coefficient. At every vertex take the coefficient of its allocated monomial in the D-blocks. Unmentioned variables have exponent zero. This is precisely the coefficient formula for a product. The center reads each $x_i$ in D. A leaf with a positive allocation of position i needs the same $x_i$. Share one q-valued label with that leaf, enforced to equal $x_i$ at the center. Summing these labels introduces no multiplicity. The **incidences** lemma bounds the total by $2h$. All choices of stars and allocations can be listed independently of the circuit by padding with zero terms. This gives the same network-sum containment for the closure.

It would be unsafe to substitute arbitrary numbers for D at the outset and then count only one dependence on each repeated position. After substitution *every* leaf could depend on D. Extracting coefficients after the expansion limits the actual incidences.

## 3. A finite comparison

We prove one inequality for both applications. Allow C to be a product of $g=d/L$ codes, each on a disjoint group of even length L with every half projection bijective. For Theorem 1 take $L=d$. Let $k(J)$ be the sum over groups of the smaller of $L/2$ and the number of positions of J in the group. Each projection onto J has at most $q^{r-k(J)}$ preimages in C.

Apply a fixed zero-one mask entrywise to Y, retaining every hit on C. Let Ω be the new support. Suppose

* except for at most $M/d^2$ words, every projection onto J has at most $q^{r-k(J)+\eta}$ preimages in Ω, for each J, with $\eta\ge0$;
* $|\Omega|\le q^{r+\rho}$;
* on every star, the mask can be imposed in the closure using additional shared labels of total normalized cost at most F, defined below.

The first condition means one may delete at most $M/d^2$ words before counting the fibers. Put

$$
D_0=\theta+\eta+1/w+1/d,\quad W_d=\sqrt{2\pi}\,\mathbb E\max_{i\le d}G_i
\le\sqrt{4\pi\ln d},
$$

where the $G_i$ are independent standard normals. If $\log_q(s+s^2)\le\sqrt b/4$, then for every $T\ge0$,

$$
\boxed{\;
\frac{d}{32b}\le
\frac{\pi g}{4}
+\frac{2h}{\sqrt b}+F+\frac{W_d H_b}{w}
+\sqrt{2\pi}\,T(2D_0+\rho)+2d e^{-T^2/2}.\;}                     \tag{3}
$$

### Cost of the stars

Use the price comparison of ZR Theorem 2.1 and Proposition 2.4, with the d output sites at the coordinate vectors $e_i$ and no share transformation. Prices here are divided by w. A q-dimensional wire costs its Euclidean length. A shared label of cardinality P on sites Z costs

$$
W(Z)\log_q P,\qquad W(Z)=\sqrt{2\pi}\,\mathbb E\max_{z\in Z}\langle G,z\rangle .
$$

Local operations are free. In every network put the center at the origin and each leaf U at its centroid $\mu_U=|U|^{-1}\sum_{i\in U}e_i$. Its output length is $\sqrt{|U|(|U|-1)}\le|U|-1/2$. Its distance to the center is at most $1/\sqrt b$. The basic edge costs at most $1/4$. Each leaf therefore saves at least $1/4$ from the cost of producing all its letters at the origin. There are at least $d/(8b)$ leaves. The extra occurrences cost at most $2h/\sqrt b$. With the mask included, every star costs at most

$$
d-d/(32b)+2h/\sqrt b+F.
$$

The last hypothesis on the mask refers to the sum of the displayed shared-label costs at these sites. It does not change the number of network types. Taking limits is legitimate since the network list is finite, and multiplication by a fixed mask is linear.

By ZR Lemma 2.3, for every positive n we have a prime-field array supported on at least half of $\Omega^n$ and nowhere else, with a grouped network expansion. ZR Proposition 2.4 bounds its normalized price per copy by the preceding display plus $W_d H_b/w+o_n(1)$. The error tends to zero at fixed parameters. In particular joint vertex tables across copies of the same network are allowed. We will lower-bound the price of this same array.

### Comparing actual and ideal entropy increments

Take the uniform law on its actual support. By the [retention argument](../sparse-table-screening/README.md#2-entropy-after-errors-and-field-transfer), for every J,

$$
H((X_J)^n)\ \ge\ nw(k(J)-D_0)-1,\qquad H(X^n)\le nw(r+\rho).
$$

Indeed the original entropy is at least $n\log M-1$. Given the observed letters, use conditional weights $1/(2q^{r-k(J)+\eta})$ for each compatible nonexceptional word and $1/(2q^{r+\eta})$ for each exceptional word. These weights sum to at most one. The possible nonintegrality of the power bounds does not affect the weights. The expected number of exceptional words among n slots is at most $2n/d^2$ by domination by twice the uniform product law. The extra cost per exception is $k(J)w\le rw$. This gives the displayed bounds.

Sort the $G_i$ decreasingly. On prefixes J of this order the ideal increments are the successive differences of $k(J)$. They equal one on the first half of the positions within each group, and zero otherwise. The actual entropy increments divided by nw also lie in $[0,1]$. Let $x_i$ denote ideal minus actual in sorted order. Every partial sum is at most $D_0+1/(nw)$ and the last is at least $-\rho$.

By the finite **clipping** lemma, for the sorted heights $z_i$,

$$
\sum_i x_i z_i
\le T(2D_0+2/(nw)+\rho)+\sum_i (|z_i|-T)_+ .
$$

To see the bound, clip each height to $[-T,T]$, add T, and apply summation by parts to the resulting nonnegative decreasing sequence. Undoing the shift uses the lower bound on the terminal sum. Only the comparison is clipped. The actual price inequality still uses Gaussian heights. The tail contribution after expectation and multiplication by $\sqrt{2\pi}$ is at most $2d e^{-T^2/2}$ by integrating $|G_i|\mathbf1[|G_i|>T]$.

The ideal ordered sum, in the same units, is at least $d-\pi g/4$ by the median estimate of ZR Lemma A.1 applied to each group. ZR Theorem 5.1 lower-bounds the price by the actual ordered sum for the uniform law of the support. Compare with the upper bound and let $n\to\infty$ to obtain (3). The truncation avoids multiplying every unit of entropy loss by the maximum of d Gaussian heights.

## 4. One shared additive test

Use $g=1$. Take the additive test from [the screening proof](../sparse-table-screening/README.md#1-a-filter-with-a-small-cost-at-every-three-part-partition), of range $P\le p d^2 R$ where p is the alphabet characteristic. At most $M/d^2$ extraneous entries survive. Thus $\eta=0$ and $\rho=\log_q(1+d^{-2})$ suffice.

The additive test costs **one** P-valued shared label on all vertices, even for an unbounded number of leaves. In characteristic different from p use characters over the algebraic closure. In characteristic p, for one prime-field constraint, if the local residues have integer representatives $a_v$, use

$$
-t^{-(p-1)}\sum_{j\in\mathbb F_p}
(1+jt)^{p-1}\prod_v(1+jt)^{a_v}.
$$

Assign the common scalar to the center. By the power-sum calculation in the companion, the expression has a removable singularity and evaluates at zero to the indicator that $\sum_v a_v$ vanishes modulo p. Multiplication over constraints gives border rank at most P. This argument applies unchanged to a constraint involving only a subset of the vertices. It works also for the linear tests over extension fields below by expanding them in a basis over the prime field.

At most $1+m$ sites of norm at most $1/\sqrt b$ are involved. The exponential moment bound for Gaussian maxima, which does not require independence, gives the admissible cost

$$
F=\frac{\sqrt{4\pi\ln(1+m)}}{\sqrt b}\log_q P.                    \tag{4}
$$

Paying the full price of the test on each leaf separately would lose the stronger error guarantee.

### Deducing Theorem 1

Take $T=\sqrt{2\ln(4096 b)}$. For the first assertion choose $b=\lfloor cB\rfloor$ with c a sufficiently small absolute constant. It grows, is at most $d-h$, and the following terms in (3), as fractions of $d/b$, can be made arbitrarily small by choosing c small and d large. Their bounds are

$$
\frac{\pi b}{4d}=O(c),\quad
\frac{2h\sqrt b}{d}=O(\sqrt c),\quad
\frac{W_d H_b b}{wd}=O(c).
$$

The last estimate uses $h\le d/2$. The Gaussian tail costs exactly $d/(2048b)$ in (3). For $\theta\le1$ use the following sharper bound on the entropy loss in place of both Gaussian terms of (3). It is convenient here because $g=1$.

**Mean information across a half cut.** For any law on d coordinates and an independent uniform r-subset J, the Gaussian entropy lower bound at the standard sites is at least

$$
\frac{d-a_d}{r}\left(2\,\mathbb E_J H(X_J)-H(X)\right),
\qquad 0\le a_d\le\pi/4.                                          \tag{5}
$$

Here $d-a_d$ is $\sqrt{2\pi}$ times the expected sum of the r largest heights. Indeed, the random ordering is independent of the sorted heights. In a uniform random ordering, the expected conditional entropy increments are nonincreasing. To compare two consecutive increments, condition the later letter on one less predecessor, then exchange their positions. Conditioning cannot increase entropy. On each half the expected heights and expected increments are therefore similarly sorted. Their scalar product is at least the product of their sums divided by r, by summing nonnegative pairwise differences in the two sequences. The sums of the expected heights in the two halves, multiplied by $\sqrt{2\pi}$, are $d-a_d$ and $-(d-a_d)$. This proves (5). Its parenthesis is the mean mutual information across a half cut.

Apply (5) to the grouped array from the transfer. Since $k(J)=r$ at every half cut, the entropy estimates show that in (3) the last two terms together may be replaced by $2(2D_0+\rho)$. This is bounded by an absolute constant when $\theta\le1$. As $d/b\ge 1/c$, we can make the resulting fraction of $d/b$ arbitrarily small.

If the wire condition fails then $\log_q s=\Omega(\sqrt b)$. Otherwise, whenever the listed error terms and entropy loss together are below $d/(64b)$, (3)–(4) force

$$
\log_q P=\Omega\left(\frac d{\sqrt{b\ln(1+m)}}\right)
=\Omega(\sqrt b).
$$

Passing from P to R costs only $1+2\log_q d$ in the logarithm.

For (1), take a **fixed** integer $b\ge 16(1+4A)^2$. The wire condition follows from $s\le q^{2A}$, and $T$ is fixed. Now $W_d H_b/w=o(d/b)$. Choose $\epsilon_A$ so small that $2\epsilon_A\sqrt b+2\sqrt{2\pi}Tb\epsilon_A<1/256$. All the errors just discussed, other than F, sum to less than $d/(64b)$ eventually. Hence $\log_q R=\Omega_A(d/\sqrt{\log d})$.

## 5. Only one-hot inputs are needed

**Theorem 2.** Both conclusions of Theorem 1, with adjusted constants, hold with M and E measured directly on the table $A(x)=P(x^{[d]})$ of a polynomial of degree at most $d+h$. Thus no conditions on inputs with an empty block are needed. This includes the closure of the all-present evaluation tables of size-s degree-bounded circuits. Both hits and extraneous entries now concern actual nonzero values on the promise. For a Boolean-valued target and circuit they are true positives and false positives.

Here is a reduction that also works for the product of groups used in (3). Fix a word z and put

$$
A_{S,z}(x)=\sum_{J\subseteq S}(-1)^{|S|-|J|}A(x_J,z_{[d]\setminus J}).
$$

Then $A=\sum_S A_{S,z}$ by subset inversion. Under uniform z the expected number of nonzeros of each individual summand inside this definition, counted over all x, is $|\operatorname{supp}A|$, since independently uniform x and z give a uniform hybrid. Choose z such that

$$
\sum_S|\operatorname{supp} A_{S,z}|\le3^d MR .
$$

The finite **anchor** lemma proves this selection and the following bounds. Every hit belongs to at least one of these supports. Choose S with at least $M/2^d$ hits. Its parameters satisfy

$$
\theta'\le\theta+d/w,\qquad R'\le 6^d R .
$$

Write $t=d-|S|$. The component ignores t letters. Inside each nonempty cylinder of this kind at most a $q^{-t/2}$ fraction lies on C. Indeed, if u positions are omitted from a single group, there are at most $q^{\max(0,u-L/2)}\le q^{u/2}$ valid completions there. Multiplying the bounds gives

$$
t\le 2\log_q R'\le 2\log_q R+2d(\log 6)/w.                       \tag{6}
$$

Now substitute into P as follows. At $i\notin S$ use the constant vector $e_{z_i}$. At $i\in S$ use the affine vector

$$
e_{z_i}+\sum_a X_{i,a}(e_a-e_{z_i}).
$$

Multiply the result by $\prod_{i\notin S}\sum_a X_{i,a}$. The resulting polynomial has size at most $s+O(d)$, degree at most $d+h+t$, and mixed difference exactly $A_{S,z}$. The map on tables is linear for fixed S and z, so the reduction applies to the stated closure. The support estimates choose S and z for the limiting table. They need not hold on the approximating tables.

For (1), argue by contradiction with $\log_q R\le c_A d/\sqrt{\log d}$ for a sufficiently small constant. Then $t=o(d)$, $d/w=o(d/\sqrt{\log d})$, and increasing A by one absorbs the overhead. Use (1) at this larger exponent and halve its permissible degree and hit-loss constants.

For the first conclusion, suppose along a subsequence that $\log_q(sR)=o(\sqrt B)$. Use the same $b=\lfloor c B\rfloor$ as before. The extra term $t\sqrt b/d$ tends to zero by (6), $B\le d$ and $B\le w/(\log d)^{3/2}$. The mean-information loss from the increase in $\theta$ is $O(d/w)=o(d/b)$. The extra cost from $6^d$ in (4) as a fraction of $d/b$ is $O(\sqrt{b\ln(1+m)}/w)=o(1)$. The basic wire condition holds. Hence the same contradiction follows. All choices can use a single sufficiently small c.

This component selection is needed in the presence of errors. For instance a table that accepts every completion of every punctured codeword can be independent of one letter. Its *full* anchored difference then vanishes for every choice of z, although it has all hits and only a factor q of support inflation.

## 6. Scope

The assumption on the circuit's output degree is substantive. The [Boolean obstruction](compiler.md) gives a linear-size Boolean circuit with these prescribed input values and an efficient higher-degree arithmetic implementation in characteristic two. Thus one cannot transfer this proof to general Boolean circuits by asserting that an inexpensive low-degree arithmetic extension always exists. No relativized, algebrized or Boolean natural-proof conclusion follows.

The ordinary formal lower bound at zero excess is unconditional in the mathematical sense and depends on the cited results, including spectral machinery in a recent preprint. The circuit expansion, Gaussian inequalities and complexity consequences have not been entirely mechanized.

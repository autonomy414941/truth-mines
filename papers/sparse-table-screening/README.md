# Arithmetic circuit lower bounds with missing and spurious monomials

2026-12-30 · [Four finite Lean lemmas](../../TruthMines/Results/SparseTableScreening/README.md) · [Exact small tests](check.py)

## Result

How many nonzero entries must an unrestricted arithmetic circuit produce outside the Nisan–Wigderson support if it keeps even half the intended entries? In the large-alphabet regime, a polynomial-size circuit must produce at least

$$
q^{\,d/2+(1/2-o(1))\sqrt d}
$$

such entries. There is no bound on cancellation, on intermediate degrees, or on the values of nonzero coefficients. This is a lower bound for formal polynomials over every field. It does not apply to agreement only as a function on a Boolean cube.

The closest result used here is [Zhu and Ren, version 2](https://arxiv.org/abs/2612.29936v2), abbreviated ZR below. They prove the exact-support result, including arbitrary nonzero weights, and develop the tensor-price machinery we use. Their Proposition 8.2 counts spurious entries **inside a circuit expansion before the final sum** for an exact answer. Here the **final output** may be wrong. We prove an error-size tradeoff by filtering the final support and controlling the entropy of the filtered table under field transfer. Priority beyond the sources checked has not been established.

### Precise statements

All logs are base two unless marked ln. Let d=2r≥4, let q be a prime power, and put w=log q. In the main example d≤q. In d blocks of q variables take the coefficients of the monomials

$$
\prod_{i=1}^d X_{i,x_i},\qquad x\in\mathbb F_q^d.
$$

Write Y for this coefficient table. The circuit uses s binary additions, subtractions and multiplications, with free affine inputs and arbitrary fan-out. Even membership in the Zariski closure of the projected size-s outputs over the algebraic closure of the computation field suffices. We use s≥1 since an affine input alone has zero table.

Let C be an affine subspace over the prime subfield of the alphabet, projecting bijectively onto every set of r coordinates. In particular take all evaluation words of polynomials of degree below r at d distinct points of the alphabet field. This example satisfies the projection condition by interpolation. The computation field need have no relation to the alphabet. Define

$$
M=|\operatorname{supp}Y\cap C|=\tau q^r>0,\quad
E=|\operatorname{supp}Y\setminus C|,\quad R=1+E/M .
$$

**A. Projected, large alphabet.** As d tends to infinity through even values, suppose $d\sqrt{\log d}=o(w)$ and $\sqrt{\log d}\log(1/\tau)=o(w)$. Then

$$
\boxed{\quad sR\ \ge\ q^{(1/2-o(1))\sqrt d}.\quad}                 \tag{1}
$$

This includes every fixed positive hit fraction and even $\tau\ge 2^{-O(d)}$ in this range. For instance, keeping at least half the intended monomials and adding at most $q^{r+\sqrt d/4}$ outside them requires $s\ge q^{(1/4-o(1))\sqrt d}$. No accuracy at all is required of coefficients off the displayed set-multilinear table.

**B. Full output, all growing degrees.** Suppose $d\le q$, $\tau\ge 1/2$, and the whole output is the set-multilinear polynomial with table Y, or this polynomial belongs to the full size-s closure. As d grows put

$$
D=\min\{d,w/\sqrt{\log w}\}.
$$

Then

$$
\boxed{\quad sR\ \ge\ q^{(1/50-o(1))\sqrt D}.\quad}                \tag{2}
$$

In particular, if the total number of nonzeros is at most polynomially many times M, the size is superpolynomial in dq. The same conclusion holds when the entire degree-d component equals this polynomial. The smaller-alphabet claim does not allow arbitrary extra terms of degree d.

**Concrete family.** Allow every word at Hamming distance at most $\lfloor \beta\sqrt d\rfloor$ from C, for fixed $0<\beta<1/2$. With nonzero weights on all codewords and arbitrary weights on the remaining allowed words, the support ratio is at most $\sum_{j\le \beta\sqrt d}\binom dj(q-1)^j\le q^{(\beta+o(1))\sqrt d}$ in A. The projected lower bound is $q^{(1/2-\beta-o(1))\sqrt d}$. For unit weights on the entire neighborhood the coefficient predicate is explicit. For large d the radius is below half the minimum distance. For example one can solve for a locator of degree at most the radius and a numerator of degree less than r plus the radius, testing the recovered quotient and the number of mismatches. The lower bound allows adversarial selection of the extra monomials as well.

## 1. A filter with a small cost at every three-part partition

Write $q=p^m$ with p prime. Use a linear map over $\mathbb F_p$ with kernel the direction subspace of C and subtract the value on one codeword. This gives an affine syndrome $\sigma$ with zero set exactly C. It is a sum of single-block functions and a constant. Let $P=p^h$ be the least power with nonnegative exponent such that

$$
P\ge\max(1,d^2 E/M).
$$

The finite **screen** lemma gives a linear map L to h prime-field coordinates with at most E/P of the E spurious entries mapping to zero. Indeed each nonzero syndrome passes a random test with probability 1/P. This needs no independence across positions. Define

$$
H(x)=\mathbf 1[L\sigma(x)=0],\qquad Y'=Y\odot H .
$$

The entrywise product retains M correct-support entries and at most M/d² others. Also $P\le p d^2 R$. Here P measures a multiplicative cost in the size parameter. Its logarithm to base q exceeds $\log_q R$ by **at most** $1+2\log_q d$.

For any ordered partition into three parts, including an empty part, split $L\sigma$ as the sum of three vector-valued functions, one per part. Include the offset in one of them. The test has border tensor rank at most P across this partition, over every computation field.

* If the characteristic is different from p, a primitive p-th root of unity in the algebraic closure gives the ordinary character expansion with P terms. This includes characteristic zero.
* In characteristic p take nonnegative representatives a,b,c for one coordinate of the three partial syndromes. The polynomial
  $$
  -\sum_{j\in\mathbb F_p}(1+jt)^{p-1+a}(1+jt)^b(1+jt)^c
  $$
  has zero coefficients below degree p−1 and coefficient $\mathbf1[p\mid a+b+c]$ there, by the finite **leading** lemma. Indeed power sums below p−1 vanish and the sum at p−1 is −1. Lucas's theorem gives $\binom{p-1+a+b+c}{p-1}$ modulo p. Divide by $t^{p-1}$ and specialize at zero. The quotient is polynomial entrywise, and for nonzero t it is a sum of p separated products. Multiplying the h formulas with the same parameter proves the P bound by Zariski closure. The empty product is the constant one.

By ZR Lemma 3.2, each projected output is a sum over at most $3^d$ ordered partitions with all three part sizes at most r, each summand a sum of at most s separated three-factor products. In brief, follow the unique child receiving more than half the blocks in the product rule for the selected coefficients. At the first multiplication where both children receive at most half, group all paths by the gate and the assigned sets of blocks. The accumulated outside function contains fewer than half the blocks, and the two child functions depend only on their own blocks.

Multiplying each summand by the same H puts $Y'$ in the closure of this **network sum** with common label size $sP$ per partition. For ordinary sums this follows from the preceding border decompositions by taking their simultaneous limit. Then use continuity of multiplication by fixed H to handle the projected closure. There is no claim that one can compute a general coefficientwise product by a size-$sP$ arithmetic circuit.

## 2. Entropy after errors and field transfer

Set $\Omega=\operatorname{supp}Y'$ and let B be its off-code subset. For any $n\ge1$, ZR Lemma 2.3 supplies an array $Z_n$ over a prime field supported on at least half of $\Omega^n$ and nowhere else. We will also use its network expansion as priced by ZR Proposition 2.4. Crucially, the support may contain **no** fully correct tuple, since even a small error fraction can dominate many independent copies.

Take the uniform law on the actual support of $Z_n$. Each probability is at most $2/|\Omega|^n$. For a set J of coordinates let $k=\min(|J|,r)$. The projection to J has at most $u=q^{r-k}$ correct preimages per observation in Ω. For $k<r$ complete J to r coordinates, and for $k=r$ use any r of them. Bound the total number of erroneous letters in Ω by $v=q^r$. Apply the finite **retention** lemma to this projection, converting nats to bits. It gives

$$
H((X_J)^n)\ \ge\ nk w - n\lambda - 1,\qquad
\lambda = \log(1/\tau)+1+2r w/d^2 .                              \tag{3}
$$

Here $(X_J)^n$ denotes the n observed copies with their possibly dependent distribution. For clarity, given each observation allocate probability $1/(2u)$ to each compatible correct word and $1/(2v)$ to each erroneous word irrespective of its observation. The product of these conditional subprobabilities bounds the entropy loss by the coding inequality. The expected number of erroneous coordinates is at most $2n/d^2$ by domination by twice the uniform law. The original entropy is at least $n\log|\Omega|-1$. This proves (3). At the terminal prefix we also have the upper bound

$$
H(X^n)\le n(rw+\rho),\qquad \rho=\log(1+d^{-2}).                   \tag{4}
$$

Both estimates concern the actual uniform support. Weighting only valid positions of a tensor with extra entries would be unsound, even for an all-ones matrix.

## 3. The price comparison with a loss term

This section specifies exactly how the comparison in ZR changes. Its external inputs are ZR Theorem 2.1, Lemma 2.3, Proposition 2.4, Theorems 5.1 and 6.1, and the geometry of Lemmas 6.3, 7.1 and A.1. We use the uniform-support entropy inequality and the subgroup equality with the normalizations in that paper. We do **not** apply its exact-support lower bound to the erroneous table.

For a finite cloud of sites L and a standard Gaussian vector g define

$$
W(L)=\sqrt{2\pi}\,\mathbb E\max_{x\in L}\langle g,x\rangle,\qquad
W_d=\sqrt{2\pi}\,\mathbb E\max_{1\le i\le d}g_i\le\sqrt{4\pi\ln d}.
$$

The range of the heights multiplied by $\sqrt{2\pi}$ has expectation $2W(L)$. In the spectral price comparison a common label of size S shared among sites L costs $W(L)\log S$. A sum of M networks at the same outputs costs at most the maximum of their costs plus the output width times $\log M$. Local contractions are free.

### Share maps

Use the median construction of ZR §6 on each letter, identifying the alphabet with a cyclic group of order q for this construction only. This identification is independent of the linear test. Place the shares of letter i at sites $e_i-e_j$ for $j\ne i$, with repetitions. The recovery threshold is

$$
h_i=g_i-\operatorname{median}_{j\ne i} g_j,\qquad W_{\rm out}=2W_d .
$$

The r-th largest of $d-1$ heights is a maximum over r-subsets of their minimum. Realize maximum by sending the same symbol to each child and minimum by splitting the symbol into a uniformly random tuple with the given sum. Use fresh shares at every leaf. Consequently every observed set of shares either determines its input or has a law independent of that input. The map at each block sends a letter to the unweighted sum of all share tuples in its fiber. All fibers have equal size and distinct letters have disjoint fibers. This last fact prevents cancellation in every computation field.

For fixed g, order the output sites by descending height, breaking ties consistently. For a prefix, let J be the qualified letters there. The entropy of that prefix of the encoded $Z_n$ is

$$
n\,b_{\rm prefix} + H((X_J)^n).
$$

Indeed, given the letters, the compatible shares are uniform independent choices in the respective fibers, including across copies. Their conditional entropy is n times a one-copy contribution $b_{\rm prefix}$ independent of the letters. Observed shares carry exactly the information of the qualified letters. Uniformity of the encoded support follows from equal fiber sizes.

Write B₀ for $\sqrt{2\pi}$ times the expected height-weighted sum of increments of $b_{\rm prefix}$ in this order. In the ideal comparison with all codewords the increments from the letters contribute $w\sqrt{2\pi}\,\mathbb E\,\mathrm{Top}_r(h)$, where $\mathrm{Top}_r$ sums the r largest entries. The first r qualifications each contribute w bits. For the actual support, (3) bounds the deficit on each proper prefix by $n\lambda+1$. Summation by parts multiplies this by the range of heights. At the final prefix the entropy difference is independent of g and the expected least height has multiplier $-W_{\rm out}$. Use (4) here, an **upper** bound. By ZR Theorem 5.1 the encoded price is at least

$$
n\left(B_0+w\sqrt{2\pi}\,\mathbb E\,\mathrm{Top}_r(h)\right)
-W_{\rm out}\left(2n\lambda+2+n\rho\right).                         \tag{5}
$$

For the upper bound, put the three vertices of partition ν at a triple of sites $Y_\nu$ chosen separately for that partition, and write $z_i$ for the vertex of block i. The cost per copy of the network of this type is at most

$$
B_0+w\sqrt{2\pi}\,\mathbb E\sum_i\max(h_i,\langle g,z_i\rangle)
     + W(Y_\nu)\log(sP).
$$

To see this, the array of each share map including its input index is a subgroup indicator. Apply the exact subgroup price formula of ZR Theorem 6.1 to that map. The input letter becomes known at the first of its input site and the qualifying share set, giving the maximum term. The conditional contribution remains B₀. Contract the input against its vertex table and charge one shared label. For repeated copies of a given partition, the bound scales by the number of copies, since even jointly chosen vertex tables can be contracted locally.

By ZR Proposition 2.4, grouping equal network choices in the prime-field transfer costs at most $O(\log(n+1))$ beyond n times the maximum per-copy bound plus $nW_{\rm out}d\log 3$. The constant here may depend on the fixed networks. Take $n\to\infty$ first at fixed d, q, s. Comparing to (5), cancelling B₀ and dividing by nw yields

$$
\min_\nu\left(G(z^\nu)- W(Y_\nu)\log_q(sP)\right)
 \le \frac{2W_d}{w}\left(d\log 3+2\lambda+\rho\right),            \tag{6}
$$

where $G(z)=\sqrt{2\pi}\,\mathbb E\,\big[\mathrm{Top}_r(h)-\sum_i\max(h_i,\langle g,z_i\rangle)\big]$. The extra price for robustness is explicit. Nothing requires a size bound for a regrouped tensor power of the circuit.

### Geometry and size

Let $\mu=d^{-1}\sum e_i$. For each triple with parts $B_j$ of proportions $p_j\le1/2$ let $f_j=d^{-1/2}\sum_{i\in B_j}(e_i-\mu)$. ZR Lemma 7.1 supplies points $y_j\perp\mu$ of width one with $\max_j\|y_j\|\le1$ and

$$
\sum_j\langle f_j,y_j\rangle\ge 1/2,\qquad
\sum_j p_j\|y_j\|^2\le1/4.
$$

Use the three sites $t y_j/\sqrt d$ with $0<t<\sqrt d$. Empty parts cause no problem. In ZR Lemma 6.3 the linear term in G is at least $t(d-a_d)/(2(d-1))$, where $a_d\le\pi/4$ by ZR Lemma A.1. The quadratic loss is at most $t^2/(8(1-t/\sqrt d))$. Inserting these inequalities in (6) gives the finite comparison

$$
\frac{\log_q(sP)}{\sqrt d}
 \ge \frac{d-\pi/4}{2(d-1)}
 -\frac{t}{8(1-t/\sqrt d)}
 -\frac{2W_d}{tw}\left(d\log 3+2\lambda+\rho\right).              \tag{7}
$$

Under A the coefficient of $1/t$ in the last term tends to zero, since $\lambda=\log(1/\tau)+1+w/d$. Take t equal to the square root of that coefficient. Replacing P by R costs at most $(1+2\log_q d)/\sqrt d=o(1)$ on the left. This proves (1).

## 4. Shortening with errors

Retain k even blocks. Split the omitted blocks equally into J (to pin) and L (to erase). If there are no omissions use the same argument with one bin. Sort the M hits and E errors by their symbols on J. The finite **pinning** lemma gives a bin with

$$
M'\ge M/(2q^{|J|}),\qquad E'/M'\le 2E/M.
$$

Set each J-block to the corresponding unit vector. Assign independent generic scalars over the algebraic closure to the variables in the L-blocks. Each nonempty fiber over the retained letters gives a nonzero polynomial in these scalars, since distinct original words have distinct erased monomials after pinning. A common specialization keeps all of them nonzero because the algebraic closure is infinite. Using ones indiscriminately could cancel a true coefficient against a false one. The specialization respects the full closure by continuity and sends affine inputs to affine inputs.

On the retained coordinates the projected pinned code is again an affine prime-subfield code. Every set of k/2 retained positions together with J has size r and determines the word bijectively. In particular the M′ hits remain distinct, the hit fraction is at least 1/4, and the new ratio is ≤2R. No projection of the spurious entries can create more than E′ spurious positions.

Put $A_0=\sqrt{4\pi\ln 2}$. Choose the largest even $k\le\min(d,w/(32A_0\sqrt{\log w}))$. Then k grows, $k\ge(1/(32 A_0)-o(1))D$ and $kW_k/w\le1/32$ for large d. Use (7) at k with $t=1$. The extra $\lambda,\rho$ terms cost $o(1)$ since $\lambda\le3+w/k$. Accounting for the change from the test range to the original R gives

$$
\frac{\log_q(sR)}{\sqrt k}
  \ge \frac38-\frac{\log 3}{16}-o(1).
$$

The constant divided by $\sqrt{32 A_0}$ exceeds $1/50$, proving (2). If just the homogeneous component of degree d is specified, extract all degrees through d at each gate by truncated multiplication. The size overhead $O((s+1)(d+1)^2)$ in total changes the normalized logarithm by $o(1)$ since $d\le q$. Taking the homogeneous component is linear and also respects the full closure.

## 5. Verification and scope

The Lean files verify the finite hash, degeneration, pinning and entropy inequalities. The circuit-to-network conversion, spectral and Gaussian input results and their combination above are external mathematics and paper arguments. In particular this is **not** an end-to-end Lean theorem about circuits. The use of ZR is as a mathematical preprint. The argument does not assume a complexity-class separation.

The script checks 4,031 prime-field triples for the degeneration, 2,115 repeated-syndrome lists, 118,028 survivor sets using integer inequalities equivalent to the entropy bounds, and 69,904 hit/error profiles. It also checks 480 shortenings over a seven-letter alphabet, each with a negative control for the all-ones shortcut. Finite tests do not substitute for the asymptotic comparison.

The method detects a rare structured coefficient pattern and uses formal polynomial multiplication. A Boolean gate on bits has no obligation to compute the intended formal polynomial, since higher powers collapse on Boolean inputs. Agreement as a function, a general oracle gate and Boolean counting in primary input length are not captured by the formal coefficient extraction. No inference to NP versus P/poly or claim to overcome relativization, algebrization or the natural-proofs barrier for Boolean circuits is intended.

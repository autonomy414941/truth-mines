# The whole unramified image, including classes of higher order

## Theorem 13

Use [Theorem 8](propagation.md) and [Theorem 11](unramified-span.md). Let $\mathcal K_N$ be the normalized determinant classes at layer $N$ passing all the cyclotomic root tests there. Thus the abelian quotient is trivialized, but proper subgroups may detect an error. Let $\mathcal E_N$ be the subgroup obtained at $N$ from products (11.1) satisfying both tests of Theorem 11 **through the entire tower**. The polynomials, exponents and finite sets may vary. For every $N\ge1$,
$$
 \boxed{\begin{aligned}
 \mathcal E_N&\simeq\bigoplus_{k=1}^{N-1}
       (\mathbb Z/p^{N-k})^{(p-1)(\varphi(p^k)-1)},\\
 \mathcal K_N/\mathcal E_N&\simeq
       (O/p^N O,+)\ \oplus\ (\mathbb Z/p)^{(p-1)N(N-1)/2}.
 \end{aligned}}
$$
In particular the logarithm to base $p$ of the index is $(p-1)N(N+1)/2$. After removing the value at the origin, **multiplication by $p$ puts every class into the Euler image**. The Euler image itself generally has higher exponent.

For $p=11,r=1$ the motive of [Theorem 12](hyperelliptic.md) with $B\ge N$ realizes every element of $\mathcal E_N$ by actual unramified omissions for **each fixed twist** $n\ge8$. At most $10N(N-1)/2$ places on each side suffice. For a target with earlier nontrivial layers these sets may depend on the twist. The stronger simultaneous assertion at the first failure is Theorem 12.

## 1. Linear conditions at every digit

A class in $\mathcal K_N$ is a function $D$ in the class $\mathcal L$ of Theorem 8 taken pointwise modulo $p^N O$. After subtracting $D(0)$, use an integral representative vanishing at 0. For $h\ge0$ and $u\in\mathbb Z_p^\times$ define $F_{a,h}$ by
$$
 D(p^h u)=p^h\sum_{a=1}^{p-1}
        \frac{\zeta^{au}-1}{\pi}\,F_{a,h}(u).
$$
The displayed basis of $O$ depends only on $u\bmod p$. Consequently the functions $F_{a,h}$ take values in $p\mathbb Z_p$ and satisfy
$$
 F_{a,h}(u)-F_{a,h}(v)\in p^{j+1}\mathbb Z_p
      \quad\text{if }u\equiv v\bmod p^j,\quad j\ge1.
$$
Conversely any independent family of such functions defines a $D\in\mathcal L$ vanishing at 0. For arguments with unequal valuations or unequal leading digits this follows from the individual divisibilities. At layer $N$ the $h$th family is taken modulo $p^{N-h}$, so only $0\le h\le N-2$ matters.

For each $F=F_{a,h}$ and each $1\le k<N-h$ let $u^-$ be the least nonnegative representative modulo $p^{k-1}$ of $1\le u<p^k$ prime to $p$, putting $F(0)=0$ for the parent at $k=1$. Define the moment
$$
 J_k(F)=\sum_{\substack{1\le u<p^k\\ p\nmid u}}
         u\,\frac{F(u)-F(u^-)}{p^k}\bmod p .
 \tag{13.1}
$$
These are additive and independent of the representative of the class. We claim that the exact tests for the Euler image are
$$
 D(0)=0\bmod p^N O,\qquad J_k(F_{a,h})=0
 \quad\text{for all }a,h,k\text{ in the ranges above}. \tag{13.2}
$$

## 2. Necessity

For an Euler quotient the obstruction vanishes at zero by Theorem 11. For a positive integer $u$ prime to $p$, equation (11.6) and the integral basis give
$$
 F_{a,h}(u)=\sum_{s\ge0}
    \operatorname{Tr}_{K_s/\mathbb Q_p}(\xi_s^{-u}\ell_s),\qquad
 \ell_s=\log U_{a,h}(\xi_s).
$$
The tail starting at $s\ge2$ converges by the integrality of the projected logarithms (11.4). For $s\ge2$ choose a polynomial $Y_s$ representing $\operatorname{pr}_s\ell_s$, and for $s=1$ choose one representing $\ell_1$. In each case take integral coefficients. We have $Y_s'(1)\equiv0\bmod p$ by (11.5). For $l\ge0$ write
$$
 [Y]_l(u)=\sum_{i\equiv u\bmod p^l}[X^i]Y.
$$
The summand with index $s\ge1$ is $p^s[Y_s]_s(u)-p^{s-1}[Y_s]_{s-1}(u)$. For $s\ge2$ the discarded invariant part has zero trace after multiplication by $\xi_s^{-u}$.

Fix $k\ge2$. In $F(u)-F(u^-)$ the terms with $s<k$ cancel. Dividing by $p^k$ and reducing modulo $p$ leaves just the difference between the values at $u,u^-$ of
$$
 [Y_k]_k-[Y_{k+1}]_k .
$$
Every parent value occurs $p$ times with the same weight modulo $p$ and therefore contributes zero to the weighted sum. The other terms give $Y_k'(1)-Y_{k+1}'(1)=0\bmod p$. For $k=1$ the same answer follows since $F(u)$ modulo $p^2$ equals a constant plus $p([Y_1]_1(u)-[Y_2]_1(u))$. The constant is divisible by $p$ as $F(u)\in p\mathbb Z_p$. Its contribution after division vanishes by $\sum_{u=1}^{p-1}u=0\bmod p$ for odd $p$. This proves necessity.

## 3. Sufficiency and arithmetic realization

Proceed by induction on $N$. For $N=1$ the condition at the origin suffices. For a higher layer project the target to $N-1$, where (13.2) still holds, and use the induction hypothesis to find an Euler product through that layer. It has the required tests over the entire tower, so subtracting it leaves a target satisfying (13.2) and zero through $N-1$.

For this remaining target, $F_{a,h}$ is pointwise divisible by $p^k$ with $k=N-1-h$. Its reduction after division by $p^k$ is the vector $c_{a,h}$ of Theorem 11. In (13.1) the sum of the parent terms vanishes modulo $p$ by repetition, or by the zero convention at $k=1$. Thus (13.1) at this last digit is exactly (11.2). The construction of Theorem 11 realizes the remainder by a product satisfying the two tests in the entire tower. This proves sufficiency.

In the arithmetic case fix $n\ge8$ first. At each inductive step apply Theorem 12 to the remainder, always using the same curve and tower. Each step allows arbitrary avoidance of a finite set of primes, so no place need occur twice. Summing the bounds for layers 2 through $N$ gives the stated number of places. The products use valuations in one fixed completion and actual ratios of nonzero $L$-values. Their unramified local two-term complexes have the same relative determinants in the convention of Theorem 6, §5.

## 4. The groups

At each $a,h,k$ the new increments $(F(u)-F(u^-))/p^k$ with $u\ne u^-$ are independent elements of $\mathbb Z/p^{N-h-k}$. This follows by assigning values successively down the residue classes, exactly as in the proof of Theorem 8. There are $p-1$ increments for $k=1$, and $\varphi(p^k)-\varphi(p^{k-1})$ for $k\ge2$. Each moment is surjective onto $\mathbb F_p$ because all its nonzero-index weights are units. The constant function $D(0)$ is an independent coordinate. This gives the asserted quotient directly, with $(p-1)N(N-1)/2$ moment coordinates. The elementary factors of that quotient have **not** been subtracted termwise from the elementary factors of $\mathcal K_N$.

For the image, multiplication by $p$ identifies $p\mathcal E_N$ with $\mathcal E_{N-1}$ via pointwise multiplication of function representatives, since every element of $\mathcal E_{N-1}$ is the projection of a product over the entire tower. The order-$p$ subgroup including zero is precisely the kernel of projection to $N-1$, of rank $d_N=(p-1)(p^{N-1}-N)$ by Theorem 11. Thus the number of cyclic summands of order at least $p^j$ is $d_{N-j+1}$, for $1\le j\le N$. Taking successive differences proves the first formula.

In the pointwise inverse-limit topology, (13.2) at all levels describes the **closure** of the Euler products. We make no assertion that every limit is one finite product.

The [independent checks](checks/range.py) compute projected logarithms in cyclotomic power bases by taking powers and summing the ordinary logarithm series, with explicit precision for all divisions. They test every moment and diagonalize the resulting columns over a prime-power ring at $p=3,5,7,11$. For example a single central direction and valuation at $p=3$ with four remaining levels gives one factor of order 27, four of order 9 and twelve of order 3.

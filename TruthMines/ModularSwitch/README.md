# Switching copies in modular circuits with arbitrary accepting sets

## Question and scope

[Tomar, Theorem 3.40](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/inner-product-kronecker-lower-bounds.pdf#page=34) gives an exponential lower bound for a nonconstant test on the Hamming weight modulo $q$ against a depth-two modular circuit. The top accepting set in that theorem is a singleton or its complement. See the [author's paper page](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/) for versions. [Remark 3.4](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/inner-product-kronecker-lower-bounds.pdf#page=14) handles all accepting sets for a top modulus of six and a bottom modulus of three **except** the six cyclic intervals of length three. The [open question](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/inner-product-kronecker-lower-bounds.pdf#page=149) also asks about other moduli.

We aim to remove the accepting-set condition for an entire family of moduli. The bottom modulus is any power of a prime $p$. The top can have any powers of $p$ and one other prime $r$. Every single gate may use its own arbitrary accepting set. In particular the result includes all six intervals above. The related [Wittcop, Theorems 1.1–1.3](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits) concern the AND target. An AND can be isolated at one point. Here both values of the target can occur densely, and one needs to distinguish residues on the whole cube. This is a restricted modular circuit result. It leaves open bottom modulus six with top modulus six and the general constant-depth problem.

## Finite statement

Let $p,r$ be distinct primes, $P=p^a$, $L=r^b$, $m=p^c$, where $a,b\ge0$, $c\ge1$. The target on $n$ bits is $R(|x|\bmod q)$ for any nonconstant Boolean table $R$, where $q\ge2$ is coprime to $pr$. A bank of $s$ arbitrary affine forms modulo $m$ contributes a nonnegative integer weight per form according to an arbitrary table on its residue. Write $U(x)$ for the sum of the contributions. An arbitrary table on $U(x)\bmod PL$ gives the circuit output. Boolean bottom gates with arbitrary multiplicities are included, and signed weights can be reduced modulo the top modulus.

Set
$$
 D=(P-1)(m-1),\qquad J=Pm,\qquad t=J+D,\qquad H=\binom tJ .
$$
The [target bound](Main.lean), when $t(N+q)\le n$, is
$$
 m^N\le q(1+sm)^{(L-1)H}(m-1)^N.                                \tag{1}
$$
For fixed moduli and $b>0$, take $N=\lfloor n/t\rfloor-q$. Then $s$ is exponential in $n$. For $b=0$ the inequality is impossible for sufficiently large $n$. For $P=m=3$ and $L=2$ one gets $t=13$, $H=715$ and
$$
 3^N\le q(1+3s)^{715}2^N.
$$

## 1. Functions of a sum modulo a prime power

Over a field of characteristic $p$, any function of $\sum_i y_i\bmod p^a$ is a linear combination of products of functions of individual $y_i$, each product using at most $p^a-1$ indices. One proof uses the shift $T$ on functions on the cyclic group. Then $(T-1)^{p^a}=0$. Expand each $T^{y_i}=1+(T^{y_i}-1)$. Any term with at least $p^a$ differences vanishes because each difference is divisible by $T-1$. The remaining terms use at most $p^a-1$ inputs and can be expanded in their individual indicators.

Consequently a test of equality of two top sums modulo $P$ is a polynomial of degree at most $D$ over the $p$-element field in any switches entering the underlying bottom forms affinely. To see this, apply the observation to the difference of the two sums, and then again to each selected bottom form. No bound on $s$ is involved.

## 2. A collision on one layer suffices

Arrange $t$ copies of an input $z$ of length $N+q$. For a switch set $S\subseteq[t]$, keep the copies indexed by $S$ and set all other bits, including padding, to zero. Denote the resulting input by $z_S$.

Any polynomial $F$ of degree at most $D$ in the switches satisfies
$$
 \sum_{|S|=J} F(1_S)= F(0)                                      \tag{2}
$$
in characteristic $p$. Indeed a multilinear monomial of size $i\le D$ occurs $\binom{J+D-i}{D}$ times. Since $J$ is a power of $p$ and $D<J$, the coefficient of $X^D$ in $(1+X)^{J+D-i}=(1+X^J)(1+X)^{D-i}$ is one for $i=0$ and zero otherwise.

Record **only** the $H$ values $U(z_S)\bmod L$ with $|S|=J$. Suppose $z,z'$ have the same record. Apply (2) to the indicator of $U(z_S)=U(z'_S)\bmod P$. It equals one at the empty set, so at least one switch set on the selected layer gives equality modulo $P$ as well. At that switch set the two total sums agree modulo $PL$. Whatever the top table, the two answers must agree. Since every selected input has weight $J|z|$ or $J|z'|$, the record determines $R(J|z|\bmod q)$. The successful switch set can depend on both inputs. It is unnecessary to find a single good switch set for the entire cube.

## 3. Counting characters

Work now in an algebraic closure of the field of size $r$. Let $\zeta$ be a primitive $m$-th root of unity. Fix the $q$ padding bits within $z$ so their weight is $j$. Each bottom contribution on a fixed switch set is a linear combination of at most $m$ functions
$$
 x\mapsto \zeta^{u\cdot x},\qquad u\in(\mathbb Z/m)^N,
$$
by cyclic Fourier inversion. An arbitrary function of a single record entry lies in the span of at most $(1+sm)^{L-1}$ such frequencies, in a list independent of the function. This follows from §1 in characteristic $r$ by allowing each of $L-1$ slots the constant or any of the $sm$ frequencies. Products add frequencies. Since an arbitrary function of the entire record is a sum of products of single-entry functions, each shifted table $x\mapsto R(J(|x|+j)\bmod q)$ lies in a span using at most $(1+sm)^{(L-1)H}$ frequencies.

To see why so many frequencies are necessary, for $v\in(\mathbb Z/m)^N$ apply the functional
$$
 f\longmapsto \sum_{x\in\{0,1\}^N}(-1)^{|x|}\zeta^{-v\cdot x} f(x).
$$
A frequency $u$ contributes $\prod_i(1-\zeta^{u_i-v_i})$, zero if any coordinate agrees. Each frequency can therefore contribute for at most $(m-1)^N$ choices of $v$.

On the other hand, for every $v$ the functional is nonzero on **some** shift $j$. On the sequence $g(j)=R(Jj\bmod q)$, its values are the entries of $\prod_i(1-\zeta^{-v_i}T)g$ with $T$ the cyclic shift. The sequence $g$ is nonconstant because $J$ is coprime to $q$. Each factor preserves nonconstancy. Indeed if the result were constant, the first differences of the input would satisfy $h(j)=\zeta^{-v_i} h(j+1)$. Going around the cycle forces these differences to vanish unless $\zeta^{-v_i}=1$. In the latter case they are all equal, hence zero because $q$ is nonzero in this field. Taking the union over the $q$ shifts proves (1).

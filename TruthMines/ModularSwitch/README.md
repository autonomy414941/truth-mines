# Switching copies in modular circuits with arbitrary accepting sets

## Question and scope

[Tomar, Theorem 3.40](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/inner-product-kronecker-lower-bounds.pdf#page=34) gives an exponential lower bound for a nonconstant test on the Hamming weight modulo $q$ against a depth-two modular circuit. The top accepting set in that theorem is a singleton or its complement. See the [author's paper page](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/) for versions. [Remark 3.4](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/inner-product-kronecker-lower-bounds.pdf#page=14) handles all accepting sets for a top modulus of six and a bottom modulus of three **except** the six cyclic intervals of length three. The [open question](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/inner-product-kronecker-lower-bounds.pdf#page=149) also asks about other moduli.

We remove the accepting-set condition for an entire family of moduli. The bottom modulus is any power of a prime $p$. The top can have any powers of $p$ and one other prime $r$. Every gate can have its own arbitrary accepting set. In particular the result includes all six intervals above. The related [Wittcop, Theorems 1.1–1.3](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits) concern the AND target. For AND one can focus on just one exceptional point. In the present problem either output can have positive density. Comparisons between arbitrary pairs of inputs will allow us to work on the whole cube. This is a restricted modular circuit result. It leaves open bottom modulus six with top modulus six and the general constant-depth problem.

## Finite statement

Let $p,r$ be distinct primes, $P=p^a$, $L=r^b$, $m=p^c$, where $a,b\ge0$, $c\ge1$. The target on $n$ bits is $R(|x|\bmod q)$ for any nonconstant Boolean table $R$, where $q\ge2$ is coprime to $pr$. A bank of $s$ arbitrary affine forms modulo $m$ contributes a nonnegative integer weight per form according to an arbitrary table on its residue. Write $U(x)$ for the sum of the contributions. An arbitrary table on $U(x)\bmod PL$ gives the circuit output. Boolean bottom gates with arbitrary multiplicities are included, and signed weights can be reduced modulo the top modulus.

Set
$$
 D=(P-1)(m-1),\qquad J=Pm,\qquad t=J+D,\qquad H=\binom tJ .
$$
The bound in [modular_switch](Main.lean), when $t(N+q)\le n$, is
$$
 m^N\le (1+sm)^{(L-1)H}(m-1)^N.                                \tag{1}
$$
For $b=0$ the inequality is impossible when $N>0$. For $b,c>0$, put $B=(L-1)H$. The [integer form of the exponential bound](Main.lean) is
$$
 n \ge t\big((m-1)(k+m)B+q\big) \quad\Longrightarrow\quad s\ge 2^k.
$$
Indeed $m^{m-1}\ge 2(m-1)^{m-1}$ by the binomial expansion. Apply (1) with $N=(m-1)(k+m)B$, cancel the common positive power, and take the $B$-th root. Then $1+sm\ge 2^{k+m}>m2^k$.

For $P=m=3$, $L=2$ we have $t=13$ and $H=715$. The two corresponding [specializations](Main.lean) are
$$
 3^N\le (1+3s)^{715}2^N,\qquad n\ge18590(k+2)+13q\quad\Longrightarrow\quad s\ge 2^k.
$$
For the second take $N=1430(k+2)$ and use $2^2>3$. The constants are explicit and have room for improvement.

## 1. Functions of a sum modulo a prime power

Over a field of characteristic $p$, any function of $\sum_i y_i\bmod p^a$ is a linear combination of products of functions of individual $y_i$, each product using at most $p^a-1$ indices. In fact, for $M=p^a$, the indicator of $y\equiv u\bmod M$ for $0\le u<M$ equals
$$
 \binom{y+M-1-u}{M-1}
$$
in that field. The coefficient of $X^{M-1}$ in $(1+X)^z$ depends only on $z\bmod M$, since $(1+X)^M=1+X^M$. For $y=\sum_i y_i$ the coefficient of $X^{M-1}$ in $(1+X)^{M-1-u}\prod_i(1+X)^{y_i}$ takes positive powers from at most $M-1$ of the factors indexed by $i$. See [Period](Period.lean) and [Residue](Residue.lean).

Consequently a test of equality of two top sums modulo $P$ is a polynomial of degree at most $D$ over the $p$-element field in any switches entering the underlying bottom forms affinely. To see this, apply the observation to the difference of the two sums, and then again to each selected bottom form. No bound on $s$ is involved.

## 2. A collision on one layer suffices

Arrange $t$ copies of an input $z$ of length $N+q$. For a switch set $S\subseteq[t]$, keep the copies indexed by $S$ and set all other bits, including padding, to zero. Denote the resulting input by $z_S$.

Any polynomial $F$ of degree at most $D$ in the switches satisfies
$$
 \sum_{|S|=J} F(1_S)= F(0)                                      \tag{2}
$$
in characteristic $p$. Indeed a multilinear monomial of size $i\le D$ occurs $\binom{J+D-i}{D}$ times. Since $J$ is a power of $p$ and $D<J$, the coefficient of $X^D$ in $(1+X)^{J+D-i}=(1+X^J)(1+X)^{D-i}$ is one for $i=0$ and zero otherwise.

The [record](Recover.lean) consists of **only** the $H$ values $U(z_S)\bmod L$ with $|S|=J$. Suppose $z,z'$ have the same record. Apply (2) to the indicator of $U(z_S)=U(z'_S)\bmod P$. It equals one at the empty set, so at least one switch set on the selected layer gives equality modulo $P$ as well. At that switch set the two total sums agree modulo $PL$. Whatever the top table, the two answers must agree. Since every selected input has weight $J|z|$ or $J|z'|$, the record determines $R(J|z|\bmod q)$. The successful switch set can depend on both inputs. It is unnecessary to find a single good switch set for the entire cube.

## 3. Counting characters

Work now in an algebraic closure of the field of size $r$. Let $\zeta$ be a primitive $m$-th root of unity. Fix the $q$ padding bits within $z$ so their weight is $j$, for $0\le j<q$. Each bottom contribution on a fixed switch set is a linear combination of at most $m$ functions
$$
 x\mapsto \zeta^{u\cdot x},\qquad u\in(\mathbb Z/m)^N,
$$
by cyclic Fourier inversion. An arbitrary function of a single record entry lies in the span of at most $(1+sm)^{L-1}$ such frequencies, in a list independent of the function. This follows from §1 in characteristic $r$ by allowing each of $L-1$ slots the constant or any of the $sm$ frequencies. Products add frequencies. Since an arbitrary function of the entire record is a sum of products of single-entry functions, each shifted table $x\mapsto R(J(|x|+j)\bmod q)$ lies in a span using at most $(1+sm)^{(L-1)H}$ frequencies.

Changing $j$ changes only the affine offsets of the forms in $x$. The [same list](Shift.lean) therefore works for every shift. Set $g(u)=R(Ju\bmod q)$, with Boolean values embedded in the field. Multiplication by $J$ permutes the residues modulo $q$, so $g$ is nonconstant. As $r\nmid q$, Fourier inversion with a primitive $q$-th root $\xi$ gives some $v\ne0$ with $a_v=\sum_j\xi^{vj}g(j)\ne0$. Now
$$
 \sum_j\xi^{vj}g(|x|+j)=a_v\eta^{|x|},\qquad \eta=\xi^{-v}\ne 1 .
$$
Hence the span contains [one pure exponential](Cyclic.lean) $x\mapsto\eta^{|x|}$.

To see why so many frequencies are necessary, for $v\in(\mathbb Z/m)^N$ apply the functional
$$
 f\longmapsto \sum_{x\in\{0,1\}^N}(-1)^{|x|}\zeta^{-v\cdot x} f(x).
$$
A frequency $u$ contributes $\prod_i(1-\zeta^{u_i-v_i})$, zero if any coordinate agrees. Each frequency can therefore contribute for at most $(m-1)^N$ choices of $v$.

On $x\mapsto\eta^{|x|}$ the [functional](Functional.lean) gives $\prod_i(1-\zeta^{-v_i}\eta)$, which is nonzero for every $v$. A common $m$-th and $q$-th root is one, and $\eta\ne1$. Thus the [boxes of disagreement](Boxes.lean) cover all $m^N$ values of $v$, proving (1).

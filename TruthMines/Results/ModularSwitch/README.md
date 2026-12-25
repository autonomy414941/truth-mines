# Switching copies in modular circuits with arbitrary accepting sets

## Question and scope

A depth-two modular circuit adds the outputs of its bottom gates and accepts when the sum modulo $M$ lies in a set $A$. A bottom gate accepts when an integer combination of the input bits modulo $m$ lies in a set of its own. The target is a nonconstant test $R(|x|\bmod q)$ of the Hamming weight, with $q$ coprime to $Mm$.

**What was known.** For a prime power $M$ exponential lower bounds are classical. They are due to Krause and Pudlák (Theoretical Computer Science 174, 1997) and, for arbitrary accepting sets, to Grolmusz and Tardos (SIAM Journal on Computing 29, 2000). Our source for these two attributions is the [account of prior work in Tomar, Hexagon 2612.00225v6, p. 37](https://hexagonmath.org/pdf/2612.00225v6#page=37). That account also says that Krause and Pudlák list a top modulus with two prime factors as open. [Theorem 3.40, p. 34](https://hexagonmath.org/pdf/2612.00225v6#page=34) of the same preprint, of December 2026, treats every $M$ and $m$ when $A$ is one residue or the complement of one. [Remark 3.4, p. 14](https://hexagonmath.org/pdf/2612.00225v6#page=14) goes further for $M=6$. It covers every $A$ when $m=2$, and every $A$ **except** the six cyclic intervals $\{a,a+1,a+2\}$ when $m=3$. The [closing section, p. 149](https://hexagonmath.org/pdf/2612.00225v6#page=149) states that "these intervals, the other bottom moduli and the other composite $m$ remain open". In that sentence $m$ is the top modulus. The [author's paper page](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/) holds the newest version. On 22 December 2026 it had the same sentence.

**What is proved here.** We remove the condition on the accepting sets when the bottom modulus is a power of a prime $p$ and the top modulus is $p^ar^b$ for one further prime $r$. Every gate has its own arbitrary accepting set. This settles the six intervals. For top modulus six it covers every bottom modulus that is a power of two or of three.

**What stays open.** The method needs the bottom modulus to be a power of a prime $p$, and the top modulus to have at most one prime factor other than $p$. It does not reach six over five, six over six, a top modulus with three prime factors, or any greater depth. For gates whose modulus has several prime divisors, [Kawałek and Weiß, Section 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.58/LIPIcs.STACS.2025.58.html) write that "only slightly super-linear lower bounds are known" for AND, and that it is consistent with current understanding that NP is contained in the circuits of depth two with gates modulo six.

**Why the accepting set matters.** For $A=\{0\}$ the $p$-part of the top modulus can be removed. By the account on p. 37 cited above, the $p$-adic digits of the top sum are polynomials of bounded degree over the field with $p$ elements. They vanish on a residue class of the weight, and so they vanish identically for large $n$ by a theorem of Green. For a general $A$ the $p$-part cannot be removed inside depth two. Take $M=6$, $m=3$ and $A=\{0,3\}$. For bits $x,y$ we have $(x+y)^2+2x+2y\equiv2xy\pmod 3$. So three gates per pair of bits give a top sum congruent to $2\sum_jx_{2j-1}x_{2j}$ modulo three, and $3n/2$ gates compute the test $\sum_jx_{2j-1}x_{2j}\equiv0\pmod 3$. With top modulus $2^b$ and bottom modulus three this test needs $2^{\Omega(n)}$ gates. Indeed the functional of §3 below is nonzero on it for at least $8^{n/2}-7^{n/2}-3^{n/2}$ values of $v$, and one frequency accounts for at most $2^n$ of them. Hence the theorem here does not follow from the theorems for a prime power at the top by a change of circuit. This paragraph is not formalized, and the proof below does not use it.

In circuits with one more layer, of AND gates of bounded fan-in at the inputs, the same section of Kawałek and Weiß notes that replacing the top modulus $p^\alpha q^\beta$ by $q^\beta$ over the modulus $p^\alpha$ "does not meaningfully change the expressive power". Exponential lower bounds for AND against those circuits are the Constant Degree Hypothesis, which that section describes as proved for fan-in one and open in general. By the example above the replacement is not available at depth two.

**The AND target.** A document by Wittcop, [Composite Top Prime Bottom AND in Depth Two MOD 6 Circuits](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits), concerns the AND target, as its title says. Nothing here depends on it. One level set of AND is a single point. Here both level sets have positive limiting density for fixed $q$, and the proof compares arbitrary pairs of inputs on the whole cube.

## Finite statement

Let $p,r$ be distinct primes, $P=p^a$, $L=r^b$, $m=p^c$, where $a,b\ge0$, $c\ge1$. The target on $n$ bits is $R(|x|\bmod q)$ for any nonconstant Boolean table $R$, where $q\ge2$ is coprime to $pr$. A bank of $s$ arbitrary affine forms modulo $m$ contributes a nonnegative integer weight per form according to an arbitrary table on its residue. Write $U(x)$ for the sum of the contributions. An arbitrary table on $U(x)\bmod PL$ gives the circuit output. Boolean bottom gates with arbitrary multiplicities are included, and signed weights can be reduced modulo the top modulus.

Set
$$
 D=(P-1)(m-1),\qquad J=Pm,\qquad t=J+D,\qquad H=\binom tJ .
$$
The bound in [`Claim.modular_switch`](Statement.lean) (proved as `modular_switch` in [Solution.lean](Solution.lean) via [Main.lean](Main.lean)), when $t(N+q)\le n$, is
$$
 m^N\le (1+sm)^{(L-1)H}(m-1)^N.                                \tag{1}
$$
For $b=0$ the inequality is impossible when $N>0$. For $b,c>0$, put $B=(L-1)H$. The [integer form of the exponential bound](Statement.lean) (`Claim.size_exponential`, proved in [Solution.lean](Solution.lean)) is
$$
 n \ge t\big((m-1)(k+m)B+q\big) \quad\Longrightarrow\quad s\ge 2^k.
$$
Indeed $m^{m-1}\ge 2(m-1)^{m-1}$ by the binomial expansion. Apply (1) with $N=(m-1)(k+m)B$, cancel the common positive power, and take the $B$-th root. Then $1+sm\ge 2^{k+m}>m2^k$.

For $P=m=3$, $L=2$ we have $t=13$ and $H=715$. The two corresponding [specializations](Statement.lean) (`Claim.six_over_three` and `Claim.six_exponential`, proved in [Solution.lean](Solution.lean)) are
$$
 3^N\le (1+3s)^{715}2^N,\qquad n\ge18590(k+2)+13q\quad\Longrightarrow\quad s\ge 2^k.
$$
For the second take $N=1430(k+2)$ and use $2^2>3$. The constants are explicit and have room for improvement.

**The hypothesis can be met.** Let $b,c\ge1$. Then every Boolean function on $n$ bits is computed by a circuit of this type with at most $2^n$ bottom gates. Over an algebraic closure $K$ of the field with $r$ elements the functions $x\mapsto\zeta^{u\cdot x}$ of §3 span all $K$-valued functions on the cube, because $1$ and $\zeta^{x_j}$ span the functions of one bit. Each of them is a combination of the gates $[u\cdot x=v]$, which take the values $0$ and $1$. So these gates span all functions over $K$, and therefore over the field with $r$ elements. A top table that reads the sum modulo $r$ finishes. For $b=0$ no circuit computes the target once $n\ge t(1+q)$, by (1). This paragraph is not formalized.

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

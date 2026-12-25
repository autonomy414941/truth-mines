# The optimal fraction covered by translates of a random set

[Statement.lean](Statement.lean) declares `Claim.sharp_random_translate_coverage` and [Solution.lean](Solution.lean) proves `sharp_random_translate_coverage` in Lean 4.
The lower bound holds simultaneously for all allowed shifts, including
those chosen with full knowledge of the sampled set. The result holds for
every cyclic group, including the prime case in Green’s formulation. The
threshold for the source size is asymptotic and gives no practical small-size range.

## Statement and relation to Green's Problem 39

Write $G=\mathbb Z/N\mathbb Z$, $L=\log k$, $h=\log L$ and $D=N/k^2$.
For all sufficiently large $k$, suppose
$$
 D\ge 1,\qquad C\ge 1,\qquad D e^{2C} h^{20}\le L.
$$
Choose $A$ uniformly among the $k$-subsets of $G$. With probability at least
$1-1/h$, **simultaneously** for all integers $0\le b\le CN/k$,
$$
 (1-1/h)e^{-kb/N}
 \le \min_{|B|\le b}\frac{|G\setminus(A+B)|}{N}
 \le e^{-kb/N}. \tag{1}
$$
In particular, at $k=\lfloor\sqrt N\rfloor$ the optimal covered fraction
for $b=\lfloor c\sqrt N\rfloor$ is $1-e^{-c}+o(1)$ for each fixed $c>0$.
Even $(1/2-o(1))\sqrt N\log\log N$ translates leave holes with high probability
(take $2C=h-21\log h$). For fixed $0<\eta<1$, the conclusion for all fixed
budgets $b=O(N/k)$ also holds at
$k=\lfloor\sqrt{N/(\log N)^{1-\eta}}\rfloor$.

[Green's Problem 39](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20)
asks about $100\sqrt p$ translates in a prime cyclic group and mentions
smaller source sizes. [Jordan](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632)
disproved the fixed-budget statement.
[Basdekis's parameterization](https://github.com/jbasdekis7/green-39-translate-covering-lean/blob/main/docs/DERIVATION.md)
gives a positive fraction $\gamma_d$ of holes for every fixed integer budget
$d\lfloor\sqrt p\rfloor$. With $u=d+1$ and $l=2u^2+1$, its equation (4)
gives $\gamma_d=(l-u^2)/(128(u+1)\binom{l+u}{u+1})$ in the linear-hole bound.
In (1) the fraction at this budget is $(1-o(1))e^{-d}$.
The [exponent report](https://github.com/jbasdekis7/green-39-translate-covering-lean/blob/main/docs/EXPONENT_REPORT.md)
also gives the $e^{-C}+o(1)$ expected fraction for **preselected** shifts.
That expectation alone does not bound the best adaptive choice.
Theorem 4.7 of [Bollobás, Janson and Riordan](https://arxiv.org/abs/0910.3815)
works with $N\le k^{1+\delta/7}$, $0<\delta<1$.
The new conclusion is a sharp relative
estimate for the optimal fraction, uniform up to growing budgets and
valid below square-root size. The logarithmic gap to the general greedy
bound $\tau(A)\le(N/k)H_k$ for the least number of translates needed to cover remains. So does the fixed-exponent question $k=\lfloor p^\theta\rfloor$
for $0<\theta<1/2$.

## Proof outline

A fixed choice of translates has the right expected coverage. The obstacle
is that their locations can depend on the sampled set. We charge a small
penalty for adding translates. At an optimum every translate must have an
unusually large private contribution, even after a short final block of
the source has been hidden. This limits the number of possible optima given
the earlier rows. A thinning argument detects private contributions from
partial lists of shifts. The quantitative ingredient is Hadamard's
three-lines theorem on two tangent circles.

We replace the shifts on the hidden block by a representative from a much
smaller, deterministic family. Fourier approximation controls the chance
of losing coverage in this operation. Repeating backwards, we obtain a
sequence of representatives whose coverage is controlled by ordinary
concentration. The exponential penalty keeps track of the budget as we
reoptimize at every step.

## Setup

Use $k$ independent uniform rows $a_i\in G$. We work on outcomes with
distinct rows. We bound the probability of a bad **and** distinct outcome in
the independent model. Conditioning on distinctness at the end costs a
factor of at most two since the probability of a repeated pair is at most
$\binom{k}{2}/N$.

Let $T=CN/k$. A cardinality bound by $T$ uses its integer part. Throughout, $C\le h$, $1\le D\le L$,
$T\le hLk$ and $N\le k^2 L$. Write $\langle f\rangle=N^{-1}\sum_x f(x)$.
For a row set $P$ and shifts $B$ put
$$
 r_{P,B}(x)=\sum_{a\in P}1_B(x-a),\quad
 U_{P,B}=1_{\{r_{P,B}=0\}}.
$$
When rows can repeat the sum counts indices. In products of indicators
$U$ a repeated row has no additional effect.

With failure probability $o(1/h)$, on distinct outcomes the following hold
for all prefixes $P$ of the sample.
* For every nontrivial character $\chi$,
  $|\sum_{a\in P}\chi(a)|\le \sqrt{k}L$.
* For every $v\ne 0$, $|P\cap(P+v)|\le L^2$.

Call such a prefix regular. [Regular.lean](Regular.lean) proves the
first inequality by bounded differences on real and imaginary parts
and a union bound. For the second, put
$X(P)=|\{a\in P:a+v\in P\}|$. Adding a row $b$ increases $X$ by at
most two, and only when $b\in(P+v)\cup(P-v)$. This also covers
shifts of order two. Thus
$$
 \mathbb E_b e^{X(P\cup\{b\})}
 \le e^{X(P)}(1+16|P|/N).
$$
Iterating for up to $k$ rows gives $\mathbb E e^{X(P)}\le e^{16}$.
Markov's inequality and a union bound over $v$ give the second claim.
The combined failure probability for a given prefix, restricted to
injective words, is at most $e^{-8L}$.

## Counting the candidates for a regular prefix

Fix a regular prefix $P$ of size $u$ and an arbitrary weight
$W:G\to[0,1]$. Define the private contribution of $b\in B$ by
$$
 d_b(P,B)=\sum_{a\in P} W(a+b)U_{P,B\setminus\{b\}}(a+b).
$$
We claim that the number of $B$ of size at most $T$ such that
$$
 d_b(P,B) - u\langle WU_{P,B}\rangle\ \ge k/L
       \qquad(b\in B) \tag{2}
$$
is at most $\exp(T h^4)$, uniformly in $P,W$.

For each such $B$ and $b\in B$ form the polynomial
$$
 f_b(z)=k^{-1}\sum_{a\in P}W(a+b) z^{r_{P,B\setminus\{b\}}(a+b)}
      -(u/k)\langle W z^{r_{P,B}}\rangle.
$$
On the closed unit disc its modulus is at most 2, and $f_b(0)\ge 1/L$.
For $0<t\le 1/2$ let $M_t$ be the maximum modulus of $f_b(1-t+tz)$
over $|z|\le1$. Then
$$
 M_t\ge \lambda_t:=(2L)^{-1/t}. \tag{3}
$$
Indeed $w\mapsto(w-1)/(w+1)$ maps $\Re w\ge0$ into the unit disc,
$1$ to $0$, and $\Re w=(1-t)/t$ onto the boundary of the smaller
disc except for its tangency point. For $t<1/2$ three-lines bounds
$|f_b(0)|$ by $2^{1-t/(1-t)} M_t^{t/(1-t)}$. The endpoint $t=1/2$
follows directly.

Take $t_0=2^{-n}\in[h^2/L,2h^2/L)$ and $t_i=2^it_0$ up to
$t_{n-1}=1/2$. For each scale $t$ we will find a small subset $S_t$
which, together with a list computed from it, contains all of $B$.
For this scale write $D_t=1/t$ and give each element of $B$ an
independent uniform label in $\{1,2,\ldots,D_t\}$. Retain the elements
with label 1. Thus each element is retained with probability exactly $t$.
For any known $S$, define
$$
 Y_{S,z}(b)=k^{-1}\sum_{a\in P} W(a+b)z^{r_{P,S\setminus\{b\}}(a+b)}
        -(u/k)\langle W z^{r_{P,S}}\rangle.
$$
This score excludes $b$ from its own local count, even if it is sampled.
For each fixed $b,z,t$ the expectation for $S=S_t$ is exactly
$f_b(1-t+tz)$. At a point with $j$ contributing shifts the expected
power is $(1-t+tz)^j$ by independence. Changing the label of $b$
affects only the second term. Changing any other label affects at most
$L^2$ summands in the first term by regularity and at most $u$ in
the second. The change in $Y$ is at most $2 L^2/k+2k/N$.
For each $B,b,t$ fix a maximizing $z$ in (3) before sampling.
Since $\lambda_t\ge k^{-o(1)}$ uniformly in these scales, bounded
differences on the two components gives
$$
 \Pr\big[|Y_{S_t,z}(b)-f_b(1-t+tz)|>\lambda_t/4\big]
 \le 4\exp(-k^{1-o(1)}).
$$
At this scale the chance of any failure over $b$ is less than $1/2$.
Markov's inequality gives $|S_t|\le2tT$ with probability at least $1/2$.
Hence one sample satisfies both conditions. We do this separately for
each scale.

For any $S$ of size at most $T$, the function
$z\mapsto Y_{S,z}(b)$ on the unit disc is Lipschitz with constant
$T L^2/k + kT/N\le L^5$. This follows from
$|z^j-w^j|\le j|z-w|$ and the same intersection count.
Take a fixed $\lambda_t/(4L^5)$-net in that disc of size
$O(L^{10}/\lambda_t^2)$. For each of its points Parseval and the first
regularity bound imply
$$
 \sum_{b\notin S}|Y_{S,z}(b)|^2\le N L^2/k.
$$
Indeed, for $b\notin S$ the test is the centered sum of the common
function $x\mapsto W(x)z^{r_{P,S}(x)}$ over the translate, divided by
$k$. Its nonconstant Fourier multipliers have modulus at most $L/\sqrt k$
and removing $b\in S$ from the sum of squares can only decrease it.
Hence, given $S_t$, all of $B\setminus S_t$ lie in a known list of
size at most $O((N/k)L^{12}\lambda_t^{-4})$, taking the union over
net points of those $b\notin S_t$ with
$|Y_{S_t,z}(b)|\ge\lambda_t/2$.

Include $S_t$ itself in the list. The resulting list contains all
of $B$, including the next sample $S_{2t}$, whether or not the two samples
are nested. Set $S_1=B$. A list of size $M$ has at most
$\exp(w m + M e^{-w})$ subsets of size at most $m$, for any $w\ge0$.
Indeed each such subset has weight at least $e^{-wm}$, and the sum of
weights $e^{-w|S|}$ over all subsets is $(1+e^{-w})^M$.

Here are the explicit choices used in [Scales.lean](Scales.lean).
At $t=1/D_t$ put $x=\exp(hD_t)$. Then $L\le x$ and $x^8\le k^{1/8}$
eventually, since $D_t h^2\le L$. Use the deviation threshold
$r=x^{-4}\le\lambda_t/4$ and a mesh of width $d=x^{-10}$.
The coordinate change is at most $c=4L^2/k$. The tail bound
$4T\exp(-r^2/(16Tc^2))<1/2$ and the mesh error bound $L^5 d\le r$
allow a list threshold $2r$. The net has size at most $(4/d+1)^2$.
The resulting list, augmented by the sample itself, has size at most
$T x^{64}$ by Parseval.

At scale $i$ (including $i=n$, with $D_1=1$) use the size cap
$m_i=2T/2^{n-i}$ and weight $w_i=8h^2 2^{n-i}$. At $i=0$ we have
$w_0\ge 4L$ and the whole group has size at most $T e^{w_0}$.
At every later step the previous list also has size at most $T e^{w_i}$
since $w_i=4h^2D_{t_{i-1}}$. The cost at each step is bounded by
$w_i m_i+T=16Th^2+T$. There are at most $3h$ steps, giving the
claimed bound for large $k$. Only the existence of one encoding
for each $B$ was used.

## Replacing shifts on a hidden block

Set
$$
 m=\lceil e^C h^7\rceil,\quad \xi=e^{-2C}h^{-10},\quad
 \alpha=h^{-2},\quad \rho=e^{-C}h^{-2}.
$$
Partition the indices into $m$ consecutive blocks, filling from the
end with up to $\lceil k/(e^Ch^7)\rceil$ rows each and permitting empty
blocks. Each size $s$ is at most $2k e^{-C}h^{-7}$.

There is a deterministic family $\mathcal R$ of at most
$\exp(O(k^{1/3}L))$ shift sets, and a map $B\mapsto R(B)\in\mathcal R$
for all $|B|\le T$, with $|R(B)|=|B|$ and
$$
 \max_\chi\left|\sum_{b\in B}\chi(b)-\sum_{b\in R(B)}\chi(b)\right|
    \le 2 |B| k^{-1/8}. \tag{4}
$$
For each nonempty $B$ a word of length $\lceil k^{1/3}\rceil$
sampled uniformly with replacement from $B$ can approximate all the
character averages to $k^{-1/8}$ by Hoeffding and a union bound.
Choose one such word for each $B$. For each word and cardinality use
one actual set with that description as representative. The empty set
can be assigned an arbitrary word because its size distinguishes it.
Thus the family has at most $(T+1)N^{\lceil k^{1/3}\rceil}$ elements.
In `eventually_approximates`, the total failure bound for one input set
is $4N\exp(-\lceil k^{1/3}\rceil k^{-1/4}/64)<1$ for large $k$.

Consider a block $Q$, the prefix $P$ before it, and
$W=\prod_{i>j}U_{Q_i,R_i}$, where $j$ is the block index and
the later blocks $Q_i$ are assigned arbitrary $R_i\in\mathcal R$.
Condition on all rows outside $Q$. For regular $P$, for any fixed $B$
satisfying (2) put $F=WU_{P,B}$ and $R=R(B)$. For a fresh uniform row
$a$ let
$$
 Z(a)=\frac{k}{N}\left(\sum_{b\in B}F(a+b)-\sum_{b\in R}F(a+b)\right).
$$
We have $|Z|\le C$ and $\langle |Z|^2\rangle\le4 C^2 k^{-1/4}$
by (4) and Parseval applied to $F$. Put $u=k^{1/8}$. The one-sided
exceptional set $\{a: Z(a)\ge\xi/2\}$ has at most
$e=\lfloor N/u\rfloor$ elements for large $k$. Indeed
$32 C^2\le u\xi^2$ since $\xi\ge1/L$, and $\lfloor N/u\rfloor\ge N/(2u)$.

For distinct rows, if $\sum_{a\in Q} Z(a)>k\xi$ then at least
$q=\lceil k\xi/(2C)\rceil$ rows must be exceptional. For $q\le s$,
the fraction of words for which this happens is at most
$$
 \binom{s}{q}(e/N)^q \le \exp(k-qL/8).
$$
It is zero if $q>s$. The count in [RareRows.lean](RareRows.lean)
uses the unnormalized row threshold $N\xi/(2k)$. The number of
injective failures for a family $I$ is bounded by
$|I|\binom{s}{q}e^q N^{s-q}$. We divide by $N^s$ before conditioning
on distinctness. For fixed outside rows with regular prefix and fixed
later assignment, $|I|\le\exp(T h^4)$ by the private contribution count.
The decisive comparison in [Exceptional.lean](Exceptional.lean) is
$$
 qL/8 \ge \frac{kL}{16 C e^{2C}h^{10}}
 \ge \frac{T h^{10}}{16C^2}\ge T h^4+2k .
$$
Thus except for a fraction at most $e^{-k}$ we have, on injective words,
simultaneously for all candidates satisfying (2),
$$
 \langle F r_{Q,B}\rangle \le \langle F r_{Q,R}\rangle + \xi. \tag{5}
$$

For a fixed representative $R$ and any given later weight $W$, put
$d_R=|R|/N$ and $a=s d_R$. Two more estimates are needed,
$$
 \langle r_{Q,R}-1_{Q+R}\rangle\le 2\xi, \tag{6}
$$
$$
 \langle WU_{Q,R}\rangle\ge e^{-a}\langle W\rangle-2\xi. \tag{7}
$$
[BlockLoss.lean](BlockLoss.lean) applies bounded differences to
$\langle WU_{Q,R}\rangle$ for the given weight and for $W=1$.
Changing a single row changes this statistic by at most $C/k$.
The exact expectation on independent words is $(1-d_R)^s\langle W\rangle$.
We have $1-a\le(1-d_R)^s\le e^{-a}\le1-a+a^2$ and
$a^2\le(sC/k)^2\le\xi$. Thus a deviation at most $\xi$ for
each statistic gives both estimates, using
$\langle r_{Q,R}\rangle=a$ on injective words.
The failure fraction is at most $4\exp(-k\xi^2/(4C^2))\le\exp(-u^6)$.

## Simultaneous events

[Simultaneous.lean](Simultaneous.lean) proves the joint estimate by
induction on the number of blocks. Set aside irregular prefixes at
a total cost of at most $me^{-8L}$. For any given weight from outside
a sequence of $j$ blocks, let $p_j$ bound the remaining failure fraction
on injective words with regular prefixes. At the last block, fix the
earlier rows for (5). For (6) and (7), take a union over all possible
representatives. For the recursion, fix the last block and take a union
over those same representatives. The earlier rows are independent
under this last conditioning and the new weight $WU_{Q,R}$ is fixed.
All these bounds use the full product denominator. They imply
$$
 p_0=0,\qquad
 p_{j+1}\le e^{-k}+|\mathcal R|(e^{-u^6}+p_j).
$$
This takes the union over every possible assignment before the
optimization. [Accounting.lean](Accounting.lean) bounds
$|\mathcal R|\le \exp(u^4)$, giving $p_j\le\exp(4ju^4-u^6)$.
Since $m\le L$, the total failure fraction is at most $1/(2h)$.
[Slice.lean](Slice.lean) transfers the result to the uniform slice.

## Deterministic backward argument

Now fix distinct rows satisfying all these estimates. At stage $j$ let
$V_j=Q_1\cup\cdots\cup Q_j$ and $n_j=|V_j|$. For any assignment of
later representatives, let $W$ be as above, and let
$v_j=\sum_{i>j}|Q_i||R_i|/N$. Consider the minimum
$$
 M_j=\min_{|B|\le T}
  e^{v_j+(n_j+\alpha k)|B|/N}\big(\langle WU_{V_j,B}\rangle+\rho\big).
$$
Start with $j=m$ and no later representatives. Given a minimizing $B$
at stage $j\ge 1$, put $P=V_{j-1}$, $Q=Q_j$, $s=|Q|$ and
$H=\langle WU_{V_j,B}\rangle$. Comparing to $B\setminus\{b\}$,
for each $b\in B$,
$$
 d_b(V_j,B)\ge N(e^{(n_j+\alpha k)/N}-1)(H+\rho)
       \ge(n_j+\alpha k)(H+\rho).
$$
The change in weighted holes upon deletion is exactly $d_b(V_j,B)/N$
since the rows are distinct. Removing $Q$ loses at most $s$ from this
private contribution, while $\langle WU_{P,B}\rangle\le H+sC/k$.
Consequently
$$
 d_b(P,B)-|P|\langle WU_{P,B}\rangle
 \ge \alpha k\rho-(1+C)s\ge k/L.
$$
The last inequality follows from $s\le 2ke^{-C}h^{-7}$,
$C\le h$ and $e^C h^6\le L$. Thus (2) holds even though $B$ was
chosen using the hidden rows.

Assign $R_j=R(B)$. For $F=WU_{P,B}$, (5) and (6) imply
$$
 \begin{aligned}
 H &=\langle F U_{Q,B}\rangle
 \ge \langle F\rangle-\langle F r_{Q,B}\rangle\\
 &\ge \langle F U_{Q,R_j}\rangle-3\xi .
 \end{aligned}
$$
Using the same $B$ as a competitor in the next minimum preserves
the exponent exactly, because $|R_j|=|B|$. It is at most
$(1+\alpha)C\le C+1/2$. Hence
$$
 M_j\ge M_{j-1}-3e^{C+1/2}\xi .
$$
Iterating (7) from weight one gives an uncovered fraction at least
$e^{-v_0}-2m\xi$ for the final tuple. Consequently
$M_0\ge 1-2m e^C\xi$ and $M_m\ge1-5m e^{C+1/2}\xi\ge 1-1/h^2$.
For any $B$ with $|B|\le T$, writing $x=k|B|/N$, this yields
$$
 e^x \langle U_{V_m,B}\rangle\ge
 e^{-\alpha C}(1-1/h^2)-e^C\rho\ge 1-1/h
$$
for large $k$, since $C\le h/2$.
This proves the lower bound simultaneously for all the budgets.
All failure probabilities together are $o(1/h)$ even after conditioning
on distinctness. For the upper bound, at each step a uniform
new shift hits an average fraction $k/N$ of the remaining holes. Choosing a
shift that achieves at least this average at each step gives at most
$(1-k/N)^b\le e^{-kb/N}$ holes as a fraction of the group for every
source. Discarding repeated shifts gives the stated cardinality convention.

# A five-term bound below five

Write $r_5(N)$ for the maximum size of a subset of $[1,N]$ containing no
nonconstant five-term arithmetic progression. The theorem `five_term_lower` in
[Statement.lean](Statement.lean) states `Claim.five_term_lower` and [Solution.lean](Solution.lean) proves that for all sufficiently large $N$,

$$
r_5(N) \ge N\,2^{-4.9995(\log_2 N)^{1/3}}.
$$

This concerns the lower bound in [Erdős problem 142](https://www.erdosproblems.com/142).
The asymptotic formula remains open. The closest earlier estimate found is
[Lewis, *Paired quadratic lifts*, Theorem 1](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/paired-quadratic-lifts/main.tex#L74-L94).
For $L=\log_2 N$ his binary loss is $C_5 L^{1/3}+O(\log L)$ with
$C_5=3(2\log_2(3/2)\log_2(31104/1955))^{1/3}\approx 5.0145544162$.
The improvement in set size is exponential in $L^{1/3}$.
For comparison, in the same binary convention the earlier
[periodic lifts](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/periodic-lifts/main.tex#L115-L119)
give about $5.017961$, and the
[five-term atlas](https://github.com/0thernes/erdos-142-atlas/blob/42355ea85da57d30dc824d7ab43a1f59358b22b6/README.md#L45)
reports $6(\log_2(28/17))^{1/3}\approx 5.377417$.

The six-term construction in #905 needs the sixth position.
Its README exhibits an obstruction at five positions.

## Geometry

Use two consecutive normalized prefixes, with coordinates $t,u$ of
periods 12 and 4. Require $0\le t<4$. Below 3 take $L(t)\le u<R(t)$.
Above or at 3 put $u=j-v$ with $j\in\{0,1\}$ and
$0<v\le H(t-3)$. Set

$$
P(t)=5/8+5t/16,\qquad H(x)=\min(1/4,1-P(x)).
$$

The lower edge is $5(1-t)/32$ for $t<1/3$, zero thereafter.
The upper edge is as follows.

| Range | Upper edge |
|---|---|
| $[0,1/16)$ | $1/2+5t/16$ |
| $[1/16,1/5)$ | $33/64+15t/32$ |
| $[1/5,17/60)$ | $23/64+5t/4$ |
| $[17/60,3)$ | $\min(1,P(t))$ |

The essential change from Lewis is to taper **both** arcs in the top
strip. This releases room in the ordinary strip. The affine majorant
$P$ is chosen so that the gain in the ordinary widths cancels the
change in the high widths under the quadratic relation.

## Why the carry cannot be positive

Both coordinates have third differences divisible by their periods.
Consecutive third differences of $t$ sum to zero by the range and the
coefficients $(-1,2,0,-2,1)$. Suppose the first is 12. Put
$a=t_0$, $c=t_2$, $e=t_4$, $b=t_1-3$, $d=t_3-3$. Then
$a+3c=3b+d$ and $e+3c=b+3d$. Reverse if needed so $b\ge0$.

* If $d\ge0$, the odd positions use the same arc since
  $2(u_1-u_3)\equiv u_0-u_4\pmod4$. Distinct arcs give distance at
  least $3/2$ from zero modulo 4 on the left, while $|u_0-u_4|<5/4$.
  Since $a+3c<4$, we have $c<3$. If $a\ge3$, then $c<1/3$,
  so $u_2>5/48$ compensates for $u_0\ge-1/4$. Otherwise both
  $u_0,u_2$ are nonnegative. Thus
  $0\le u_0+3u_2<4-3v_1-v_3$. The upper bound follows from
  $P(a)+3P(c)=3P(b)+P(d)$. This contradicts the first congruence.
* If $d<0$, then $a,e<3$, $e+3c<1$ and $a>3e+6c$.
  Put $W=u_0+3u_2+3v_1$ and $E=3u_0+6u_2+8v_1$.
  We have $6u_2\ge P(1-3c)>u_4$. For the other direction,
  $8b=3a+6c-e$ and $v_1\le 1-P(b)$ give
  $E<8+P(e)-3\max(0,P(a)-1)-6(P(c)-R(c))$.
  The two subtracted terms together are at least $P(e)-L(e)$.
  The lemma `edge` in [Geometry.lean](Geometry.lean) checks this upper
  estimate by linear arithmetic using $a>3e+6c$, the four pieces
  of $R(c)$ below $1/3$, and the two cases for $L(e)$.
  Thus $u_4<E<8+u_4$. Also $0<W<4$ since $u_2<35/48$.
  The congruences give
  $E=4+u_4$ and $W=3j+u_3$. For $j=0$ we have $E=3W-3u_2-v_1<3$ and
  for $j=1$ we have $E=2W+u_0+2v_1\ge6$, both impossible.

## Transfer to integers

In [Lift.lean](Lift.lean), bin the sum of the first coordinates in
intervals of width $1/3$ in the units of $t$. The third difference of
the sum has magnitude less than $4/3$, so the nonpositive multiples
of 12 must all vanish. A common bin for the squared norm keeps each
row on one side of 3. Below the cut the second coordinate already
lifts to a quadratic. Above the cut, quadruple it and subtract $4j$
to put both arcs in $[-1,0)$.

[Tiles.lean](Tiles.lean) uses 48000 columns per unit of $t$ and
4608000 rows per unit of $u$. Use the ordinary widths at the left
endpoint and the high widths at the right endpoint so the full tile
fits. Omit columns 143999 and 144000 for a margin around 3.
The ten bands give 684734710500 tiles. For base $18432000B$,
[Alphabet.lean](Alphabet.lean) takes $32B^2$ digit pairs in each tile,
giving $21911510736000B^2$ pairs and density above $0.064495$ compared
to $1955/31104$ in Lewis.

Use the two-thirds linear lift at five positions, $27n$ linear digits,
$4n$ quadratic pairs and $B=2^{8n}$. The finite bound covers
$1\le N\le 2^{864n^3}$. The binary cost per $n$ is at most $2095/44$
before a polynomial factor of degree seven. Choosing
$n=\lfloor(\log_2 N)^{1/3}/9.524\rfloor+1$ works since
$9.524^3<864$ and $2095/44+0.001<4.9995\cdot9.524$.

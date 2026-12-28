# Signed incidence weights above the projective-plane order

Let $q\ge3$ and $s\ge0$ be integers, $k=q+1$ and $n=q^2+q+1+s$.
Consider a rectangle-free $n\times n$ matrix $M$ with at least $kn+E$
ones, $E\ge0$. Call a line high if its degree exceeds $k$. The high rows
have count $h$ and total excess $P$ above $k$. The corresponding column
statistics are $j,Q$.

Take $a=\lceil q/2\rceil$ and an integer $t\ge0$ with $2t+2\le a$.
Put $p_t=(a-1-t)(q-a-t)>0$.
The main inequality in [HalfOrderWindow.lean](HalfOrderWindow.lean) is

$$
\big(a(q-2s)+(2a+q+1)t-t^2\big)(h+j)+2p_tE\le2nt(t+1).
$$

At $t=0$ this gives $E=0$ if $2s\le q$. If $2s<q$ it also gives
$h=j=0$, so reaching $kn$ requires degree $k$ everywhere.
For any admissible shift with nonnegative coefficient of $h+j$,
we obtain the explicit bound $z(n;2)\le kn+\lfloor nt(t+1)/p_t\rfloor$.

## Incidence identities

Write $d,d'$ for row and column degree vectors. Put

$$
R=J+\operatorname{diag}(d-\mathbf1)-MM^\top,\qquad
C=J+\operatorname{diag}(d'-\mathbf1)-M^\top M .
$$

These matrices mark unjoined pairs of distinct rows or columns.
Let $F=R\mathbf1$, $F'=C\mathbf1$, and let $f,f'$ be the high line
indicators. [SignedIncidence.lean](SignedIncidence.lean) uses two
consequences of these identities.

* $M(k\mathbf1-d')=q(d-k\mathbf1)-s\mathbf1+F$.
* For zero-sum weights $-f'\le w\le a\mathbf1$ and $y=Mw$,
  $$\sum_i y_i^2=\sum_j(d'_j-1)w_j^2-w^\top Cw
       \le\sum_j(d'_j-1)w_j^2+2a\langle F',f'\rangle.$$
  Indeed $-w_jw_l\le a(f'_j+f'_l)$, and $C$ is symmetric and nonnegative.

The key is to retain $F$ and $F'$ until adding the two transposed
estimates. Each unjoined pair term will cancel.

## Balancing the weights

Write $\delta=(k\mathbf1-d')_+$ and $c_j=\min(\delta_j,a)$.
[BalancedWeights.lean](BalancedWeights.lean) allocates integer vectors
$0\le u\le c$ and $0\le v\le f'$ with the same sum
$\min(\sum_l c_l,j)$, where $j$ counts the high columns.
Set $w=u-v$ and $\ell=\delta-u$. Then $w+\ell\ge k\mathbf1-d'$.
Also $\sum\delta_j\le Q-E$ by total weight, and the unused capacity
$\sum(c_j-u_j)$ is at most $Q-j$ since $Q\ge j$.

The first incidence identity now gives
$y+M\ell\ge q(d-k\mathbf1)-s\mathbf1+F$.
For each row, $x=y_i+t-af_i$ is integral, so $x(x+1)\ge0$. Expand,
using the lower bound on $y_i$ when $f_i=1$ and $(M\ell)_i\ge0$
otherwise. With $L=\sum_i(y_i^2+(2t+1)y_i+2a(M\ell)_i)$ this gives

$$
2aqP-\big(2as+a(a-2t-1)\big)h+2a\langle F,f\rangle
\le L+nt(t+1).
$$

On the other hand, the norm inequality and $\sum w_j=0$ give
$L\le\sum_j B_j+2a\langle F',f'\rangle$, where

$$
B_j=(d'_j-1)w_j^2+(2t+1)(d'_j-k)w_j+2ad'_j\ell_j.
$$

On a high column $w_j\in\{-1,0\}$, so $B_j\le q-2t$.
For a column of degree $D\le k$ suppress the subscripts. The cost satisfies

$$
B\le p_t\delta+(2aq-p_t)(c-u).
$$

To see this, $p_t$ is the maximum of $x(q-1-2t-x)$ over integers.
For $0<\delta\le a$ use $D\le q$ and
$(D-1)u-(2t+1)\delta\le(q-1-2t-\delta)\delta\le p_t$.
Zero deficit costs zero. For $\delta>a$ the cost at $u=a$ equals

$$
a(q-1-2t-a)\delta-a(\delta-a)(2\delta-q-2)\le p_t\delta .
$$

Reducing $u$ from $a$ increases the cost by
$(a-u)(2aD+(2t+1)\delta-(D-1)(a+u))$.
The second factor is at most $2aq-p_t$ using $p_t\le a(q-a)$,
$2t+2\le a$, and $u\ge0$ for $D\ge1$ or $u\le a$ for $D=0$.

Summing the cost bound gives

$$
L\le2aqQ+\big(q-2t-(2aq-p_t)\big)j-p_tE+2a\langle F',f'\rangle .
$$

Combine the two bounds on $L$ and add the transpose. The terms in
$P,Q,F,F'$ cancel and the main inequality follows.

## Just beyond half the order

[BeyondHalf.lean](BeyondHalf.lean) sets $2s=q+r$ for $0\le r\le4$.
For $q\ge66$ the shifts 0 and 1 are available. Multiply their inequalities
by $2a+q-ar$ and $ar$, respectively. Both multipliers are nonnegative
by parity, and the high counts cancel. Since $p_0\ge p_1$ we get

$$
A E\le 2nar,\qquad A=(2a+q)p_1.
$$

For even $q$ take $b=4$, and for odd $q$ take $b=3$. Substituting
$q=2a$ or $2a-1$ and $s\le(q+b)/2$ gives $2nab<A(2b+1)$.
Thus $r\le b$ implies $E<2r+1$, so $E\le2r$.

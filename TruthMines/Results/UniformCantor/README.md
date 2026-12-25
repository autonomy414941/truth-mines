# Uniform bounded length in Cantor's integral series theorem

Let $F\in\mathbb Z[[X]]$ and $G,H\in\mathbb C[[X]]$, with
$H(0)=1$ and $FH=G$. Write $\ell(P)=\sum_i |P_i|$ for the coefficient
length of an integer polynomial.

[`Claim.uniform_cantor`](Statement.lean) (proved as `uniform_cantor` in [Solution.lean](Solution.lean)) proves that for every real $B$
there is an integer $K(B)$ such that

$$
\sum_{i\ge0}(|G_i|^2+|H_i|^2)\le B
\quad\Longrightarrow\quad
\exists U,V\in\mathbb Z[X],\quad
V\ne0,\quad VF=U,\quad \ell(U)+\ell(V)\le K(B).
$$

The formal statement uses the equivalent bound on all finite prefixes of
the nonnegative sum. The series $F$ itself need not have finite square norm.

## Comparison

[David G. Cantor, *Power series with integral coefficients* (1963),
Theorem 1](https://www.ias.edu/sites/default/files/Cantor%20-%20Power%20series%20with%20integral%20coefficients.pdf#page=4)
proves rationality for functions of bounded characteristic on the disk
with integral Laurent coefficients at zero. In the case regular at zero,
one can remove any common zero at the origin from the two bounded analytic
functions in the presentation and normalize $H(0)=1$. Their coefficients
are square summable by Parseval. The result here strengthens the conclusion
in this power series setting to a **uniform bound on the integer description
by coefficient length**, using just the square norms of the normalized pair.
The Lean proof starts with the displayed coefficient conditions.

The distinction matters even for polynomials. Take
$F=1+X+\cdots+X^{d-1}$, $G=1-X^d$ and $H=1-X$. Then $B=4$
works for every positive $d$. Both the degree and the length of the
reduced numerator are unbounded. The new estimate controls the length
of some presentation, allowing common factors. No effective rate of
practical size is claimed.

## Proof

It suffices to take real parts coefficient by coefficient since $F$ is real.
We look for a pair of integer polynomials such that
$UH-VG$ has every coefficient of absolute value strictly below one.
Then $U-VF$ vanishes because its first nonzero coefficient would remain
unchanged after multiplication by $H$.

### Cover rows of significant energy

Choose $q\ge1$ with $\log q>18B+9$, and let $\delta=(48q^4)^{-2}$.
For a finite nonempty set $S$ of permitted exponents, the $n$th coefficient
of $UH-VG$ is a linear form in $2|S|$ digits. Its squared row norm is

$$
w_n=\sum_{s\in S,\ s\le n} (H_{n-s}^2+G_{n-s}^2).
$$

Their sum is at most $B|S|$. We need $w_n\le\delta$ outside a set $T$
of size at most $3|S|/2$, with $|S|$ bounded in terms of $B$ alone.

Start with $A=\varnothing$. For fixed $A$, form the sets $S_m$ of sums
of elements of $A$ with each multiplicity between $0$ and $m-1$.
Then $S_m+A\subseteq S_{m+1}$ and $1\le |S_m|\le m^{|A|}$
for $m\ge1$. Some consecutive pair $S=S_m$, $T=S_{m+1}$ has the
desired size ratio within a number of steps depending only on $|A|$.
If $w_n>\delta$ for some $n$ outside $T$, add all the corresponding
$n-s$ to $A$. They are distinct and outside $A$, so its captured
energy rises by more than $\delta$. There can be at most $B/\delta$
such enlargements, each adding a bounded number of elements. See
[Shifts](Shifts.lean) and [Cover](Cover.lean).

### Count rounded outputs

Choose each digit independently and uniformly from $\{\pm1,\ldots,\pm q\}$.
For a row with output $Y$ and squared norm $w$, averaging over individual
sign flips gives $\mathbb E Y^2\le q^2 w$ and $\mathbb E Y^4\le 3q^4w^2$.
Round to the nearest integer $j$ with a fixed half-open interval convention.
Then $|j|\le 2|Y|$ and $|j|\le16Y^4$.

For $n\in T$ use cost $\log q+2+|j|/q$. For $n\notin T$ with $w>0$
use $8w+|j|/\sqrt w$. In each case the sum over symbols of the exponential
of the negative cost is at most one by a geometric series. The respective
expected costs are at most $\log q+3+w$ and
$8w+48q^4w^{3/2}\le9w$. See [Moments](Moments.lean),
[Geometric](Geometric.lean) and [Row](Row.lean).

If the rounded output vectors distinguished all inputs, finitely many
positive-energy rows would suffice to do so, by selecting a distinguishing
row for each pair. The product of their symbol weights would have total
mass at most one on the inputs. The tangent inequality for the exponential
then bounds the logarithm of the number of inputs by the average total cost.
But

$$
9B|S|+\tfrac32|S|(\log q+3)<2|S|\log(2q).
$$

Thus two distinct inputs agree after rounding in **every** row.
Subtract them to obtain the desired nontrivial pair of length at most
$4q|S|$. The exact identity implies $V\ne0$. All counting is finite.
See [Counting](Counting.lean), [Collision](Collision.lean) and
[Convolution](Convolution.lean).

# A logarithmic number of colours always suffices

Let $p$ be a prime and let $a_1,\dots,a_k$ be integers of which no non-empty subset sums to $0$
modulo $p$, with $k\ge 2$ and $p>4(k-1)$.

**Proposition.** The non-zero residues modulo $p$ have a colouring with at most

$$\bigl(4(k-1)\bigr)^k\,\bigl(1+\lceil\log_2(p/4)\rceil\bigr)$$

colours and no monochromatic solution of $a_1x_1+\dots+a_kx_k\equiv 0 \pmod p$. For $k=3$ this is
$512\,(1+\lceil\log_2(p/4)\rceil)$.

The question of Fox and Kleitman asks for a number of colours that does not depend on $p$. The
proposition leaves a factor $\log p$. It is not checked by Lean.

## Proof

Multiplying all coefficients by a unit does not change the solutions, and the sum of the coefficients
is not $0$, so assume $a_1+\dots+a_k\equiv 1$. Put $M=4(k-1)$. For a non-zero residue $u$ write
$\theta_j(u)\in(0,1)$ for the fractional part of $a_ju/p$ and $\lvert u\rvert$ for the least absolute
residue. The *label* of $u$ is $(\lfloor M\theta_1(u)\rfloor,\dots,\lfloor M\theta_k(u)\rfloor)$, and
$\sigma(u)$ is the sum of its entries.

*Step 1: a label whose sum $\sigma$ is not congruent to $-1,\dots,-(k-1)$ modulo $M$ has no
solution.* Let $u_1,\dots,u_k$ have the label $(i_1,\dots,i_k)$. Then $\theta_j(u_j)$ lies in
$[i_j/M,(i_j+1)/M)$, and it is not the left end: $\theta_j(u_j)=c/p$ with $0<c<p$, and
$c/p=i_j/M$ would give $p\mid Mc$. So $\sum_j\theta_j(u_j)$ lies strictly between $\sigma/M$ and
$(\sigma+k)/M$. If $a_1u_1+\dots+a_ku_k\equiv0$, this sum is an integer $n$, so
$\sigma<nM<\sigma+k$ and $\sigma\equiv-1,\dots,-(k-1)\pmod M$.

*Step 2: if $\lvert u\rvert\ge p/4$, the label of $u$ is one of those.* Since the coefficients sum to
$1$, $\sum_j\theta_j(u)=n+\{u/p\}$ for an integer $n$. Also $M\sum_j\theta_j(u)=\sigma(u)+f$ with
$0<f<k$, the sum of the fractional parts of the $M\theta_j(u)$. Hence
$\sigma(u)\equiv M\{u/p\}-f\pmod M$. If $\sigma(u)\equiv-r$ with $1\le r\le k-1$, then $M\{u/p\}$ is
within $k-1$ of a multiple of $M$, so $\lvert u\rvert<(k-1)p/M=p/4$.

*Step 3: scales.* For a non-zero residue $x$ let $t(x)\ge0$ be least with $2^t\lvert x\rvert\ge p/4$.
For $t(x)>0$ we have $2^{t-1}\lvert x\rvert<p/4$, so $2^t\lvert x\rvert<p/2$ and the residue
$u=2^{t(x)}x$ has $\lvert u\rvert\ge p/4$; for $t(x)=0$ this holds as well. Colour $x$ by the pair
$(t(x),\text{label of }2^{t(x)}x)$. If $x_1,\dots,x_k$ have one colour, the residues
$u_j=2^tx_j$ have one label, which has no solution by Steps 1 and 2, and
$\sum_ja_ju_j=2^t\sum_ja_jx_j$. So $\sum_ja_jx_j\not\equiv0$. There are at most $M^k$ labels and
$t(x)\le\lceil\log_2(p/4)\rceil$. $\qquad\blacksquare$

## Check

[logbound.py](logbound.py) builds the colouring for $k=3$ and random admissible triples, and counts
the solutions inside each colour class.

```sh
python3 experiments/rado-modular-analogue/logbound.py 200003 2
```

It reports no monochromatic solution; for $p=200003$ the two triples use 3,250 and 3,570 colours on
200,002 residues, and for $p=20011$ they use 2,294 and 2,202.

## Why this does not give a bounded number

The scale $t(x)$ is part of the colour. Dropping it, or keeping it modulo a fixed number, allows
solutions whose members sit at different scales, and multiplying by a power of two modulo $p$ does not
keep the label of the other members. The [working notes](NOTES.md) say more.

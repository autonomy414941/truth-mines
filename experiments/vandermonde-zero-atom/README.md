# The zero atom of random Vandermonde matrices

How much of the spectrum of a random Vandermonde matrix collapses to zero?
In the square model with independent uniform phases the answer is zero.
For arbitrary phase laws,
the answer depends on the overlap of two measures on the circle.

Let $dx$ be probability Lebesgue measure on $\mathbb T=\mathbb R/\mathbb Z$.
For a Borel probability measure $\nu=f\,dx+\nu_s$ with $\nu_s\perp dx$, form
the $N$ by $M=M_N$ matrix $V$ with independent phases $x_j\sim\nu$ and columns
$$
v_N(x_j)=N^{-1/2}(e^{2\pi i kx_j})_{k=0}^{N-1}.
$$
Suppose $M/N\to c\in(0,\infty)$. The empirical eigenvalue laws of $V^*V$ and
$VV^*$ count multiplicities and have total mass one in their respective dimensions.

**Theorem.** Put $I=\int_{\mathbb T}\min(cf,1)\,dx$. Every subsequential weak
limit of the expected column Gram laws has mass $1-I/c$ at zero. For the row
Gram laws the mass is $1-I$. Almost surely, the same two conclusions hold for
every subsequential weak limit of the random laws, under any coupling across
dimensions. The row and column laws are tight, both pathwise and in expectation. The theorem determines the mass at zero
without requiring uniqueness of the full limiting law for general $\nu$.

For uniform phases the column mass is $(1-1/c)_+$. At $c=1$, a phase
uniform on an arc of length $a$ gives mass $1-a$, and a purely singular phase
law gives mass one. The latter includes singular continuous laws. These are
statements about limits of spectra. Eigenvalues at positive locations and
possible atoms there are outside the theorem.

**Square uniform near-zero bound.** Write $\mu$ for any weak limit in the
square uniform model. Both for expected laws and almost surely for sample laws,
$$
\mu([0,t])=O\!\left(\frac{\log|\log t|}{|\log t|}\right)
\quad(t\downarrow0).
$$

## Stratifying a uniform sample

For a matrix $B$ with $N$ rows, write $H_t(B)$ for the number of singular
values whose squares are at least $t>0$. It counts the same positive
eigenvalues in either Gram matrix and is Borel measurable by eigenvalue continuity.
Adding one column adds a positive rank-one
matrix to the row Gram, so interlacing increases $H_t$ by either zero or one.
After deleting the column being changed, inserting either its old or its
new value gives a count in the same
two-element set. Thus changing one column changes $H_t$ by at most one, even
though the row Gram difference can have rank two.

Start with the square matrix $V_{\rm u}$ of $N$ independent uniform phases. Fix an integer $L\ge1$. For $N\ge L$, partition
the circle into half-open arcs $A_j$ of lengths $k_j/N$ with integer $L\le k_j\le2L$.
For instance, take blocks of $L$ grid spacings and merge the remainder into the
last block. In each overfull arc keep the first $k_j$ sample points. Fill every
deficiency with fresh independent uniform points of that arc. Conditional on
the bin assignments the resulting matrix $W$, up to column order, has exactly
$k_j$ independent uniform points in each arc, independently between arcs.
This conditional law is the same for every assignment. For bin counts $B_j$
the number $D$ of replaced columns satisfies
$$
\mathbb E D=\tfrac12\sum_j\mathbb E|B_j-k_j|
 \le\tfrac12\sum_j\sqrt{k_j}\le\frac{N}{2\sqrt L}.
\tag{1}
$$

Write $h(x,y)=\log|e^{2\pi i x}-e^{2\pi i y}|$ and $h_{ij}$ for its mean
at two independent uniform points of $A_i,A_j$. The diagonal logarithmic
singularity is integrable. The circle mean of $h$ is zero. Indeed,
$\int_0^1\log|1-r e^{2\pi i x}|\,dx=0$ for $0<r<1$ by the mean value
property. For $1/2\le r<1$ the squared modulus is
$(1-r)^2+4r\sin^2(\pi x)$, giving an integrable logarithmic majorant in
absolute value and allowing $r\uparrow1$. Consequently
$\sum_{i,j} k_i k_j h_{ij}=0$.

The Vandermonde determinant gives $\log\det(W^*W)$ as $-N\log N$ plus
the sum of $h$ over **ordered distinct** columns. Within a bin this counts
$k_j(k_j-1)$ pairs. The points of $W$ are almost surely distinct. Therefore
$$
\mathbb E\log\det(W^*W)
=-N\log N-\sum_j k_j h_{jj}
\ge -N\log(4\pi L).
\tag{2}
$$
The bound uses the arc-length estimate $h_{jj}\le\log(2\pi k_j/N)$.
For eigenvalues $s$ of $W^*W$ we have $\sum \log^+s\le\sum s=N$.
Write $\log^-s=\max(0,-\log s)$. Each $s<t<1$ contributes at least
$|\log t|$ to $\sum\log^-s$, so
$N-H_t(W)\le(N-\log\det(W^*W))/|\log t|$.
Combining (1), (2), and interlacing gives the finite bound
$$
\frac{\mathbb E[N-H_t(V_{\rm u})]}{N}
\le \frac1{2\sqrt L}+\frac{1+\log(4\pi L)}{|\log t|}
=: b_L(t),\qquad N\ge L,\quad 0<t<1 .
\tag{3}
$$
Set $b(t)=\inf_{L\ge1} b_L(t)$ over integer $L$. Taking the size limit
first makes every fixed $L$ admissible. For each such $L$,
$\limsup_{t\downarrow0} b(t)\le1/(2\sqrt L)$, so $b(t)\to0$.
Choosing $L=\lceil|\log t|^2\rceil$
for small $t$ gives the claimed rate.

## A common sample with uniform phases

The overlap measure of $c\nu$ and $dx$ is $g\,dx$, where $g=\min(cf,1)$.
Independently draw Poisson processes on the circle with intensity measures
$Ng\,dx$, $N(dx-g\,dx)$ and $N(c\nu-g\,dx)$. Add the first process to each
of the other two to form a uniform sample $U$ and a target sample $T$.
Multiplicity is retained at atoms. Let $K$ count the common points and $J$
the total in $U$. Deleting $J-K$ columns and then adding the target-only
columns gives
$$
H_t(T)\ge H_t(U)-(J-K),\qquad \mathbb E(J-K)=N(1-I).
$$
An intensity of zero gives an empty process, so the construction includes
$I=0$, $I=1$ and $I=c$.

Each marginal has an iid list of phases conditional on its total, after
random ordering. Truncating the list or extending it with fresh iid points
gives the prescribed size and changes $H_t$ by at most the number of
deletions or additions. For $U$ this costs at most $\sqrt N$ in expectation.
For $T$ the cost is at most $\sqrt{cN}+|M-cN|=o(N)$. Applying (3) hence gives
$$
\liminf_N N^{-1}\mathbb E H_t(V)\ge I-b(t), \qquad 0<t<1 .
\tag{4}
$$

## An upper bound from Fourier projection

Fix a union $E$ of $m$ arcs. Let $P$ project onto the orthonormal grid
vectors $v_N(j/N)$ with circular distance from $j/N$ to $E$ at most $q_N/N$,
where $q_N=\lceil\sqrt N\rceil$. Each padded arc contains at most its length times $N$, plus one,
grid points. Hence $\operatorname{rank}P\le N|E|+m(2q_N+1)$
when the arcs have disjoint interiors, as we can arrange by merging them.
For $x\in E$, writing $r_j=N\,\mathrm{dist}_{\mathbb T}(x,j/N)$, the geometric
sum and $|\sin\pi y|\ge2\,\mathrm{dist}_{\mathbb T}(y,0)$ give
$$
|\langle v_N(x),v_N(j/N)\rangle|\le\frac{1}{2r_j}\quad(r_j>0).
$$
There are at most four grid points with $r\le r_j<r+1$ for any integer $r$.
Summing the squares for $r_j>q_N$ bounds $\|(1-P)v_N(x)\|^2$ uniformly by
$O(1/q_N)$.

Let $V_E$ be obtained by projecting the columns with $x_j\in E$ and keeping
the others. The sum of squared singular values of $V$ beyond
$\operatorname{rank}V_E$ is at most $\|V-V_E\|_F^2$ by the best low-rank
approximation theorem. For $t>0$ it follows that
$$
\begin{aligned}
H_t(V)&\le\operatorname{rank}V_E+t^{-1}\|V-V_E\|_F^2\\
&\le N|E|+m(2q_N+1)+\#\{j:x_j\notin E\}
     +O\!\left(\frac{M}{tq_N}\right).
\end{aligned}
$$
Holding $t$ and $E$ fixed, taking expectations and dividing by $N$ gives
$$
\limsup_N N^{-1}\mathbb E H_t(V)\le |E|+c(1-\nu(E)).
$$
The supremum of $c\nu(E)-|E|$ is the positive variation of $c\nu-dx$,
with mass $c\nu_s(\mathbb T)+\int(cf-1)_+dx=c-I$.
Finite unions of arcs suffice: for a positive Hahn set, choose a compact
subset and an open superset whose difference has arbitrarily small
$(c\nu+dx)$-measure, then cover the compact subset by finitely many arcs
inside the open superset. This argument also applies when $\nu$ charges
endpoints. We conclude that
$$
\limsup_N N^{-1}\mathbb E H_t(V)\le I \qquad(t>0).
\tag{5}
$$

## Passage to weak limits

The Gram traces equal $M$, so the first moments are $1$ for the column law
and $M/N$ for the row law. This gives tightness pathwise and in expectation.
Changing any one phase changes $H_t$ by at most one. McDiarmid's inequality
gives, for $u>0$,
$$
\mathbb P\bigl(|H_t-\mathbb E H_t|\ge uN\bigr)
 \le 2\exp(-2u^2 N^2/M).
$$
This is summable in $N$. By Borel–Cantelli, on a single event of probability
one, (4) and (5) hold for $H_t/N$ itself at all rational $0<t<1$. The same
argument transfers (3) after the size limit. No independence across sizes
is needed.

Let $d_N$ equal $N$ or $M$, and let $a=\lim d_N/N$, respectively $1$ or
$c$. The mass of $[0,t)$ in the corresponding law is $1-H_t/d_N$.
For any weak limit $\sigma$ along any subsequence, (4) and Portmanteau
on the relatively open $[0,t)$ give
$\sigma([0,t))\le 1-I/a+b(t)/a$ for rational $0<t<1$.
From (5), the prelimit mass of the closed $[0,t]$ has liminf at least
$1-I/a$, so Portmanteau gives $\sigma([0,t])\ge1-I/a$.
Sending rational $t\downarrow0$ proves both formulas. For the square
uniform law, bounding $[0,t]$ by $[0,s)$ with rational $t<s<2t$ in (3)
gives the stated closed-interval rate for all sufficiently small real $t$.

## Sources

Tucci and Whiting's square uniform experiment appears in Section VIII.A.
In Section IX they write “we conjecture that there is an atom at 0”.
Theorem 4 of the same paper shows determinacy of the limiting moments
and convergence for continuous densities, including uniform phases.
Ryan and Debbah derived the uniform limiting moments in Theorem 1 and
Proposition 1.
[Tucci and Whiting](https://arxiv.org/pdf/1010.0624) and
[Ryan and Debbah](https://arxiv.org/pdf/0802.3570).

In their follow-up, Tucci and Whiting report that further simulations suggested
the absence of a zero atom and write “we are unable to prove this result”.
The square uniform theorem above proves that conclusion.
[Tucci and Whiting, Section 6, after equation (67)](https://arxiv.org/pdf/1202.3184).

Nordio and Chiasserini's Theorem 5.2 relates the nonuniform row Gram law
under its density hypotheses to a mixture of uniform laws. In one
dimension their aspect is $\beta=1/c$ and their squared singular values
are scaled by $N/M$, a factor with positive limit. Substituting the uniform
row mass $(1-1/\beta)_+$ at local aspect $\beta/f(x)$ gives
$\int(1-cf)_+\,dx=1-I$ including the uncovered region. The mixture formula
itself leaves the uniform zero mass to be evaluated.
[Nordio and Chiasserini, equation (3) and Theorem 5.2](https://arxiv.org/pdf/1009.0619).

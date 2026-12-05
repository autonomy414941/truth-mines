# An unconditional two-thirds error bound for spherical logarithmic energy

For every integer $N\ge2$ we give a deterministic polynomial-bit-time algorithm producing distinct **rational** points $X_N\subset S^2$ with
$$
 \left|E(X_N)-B_N\right|\le C N^{2/3},\qquad
 B_N=(\tfrac12-\log2)N^2-\tfrac12 N\log N+C_{\rm BHS}N.
 \tag{1}
$$
Here $E=\sum_{i\ne j}-\log|x_i-x_j|$ uses Euclidean chord length and ordered pairs, all logarithms are natural, $C$ is absolute, and
$$
 C_{\rm BHS}=2\log2+\tfrac12\log(2/3)+3\log(\sqrt\pi/\Gamma(1/3)).
$$
In particular the minimum has the all-cardinality upper bound $E_N\le B_N+O(N^{2/3})$. The proof gives the same two-sided estimate for arbitrary relative rotations of the constant-population runs in the ideal construction. The generator requires no search over rotations.

Kabra et al. introduced the terrace construction and the seam/stretch balance underlying the exponent. Their Theorem 4.3 for their optimized populations gives a leading excess constant under their locality assumption (A). Here an integer partition adapted to distance from the poles permits a direct summation of *all* interactions. Chandler's independent staggered-ring argument already bounds the limsup of the linear coefficient along all cardinalities. Our result quantifies the error and supplies a uniform algorithm with rational output. Formula (1) is relative to the explicit triangular benchmark. If one invokes Chandler's separate finite lower bound $E_N\ge B_N-5{,}000{,}000$, (1) implies $0\le E(X_N)-E_N=O(N^{2/3})$. Identifying just the limiting coefficient with $C_{\rm BHS}$ would give $E(X_N)-E_N=o(N)$. The proof of (1) uses no crystallization or finite lower bound. Smale's requested $O(\log N)$ accuracy remains open in the uniform algorithmic setting. See [sources.md](sources.md).

## Equal-area rows and a finite energy identity

Write $x=N(1+z)/2\in[0,N]$ for mass latitude. The surface probability measure in this coordinate projects to $dx/N$. Set
$$
 u=x/N,\qquad v(x)=x(1-x/N),\qquad
 t(x)=\tfrac12\log\big(x/(N-x)\big),\qquad t'=1/(2v).
$$
Partition $[0,N]$ into consecutive intervals of positive integer lengths $r_i$ and put a regular $r_i$-gon at the midpoint $x_i$ of each interval with initial longitude $\phi_i$. Let $F(x)=\sum_{x_i\le x} r_i$. Define $b_i=r_i^2/(2v(x_i))$. With $I=1/2-\log2$, the exact identity is
$$
\begin{split}
 E-I N^2+\tfrac12 N\log N
  &= \int_0^N \frac{(F(x)-x)^2}{2v(x)}\,dx
     +\sum_i \frac{r_i}{2}\log(2/b_i)\\
  &\quad -2\sum_{i<j} g_{ij}\log\big|1-e^{-L_{ij}(t_j-t_i)+\mathrm i L_{ij}(\phi_j-\phi_i)}\big|,
 \tag{2}
\end{split}
$$
where $t_i=t(x_i)$, $g_{ij}=\gcd(r_i,r_j)$, and $L_{ij}=\operatorname{lcm}(r_i,r_j)$.

Indeed the angular average of the kernel at two heights $u,w$ is
$K(u,w)=-\log2-\frac12\log\max(u,w)-\frac12\log(1-\min(u,w))$.
This follows by factoring the larger stereographic radius out of the chord and averaging $\log|1-q e^{\mathrm i\theta}|$, whose mean is zero for $0\le q\le1$ (at 1 by the integrable log-sine formula). The uniform potential equals $I$, by rotational invariance and integration at a pole. Replace each polygon by its uniform circle of mass $r_i$, initially keeping its self-energy. The excess over $I N^2$ is the energy of the mass-zero difference from the uniform distribution. Write $-\log\max(u,w)=\int_0^1 {\bf1}_{u,w\le s}\,ds/s$ and use the reflected identity for the minimum term. Squaring the cumulative discrepancy and changing variables gives the integral in (2). These integrals converge, including at the poles, because the discrepancy vanishes linearly there. The indicator expansions also justify the calculation by truncation.

On the same circle, the off-diagonal chord product per vertex of the regular polygon is $r_i(2\sqrt{u_i(1-u_i)})^{r_i-1}$, by differentiating $Z^{r_i}-1$. Subtract the uniform self-energy $r_i^2 K(u_i,u_i)$. The resulting correction per vertex is $\log(2\sqrt{u_i(1-u_i)}/r_i)$, giving the second term of (2) after adding $\tfrac12 N\log N$. For two circles, the $r_ir_j$ phase differences cover each $L_{ij}$-th root exactly $g_{ij}$ times up to a common rotation. Factoring $1-Z^{L_{ij}}$ gives the last sum. This cyclotomic formula for pairs of rings is also Kabra et al., §4.1.

## Integer construction

The two pole-to-equator intervals have integer masses $M=\lfloor N/2\rfloor,\lceil N/2\rceil$. In each, with distances measured from its pole, cut at $M,\lfloor M/2\rfloor,\lfloor M/4\rfloor,\ldots,0$. A slab of mass $m$ starts at distance $m$ or $m-1$ from that pole. Split it into $J=\lceil m^{1/6}\rceil$ consecutive integer blocks as equally as possible. In each block of length $B$ with midpoint $a$ take
$$
 k=\max\{1,\min\{B,\lfloor B/\sqrt{A_N v(a)}\rfloor\}\},\qquad
 A_N=2\pi\sqrt3+O(N^{-2}).
$$
Use the positive rational approximation specified in the generator (the proof also works with $A_N=2\pi\sqrt3$). Write $B=kr+s$, $0\le s<k$. Make $k-s$ rows of size $r$ followed by $s$ of size $r+1$, read in increasing mass latitude. Each nonempty group is a run. Stagger successive rows in a run by half an angular step, i.e. alternate longitudes $0,\pi/r_i$, plus an optional common rotation for the run.

All implicit comparison constants below are absolute. Except for the bounded-size pole slabs, $v(x)\asymp m$ on each slab by $v(x)\asymp\min(x,N-x)$ and the integer cuts, including the possible half-unit displacement of the equatorial split. We have
$$
 B\asymp m^{5/6},\quad k\asymp m^{1/3},\quad r_i\asymp\sqrt m,
 \quad b_i=b_0+O(m^{-1/6}),\quad b_0=\pi\sqrt3.\tag{3}
$$
Indeed integer rounding of $k$ incurs relative error $O(m^{-1/3})$ for large $m$, the second rounding of the population incurs $O(m^{-1/2})$, and $|v(x_i)-v(a)|\le B/2$ by $|v'|\le1$. Slabs of bounded mass satisfy the comparisons with enlarged constants because row midpoints have distance at least $1/2$ from either pole. In particular the $b_i$ lie in a fixed compact subinterval of $(0,\infty)$. There are at most $2J$ runs in a slab, of total endpoint weight $O(m^{2/3})$ when each endpoint is weighted by the population of its adjacent row. Summing this bound over both geometric sequences gives $O(N^{2/3})$. Masses on a hemisphere are successive differences of the halving sequence, so the sum of their positive powers $m^q$ is $O_q(N^q)$.

## The continuum term and the cost within each run

On a row interval of length $r$ the absolute discrepancy in (2) is the distance to the nearer interval endpoint except at the midpoint, a null set. Its squared integral is $r^3/12$. On a nonpolar slab replacing $1/(2v(x))$ in this integral by its midpoint value incurs error $O(r^4/m^2)=O(1)$ per row, by the derivative bound. The pole interval has length one and finite error $O(1)$ because the numerator vanishes quadratically at its outer endpoint. Thus the integral contributes $\sum_i r_i b_i/12+O(\sqrt N)$ because each slab has $O(\sqrt m)$ rows.

Consider a run with population $r$ in a nonpolar slab. For two rows $h\ge1$ steps apart in that run, $x_{i+h}=x_i+hr$. Integration of $t'=1/(2v)$ gives
$$
 w=r(t_{i+h}-t_i)=h b_i+O(h^2/\sqrt m),\qquad
 \min(w,hb_i)\ge c h.\tag{4}
$$
For the error use $r(hr)^2/m^2=O(h^2/\sqrt m)$. The derivative in $w$ of $\log|1-(-1)^h e^{-w}|$ is bounded in magnitude by $e^{-w}/(1-e^{-w})$. Using (4) in the same-run sum therefore costs $O(r/\sqrt m)=O(1)$ per starting row. Extend the frozen sum over $h$ from the last available neighbor to infinity. Across a run of any length this costs $O(r\sum_{h\ge1}h e^{-c h})=O(r)$, since at most $h$ starting positions miss their $h$-th neighbor. These conclusions also hold on the one-point polar slab.

Combining the first two terms of (2) and the same-run terms gives
$$
 \sum_i r_i\Phi(b_i)+O(N^{2/3}),\qquad
 \Phi(b)=\frac b{12}+\frac12\log(2/b)
         -2\sum_{h\ge1}\log|1-(-1)^h e^{-hb}|.
 \tag{5}
$$
The seam estimate below controls the remaining, actual interactions at all separations.

## Uniform estimate for interactions across runs

Call an interval between two row centers ordinary if its endpoints lie on the same side of $N/2$, or if one lies in $[N/8,7N/8]$. For an ordinary interval, $v(x)\le C\max(v(x_i),v(x_j))$ throughout, by monotonicity on each hemisphere or by the central endpoint. Introduce the length element $d\ell=dx/\sqrt{v(x)}$. Each row has $\ell$-length comparable to one, as does either half of it. This follows from (3) in the interior and from integrating $x^{-1/2}$ on the unit polar interval (and its reflection). Therefore $\ell(x_j)-\ell(x_i)\asymp h=j-i$. On an ordinary interval $L_{ij}\ge\max(r_i,r_j)\ge c\sqrt{v(x)}$, so
$$
 L_{ij}(t_j-t_i)\ge c h.
$$
The absolute value of the log in (2) is at most $C e^{-c h}$, uniformly in the phases, by the convergent log series. Charge an ordinary cross-run pair to any boundary it crosses. At a boundary after row $b$, at most $h$ pairs of lag $h$ cross it. For such pairs $g_{ij}\le r_i\le C(r_b+h)$, since $r_s\asymp\sqrt{v(x_s)}$ for every row $s$ and $|d\sqrt v/d\ell|=|v'|/2\le1/2$. Thus the charge per boundary is $O(r_b+1)$. The endpoint weight bound after (3) applies.

The remaining pairs have one endpoint below $N/8$ and the other above $7N/8$. They satisfy $t_j-t_i\ge\log 7$. For $R=\max(r_i,r_j)$, the individual contribution is $O(R e^{-R\log7})$. There are $O((1+R)^4)$ possible pairs with maximum population at most $R$ because each endpoint is within $O(R^2)$ mass of its pole by (3), and rows have mass at least one and centers separated by at least one. The sum over integer $R\ge1$ is $O(1)$. For example, the first and last rows both have size one and their exponent is exactly $\log(2N-1)$, although their row-index distance is of order $\sqrt N$. Altogether the omitted cross-run sum in (5) is $O(N^{2/3})$.

## The triangular coefficient

Put $y=b/(2\pi)$, $\tau=1/2+\mathrm i y$. The defining product for the Dedekind eta function gives
$$
 \Phi(b)=-\tfrac12\log\pi-\log\big(\sqrt y\,|\eta(\tau)|^2\big).
$$
The factor inside the log is modular invariant by the classical eta transformation laws. At $\tau_0=e^{\mathrm i\pi/3}$ the map $\tau\mapsto1-1/\tau$ fixes the point and its differential is multiplication by $1/\tau_0^2=e^{-2\pi\mathrm i/3}$, so the differential of the invariant vanishes there. In particular $\Phi'(b_0)=0$. The smoothness and a uniform bound on the second derivative on the compact range in (3) also follow directly by termwise differentiation in (5). The classical discriminant $-3$ eta value
$$
 |\eta(\tau_0)|^2=\frac{3^{1/4}\Gamma(1/3)^3}{4\pi^2}
$$
gives $\Phi(b_0)=C_{\rm BHS}$ as in Bétermin–Sandier §7.3 and Kabra et al., Appendix E. Consequently the strain in each slab is bounded by $C\sum_{i\text{ in slab}}r_i m^{-1/3}=C m^{2/3}$. Summation proves (1) for the ideal rings.

## Rational output and complexity

Run `python3 construct.py N` to print one exact rational triple per line. The row plan uses integer division and roots plus a dyadic approximation to $2\pi\sqrt3$. With $D=2^{10\operatorname{bitlength}(N+2)}$, the alternating series for Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and an integer square root give error $O(D^{-1})$. The integer floors in the construction use these rational inputs throughout, avoiding real-number comparison at ties.

For each row, round $\sqrt{\min(x,N-x)/\max(x,N-x)}$ down to a multiple of $1/D$. The rational circle map $t\mapsto((1-t^2)/(1+t^2),2t/(1+t^2))$ gives its absolute height and horizontal radius. Reflect the height in the southern hemisphere. For longitude rotate by a multiple of a quarter turn to reduce the residual half-angle to $[-\pi/8,\pi/8]$. Alternating sine and cosine Taylor series truncated after a term of size at most $1/D$, followed by dyadic rounding of their ratio and the same circle map, give rational unit-circle coordinates. The first omitted terms bound the errors, the cosine is bounded away from zero, and the circle map has derivative of norm at most two. Each spherical output point thus has exact norm one and lies within $O(D^{-1})$ of its ideal point. All series require $O(\log N)$ terms involving rationals of bit size polynomial in $\log N$, including their intermediate powers and factorials. The total bit cost is $N\,\mathrm{poly}(\log N)$.

Different ideal rows have height separation at least $2/N$. Within one row of size at least two the nearest chord is $4\sqrt{v(x_i)/N}\sin(\pi/r_i)\gg N^{-1/2}$ by (3). Hence the energy change from rounding is $O(N^3/D)$ for sufficiently large $N$, using the mean value theorem for each log. For completeness, the explicit roundings preserve distinctness at every $N\ge2$. The latitude circle map moves a point by at most $2/D$. For longitude the error in the half-angle is at most $1/D$ from the dyadic Machin approximation, and each Taylor remainder is at most $1/D$. As the approximate cosine exceeds $0.9$, the rounded tangent differs from its ideal value by at most $6/D$, giving a longitude displacement at most $12/D$. The ideal same-row chord is at least $4\sqrt{(1/(2N))(1-1/(2N))}\cdot 2/N>2/N^2$, using $r_i\le N$. The total displacement $14/D<1/(2N^2)$ suffices. Enlarge the absolute constant in (1) for the finitely many small cardinalities.

## Verification

`verify.py` checks integer block sizes and stagger offsets, exact rational sphere membership and distinctness, and the full identity (2) against direct squared-chord products for populations two and four. `independent.py` directly multiplies chords in cyclotomic fields for 66 pairs of polygons of sizes one through six. It tests ordered and unordered products, shared vertices, phase, sign and exponent controls, and independently repeats hexagonal cases in $\mathbb Q(\sqrt{-3})$. Run both with `python3 -E -B -O`. The estimates uniform in $N$ are proved above.

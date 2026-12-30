# Ordered local errors and a stronger joint Peierls exponent

30 December 2026, w-9c5a. Proof for review. The setting is the ordinary homogeneous periodic 4D SU(2) Wilson law, with the exact normalized centered 81-shift transitions and arbitrary positive deterministic precisions. This strengthens [the repeated-probe estimate](tiled.md). It uses the thermal rectangle estimates there, based on w-7d21's *The signed replica estimate XXXIV*, and the local deterministic inequality from [the classical bound](classical.md). The new ingredient is to control how many exceptional inputs occur **inside** a measurement patch. A [lacunary example](lacunary.md) defeats the corresponding purely pathwise conversion from one common run modulus.

## 1. Two conclusions

Use the periods, shifted dyadic tilings and enlarged-patch multiplicity $D$ of the repeated-probe estimate. Its absolute dyadic tile constant can be increased throughout. At a given measurement depth $K$ abbreviate
\[
 m=2^K,\qquad A=\min\left(\beta,\min_{1\le i\le K}2^i\kappa_{i-1}\right),
 \qquad B=\min\left(\beta,\min_{1\le i\le K}\kappa_{i-1}\right),\qquad
 \ell_d=1+\log_2 d .
\]
Empty inner minima are infinite. Let $q$ be a terminal plaquette chord. For all $p\ge1$ the repeated-tile probability satisfies
\[
 \left\|\mathbf1_{\{q>C(\sqrt{pm/A}+\ell_m m/A)\}}\right\|_{1,\rm rep}
                                                \le C e^{-p} .
 \tag{1}
\]
Here repetition is of the **entire experiment** in a tile of side $D_0m$, with the measured face based at distance at least $D_0m/8$ from the tile boundary. The power $1/N$ in the repeated probability is the reciprocal of the number $N$ of tiles. See (4) in the repeated-probe estimate. All constants below are absolute. In particular the logarithmic loss in the old $p\ell_m m/A$ term is now attached only to the ordinary error $\ell_m m/A$.

For a threshold $0<u\le2$ write
\[
       R=\frac{A u^2}{m},\qquad
       H=\frac{A u}{m\ell_m}.
\]
For $H\ge C_0$ there is a stronger bound
\[
 \left\|\mathbf1_{\{q\ge u\}}\right\|_{1,\rm rep}
     \ \le\ C\exp\left[-c\min\big\{B u^2,\ R^{4/3},\ RH\big\}\right].
 \tag{2}
\]
For example if $m\ell_m^2\le A$, then $H\ge\sqrt R$ and the last term can be dropped at **all** thresholds, changing absolute constants. If in addition all $\kappa_i\ge c_0\beta$, this gives the all-threshold rate
\[
                 W(u)=\min\{\beta u^2,(\beta u^2/m)^{4/3}\}.
 \tag{3}
\]
The constant in this version may depend on $c_0>0$. For fixed thresholds and the logarithmic schedule of the two-copy calculation, $B\asymp A\asymp\beta$ on the growing window $m\log(2m)=o(\beta)$. At $m\le O(\beta^{1/4})$ (3) gives the full order-$\beta$ price for a fixed-size excursion. It does not establish order-$\beta$ pressure at all thresholds on these growing scales.

For an arbitrary finite nonempty list of readings, use the parameters of each reading separately. A repeated-tile upper bound $C\exp[-cW_i(u_i)]$ in (1)–(3) gives
\[
     \Pr(q_i\ge u_i\text{ for every }i)
            \le \exp\left[\big(C'\#I-c'\sum_i W_i(u_i)\big)/D\right].
 \tag{4}
\]
This follows from Section 5 of the repeated-probe estimate, by coloring disjoint dyadic subfamilies and applying the mixed-size chessboard inequality to the conditional probabilities given the bare field. One can use rate zero outside the range in (2). On a single level the covering multiplicity for distinct faces is bounded by an absolute constant. In the regime of (3) the exponential moment of $c\sum_p W(q_p)$ is bounded by the exponential of a constant times the number of sites, by the threshold expansion in [the pressure argument](pressure.md).

## 2. Ordered estimates on one repeated tile

We prove (1). We may suppose
\[
                         (p+\ell_m)m/A\le\varepsilon
 \tag{5}
\]
for a sufficiently small fixed $\varepsilon$. Otherwise the chord bound 2 suffices with an increased constant. Work in a box of size $O(m)$ with the backward cones in its interior. Use a dyadic frame grid with largest spacing $T=16m$ and initial coordinate-order paths to the $T$-grid vertices of a box of side $4T$, as in Section 2 of [the curvature calculation](undifferenced.md). All the rectangle comparisons below fit in an enlarged box of size $C m$. Take $D_0$ large enough for the margins in (8) of the repeated-probe estimate, including a fixed enlargement for the smaller tiles below.

At dyadic spacing $d\le T$ there are at most $N_d=C_*(m/d)^4$ indices in any of the grid arrays used below, with $C_*$ a fixed large fourth power of a dyadic integer. Pad with zeros. For a nonnegative array $X$ let $X^*(r)$ be its $r$-th largest value, $1\le r\le N_d$. Put
\[
 h_d(r)=1+\log(N_d/r),\qquad
 F_d(r)=\sqrt{d/A}\,[\sqrt{h_d(r)}+\sqrt p\,r^{-1/8}],
 \qquad G_d(r)=(d/A)\ell_d h_d(r).
 \tag{6}
\]
We will prove the bound $C(F_d+G_d)$ for the ordered link chords at stride $d$, in a single good frame. In particular $h_m(1)$ is constant.

Here are the probability estimates needed to construct a good event for this deterministic induction. Its complement will have $L^1$ repetition norm at most $C e^{-p}$. All unions of bad events within the experiment use Minkowski for the repetition norm. The independent draws in copies are always made conditionally on their local bare inputs.

**Local rectangles.** In a cell of side $d$, take an array entry which is the square root of a weighted sum of squared bare rectangle chords in a $C d$-neighborhood, with deterministic nonnegative weights of total at most a fixed constant and sides at most $C d$. An entry can depend on $d$ and position. It need not be the same list in different cells. With an absolute number of such arrays at each $d$, we have simultaneously
\[
                    X_d^*(r)\le C\sqrt{d/A}\,
                                   [\sqrt{h_d(r)}+\sqrt{p/r}].
 \tag{7}
\]
In fact a single entry, under repetition on a suitably shifted grid of tiles of side $D_1d$ with $D_1$ fixed dyadic and sufficiently large, has norm at order $2k$ bounded by $C\sqrt{kd/\beta}$. This is the thermal rectangle estimate (8) there and Minkowski at order $k$ on the squares. Thus a threshold $t$ has repeated probability at most $C e^{-c\beta t^2/d}$ on this smaller tiling. Choose $D_0$ large enough that the periods have the divisibilities required also at $T$.

For a specified set of $r$ different cells require $X_d\ge t$ and repeat the requirement in **all** large experiment tiles. The resulting cell neighborhoods have bounded covering multiplicity on the $D_1d$ scale. They are on a $d$ grid within each large tile and at macroscopic distance from the boundaries. The shifted-grid packing proof of (4) applied to the small-tile input therefore bounds the probability by $\exp(Nr(C-c\beta t^2/d))$. Taking the $N$-th root, then summing over the $\binom{N_d}r\le\exp(rh_d(r))$ subsets, proves (7) except for a repeated probability at most $\exp(-p-3r h_d(r))$ per rank with an appropriate constant. These bounds sum to $C e^{-p}$ over ranks and dyadic $d$: use $r h_d(r)\ge r$ and $r h_d(r)\ge 1+\log N_d$.

**Unit frames.** Denote by $H_x$ the unnormalized convex interpolation, obtained by independent fair rounding to the bracketing coarser coordinates, followed by coordinate-order transport to $x$. The recursion is linear before the final radial normalization. With the large-tile norm at order $2k$, the difference of $H_x$ from direct coordinate-order transport is bounded by $C\sqrt{k m/\beta}$. Indeed a path has boundedly many runs of length $O(d)$ per dyadic scale. Sort the finest tail first, merging runs to at most one per axis before inserting the next scale. Each stage uses boundedly many interchanges costing $C\sqrt{kd/\beta}$ by (8) there. Sum the geometric series and average paths. By Markov at order comparable to a small multiple of $\beta/m$, the event of any $|H_x|<3/4$ has repeated probability at most $C m^4 e^{-c\beta/m}\le C'e^{-p}$ by (5). Use the unit frames $h_x=H_x/|H_x|$ on the complementary event, inherited at the vertices of each grid. Outside use arbitrary measurable unit frames for defining the innovations.

**Innovations.** At stride $d\ge2$ let $w^d$ be the chord of the relative draw from its normalized mean, set to zero if the input mean has norm below $1/2$. Let $\eta^d$ be the corresponding unscaled imaginary part in the inherited frame with the same truncation. Then $w^d$ satisfies (7) by the conditional independent spherical cap estimates at precision $\kappa_{\log_2 d-1}\ge A/d$. The same holds for the norm of the linear innovation sum at each $n$,
\[
                 Y_n=\sum_{2\le d\le n}^{\rm dyadic}
                                      C_1^{\log_2(n/d)}\eta^d ,
 \tag{8}
\]
with $d$ replaced by $n$ in (7). For each fixed link this sum has subgaussian tails of scale $C\sqrt{n/A}$ conditional on **all** bare links. In each step the truncated components are centered subgaussian given the past. Use the uniform row Euclidean norm of $C_1^l$ from Section 3 of [the run estimate](runs.md), and iterate conditional exponential moments with $\sum_{d\le n}d/A\le 2n/A$. To bound a simultaneous exceedance for $r$ links, select at least $c r$ with disjoint backward cones by bounded degree on the $n$ grid. Their randomizations are independent given the bare input. This applies within every copy and across copies. It gives the same subset bound as for rectangles after the repetition root, and the same union calculation proves the assertion. No conditioning on the good event enters these estimates.


## 3. Frames and sparse averages

We work deterministically on the preceding event. The following elementary convention is useful throughout. Bounds on $X^*(s)$ by the expressions (6) also bound the square or fourth mean root of the largest $s$ entries by the same expression times a constant. Indeed for $a<1$, $\sum_{i\le s} i^{-a}\le C_a s^{1-a}$, and averages of fixed powers of $h_d(i)=h_d(s)+\log(s/i)$ are bounded by a constant times the respective power of $h_d(s)$. We use (7) directly at the level of ranks, or weaken $r^{-1/2}$ there to $r^{-1/8}$ for this convention. A weighted average of mass at most $C$ and atoms at most $C/s$ has the same upper bounds for the corresponding moments by ordering. Fixed constant changes in $s$ are harmless, clipping to $[1,N_d]$. To bound a rank of a sum one can take the average over an arbitrary subset of that rank size, then use the triangle inequality.

### Aligned edges

On the grid of spacing $d$ take the maximum over coordinate edges from a vertex $x$ of
\[
                     b_d(x)=|H_x U_{[x,y]}-H_y|,\qquad y=x+d e_\mu ,
\]
with admissible endpoints. Include reversed edges by a bounded-neighbor enlargement. In the common interpolation, couple transverse roundings identically for $x,y$. Along $\mu$ the rounded points agree with probability $1/2$ and otherwise are the endpoints of a single determined old edge. Commuting the coordinate-order connectors costs a bounded sum of rectangle chords with sides $O(d)$ and endpoints in the local $d$ grid. This follows by sorting the two paths to the same end within this box, with immediate backtracks canceled. Convexity puts $1/2$ outside the old-edge bound. At the $T$ grid we use boundedly many $O(T)$ interchanges of the initial paths.

Let $X_d$ include these finitely many local rectangle tests by a sum of squares as in (7). Iterating the recursion gives
\[
      b_d(x)\le C \sum_{d\le a\le T}^{\rm dyadic}
                    (d/a)\max_{z:\,|z-x|\le C a} X_a(z)
 \tag{9}
\]
with the maximum over the $a$ grid. Only a bounded number of axes and neighbors are used. In particular no constant larger than $1/2$ multiplies the inherited error per doubling. Each entry at scale $a$ occurs near at most $C(a/d)^4$ vertices at scale $d$. At rank $s$ the maximum in (9) is bounded by (7) at rank comparable with $\max(1,s(d/a)^4)$ up to fixed factors. To pass from this bound to the average over $r$ entries, the $\sqrt{h}$ term costs $C\sqrt{h_d(r)}$ since $N_a=N_d(d/a)^4$. The other term costs $C\sqrt p\min(1,(a/d)^2/\sqrt r)$ by summing $s^{-1/2}$. Inserting $d/a$ and the square-root scale in (7), use
\[
      \sum_{a\ge d}^{\rm dyadic}
           \sqrt{d/a}\min(1,(a/d)^2/\sqrt r)\le C r^{-1/8}.
 \tag{10}
\]
Split at $a/d=r^{1/4}$. Thus $b_d^*(r)\le C F_d(r)$. The exponent $1/8$ describes the dilution of an exceptional coarse edge through the interpolation. Keeping $1/2$ in the exponent of the rank would fail already for one exceptional ancestor with $16^j$ descendants of relative size $2^{-j/2}$ in fluctuation units.

### All starting points

For each positive dyadic run of length $d\le m$ from an arbitrary bare site $x$ in the required region write
\[
           b'_d(x)=|h_x U_{[x,x+d e_\mu]}-h_{x+d e_\mu}|.
\]
Use maxima over the finitely many axes. We claim that for any weights on the starting sites of total mass at most a fixed constant and individual weights at most $C/(s d^4)$,
\[
                \left(\sum_x w_x b'_d(x)^2\right)^{1/2}
                                        \le C' F_d(s).
 \tag{11}
\]
We give details since using maxima over the $d^4$ possible starting points can introduce an additional logarithm. Radial normalization on the unit event costs a fixed Lipschitz factor and commutes with right multiplication. Expand the two unnormalized frames as averages of paths from nearby $d$-grid points followed by descending tails. The old points differ by $O(d)$, so their direct connecting paths use only a bounded number of aligned $d$-edges. Use (9) at scale $d$ for those mismatches. The two tails can be sorted separately in ascending order of spacing. At stage $a<d$, the already sorted finer tail has at most one run per axis. Merging it with the spacing-$a$ connector costs boundedly many rectangle interchanges in a $C a$-neighborhood of the relevant endpoint. At $d$ the two sorted tails, the length-$d$ run and the old-point connection require boundedly many further interchanges in a $C d$ box.

For precision about this list of tests, in each coordinate a corner used in sorting at stage $a$ is either the endpoint coordinate or a multiple of the grid spacing $a$ within $C a$ of it. This is because the finer tail, after sorting and merging, runs from an $a$-grid point to the endpoint. In the last comparison also allow the endpoint coordinate plus or minus $d$ at spacing $d$. Thus there is an absolute bound on the number of possible interchanges for a **given** site and spacing, even after taking all rounding choices. The two endpoints are handled by translating the weights, with the same atom bound.

To handle site tests, a small subset of a cell might contain all its largest values. We use a logarithm of an exponential average within each cell. Let $Z_a(x)$ be the maximum over this bounded list of rectangle chords at a site. For each $a$ cell $C$ include
\[
           X_a(C)^2=\frac a A\log\!\left(
             \frac1{a^4}\sum_{x\in C}\exp\big(c_1 A Z_a(x)^2/a\big)\right).
 \tag{12}
\]
These entries also obey (7). For a smaller tile repetition, the exponential series and the thermal moment bound imply a constant $L^1$ repetition norm of each exponential for sufficiently small $c_1$. For the maximum use a sum over the fixed number of shapes. Minkowski at order one and Markov on the repeated product give the required tail at each cell. The proof by subsets is unchanged.

If $\omega_C=\sum_{x\in C} w_x>0$, Jensen for the conditional weights on the cell yields
\[
       \sum_{x\in C} w_x Z_a(x)^2
       \le \frac{\omega_C}{c_1}
          \left[X_a(C)^2+\frac a A
                          \log\frac{C' a^4}{s d^4\omega_C}\right].
 \tag{13}
\]
Each $\omega_C\le C'/(s(d/a)^4)$. Sum (13). The first term is bounded using (7) weakened to $F_a$ and the weighted rank convention. For the second use the concavity of $t\log(1/t)$ and at most $N_a$ cells, giving $C(a/A)h_d(s)$ since $N_a(a/d)^4=N_d$. This works also when the total mass is below one, using boundedness of $t\log(1/t)$ for $0<t\le1$. The square mean root at scale $a$ thus costs
\[
                  C\sqrt{a/A}\,[\sqrt{h_d(s)}
                           +\sqrt p\,s^{-1/8}(a/d)^{1/2}].
\]
For aligned $d$-grid errors use the already proved bound on $b_d^*$ and the fact that a bounded neighborhood of one vertex accounts for at most $C d^4$ starting points. Sum the geometric series in $a$ by the triangle inequality for the weighted square mean. This proves (11).


## 4. Closing the nonlinear ordered bound

Write $z_n$ for the array of full chords of the framed links at stride $n$. Use the boxes of indices required by the backward recursion and the bounded enlargements for the mask estimates, all in a fixed $O(m)$ region. To make this convention explicit, take the output indices first. For each smaller dyadic $d$ include in its box the sites within $C(n-d)$ in bare units of sites already required at $n>d$, for one fixed sufficiently large $C$. Every term below involves offsets bounded by a constant times $n$ when passing from $n$ to $d\le n/2$. The sum of such offsets is bounded by $C'(m-d)$. Enlarge the initial frame box by fixed multiples if needed. All total cardinality bounds in Section 2 still hold.

We show, for constants $L,J$,
\[
                     z_n^*(r)\le L F_n(r)+J G_n(r)
                 \qquad(1\le n\le m,\ n\text{ dyadic}).
 \tag{14}
\]
Consider any $r$ distinct test links on the $n$ grid and average their chords. Here and below there are at most four axes at a point. The following consequences of the linear mask decomposition (7) of the run estimate explain the weights that occur.

* When propagating link errors from grid $d$ to $n$, there is one term at each dyadic size $D$ between $d$ and $n$, up to bounded multiplicity. Each is bounded in absolute value by a constant times $D/d$ times a weighted average on the $d$ grid. Averaged over the test links, the weights have bounded total mass and atoms at most $C/[r(D/d)^4]$.
* For the initial link term, the size-$D$ contribution averages **sums** of the initial imaginary parts over straight runs of length $D$. The distribution of the starting points averaged over the test links has mass at most $C$ and atoms at most $C/(rD^4)$.

Indeed $S_1^{\log_2(D/d)}$ uses a tensor tent distribution with atom bound $(d/D)^4$ on translates of runs of $D/d$ steps. It is evaluated at the test link for $D=n$, and at boundedly many locations within $O(D)$ of one or the other test endpoint in the restricted endpoint differences for $D<n$. For fixed $D\le n$ there is bounded overlap of the supports as the test endpoint ranges over the $n$ grid. Expanding each run into separate links gives the first assertion by averaging the $D/d$ positions. Keeping the runs gives the second. Signs and reversals cause no change to these upper bounds.

For fixed $n,r$ put $h=h_n(r)$, $q_0=\sqrt p\,r^{-1/8}$ and $g_D=h+4\log(n/D)$. Constants in the following estimates allow for bounded rank changes. At size $D$ the input term is bounded by
\[
      C\sqrt{D/A}\,[\sqrt{g_D}+q_0]
                 + C(D/A)[\ell_D g_D+q_0^2] .
 \tag{15}
\]
For the product itself use (11) with $d=D$, $s=r$. Binary splitting as in the run estimate expresses the error from replacing the product's imaginary part by the sum as bounded by a sum of products of two subrun chords. At subrun size $d<D$ there are at most $D/d$ positions per initial run. For each position the weight is just a translate of the starting distribution. Bound each product by the sum of two squares and apply (11) with $s=r(D/d)^4$. This gives cost
\[
             C (D/d)(d/A)[g_D+q_0^2(d/D)]
\]
since $h_d(r(D/d)^4)=g_D$. Summing gives (15). At $n=1$ use the actual link chord via (11). The sum of (15) over $D$ plus the linear innovation contribution (8) is bounded by
\[
           C_1\,[F_n(r)+G_n(r)+(n/A)q_0^2].
 \tag{16}
\]
Use the geometric sums with factors $1+\log(n/D)$ in the numerators.

For the nonlinear remainder use the global recursion (10) of the repeated-probe estimate on the unit event. The error made at $d\to 2d$ is bounded by a constant times the local sum of $z_d^2$ and $(w^{2d})^2$. For the term at size $D\ge2d$ use the first mask assertion above, and transfer weights to the finitely many neighboring links. The atoms on the $d$ grid are at most $C/[r(D/d)^4]$, since the fixed factor $2^4$ is absorbed in $C$. By induction (14) and the weighted rank convention the cost is at most
\[
  C(D/d)\left[
     (1+L^2)(d/A)\{g_D+q_0^2(d/D)\}
                + J^2(d/A)^2\ell_d^2 g_D^2
          \right].
 \tag{17}
\]
The noise term obeys this same bound by (7) on the $2d$ grid. Summing first over $d<D$ and then over $D\le n$ gives at most
\[
    C_2\left[(1+L^2)(G_n(r)+(n/A)q_0^2)+J^2 G_n(r)^2\right].
 \tag{18}
\]
Here $\sum_{d<D}d/D\le1$, and $\sum_{D\le n} (D/n)^2 g_D^2\le C h^2$. These estimates concern **averages of absolute values** over the test links, so taking the top $r$ tests bounds the $r$-th largest value itself.

Finally
\[
        G_n(r)\le C\varepsilon,\qquad
            (n/A)q_0^2\le \sqrt{\varepsilon}\,F_n(r).
\]
For the first inequality use $h_n(r)\le C+4\log(m/n)$ and $\sup_{n\le m} (n/m)(1+\log(m/n))<\infty$. Choose $L$ large for (16), then $J$ large for the terms proportional to $G_n$ in (16) and (18), then $\varepsilon$ sufficiently small. The induction closes. The terminal plaquette chord is at most four times the largest terminal link chord. This proves (1).

## 5. Starting the local action bound at an intermediate scale

The estimate (1) implies, at every stride $d\le m$, the repeated probability bound $C\exp[-c(A/d)(q-C'\ell_d d/A)_+^2]$. The use of $A$ of the final depth is legitimate because earlier envelopes are larger. By (4) on distinct faces at one level and threshold integration, a **specified subset** $J_d$ of the faces satisfies
\[
     \mathbb E\exp\left[c(A/d)\sum_{i\in J_d}
                       (q_i-C'\ell_d d/A)_+^2\right]\le e^{C|J_d|}.
 \tag{19}
\]
This is a local exponential bound. It includes a displacement in the chord. Paying that displacement in squared energy costs at most $C |J_d|(\ell_d d/A)^2$.

Let $x=m/d$ be dyadic. By the local lower inequality in Theorem 1 of the classical bound, the event $q\ge u$ requires at least $c u^2$ in the sum of the following nonnegative costs in its backward region:

1. The sum of squared face chords at stride $d$, at most $C x^4$ terms.
2. For stride $a=2d,4d,\ldots,m$, the link costs $\mathcal D_f=|M_f|-\langle V_f,M_f\rangle$ of that step, at most $C(m/a)^4$ terms.

The regions for different repeated copies fit into disjoint tiles. For (19) on the union of $N$ copies, the reflected or displaced grids may not coincide. The one-level proof of (4) still applies to this union. Within a copy all faces use one grid and the correct transitions. Across copies the deeper cones of the measured faces are contained strictly in their respective experiment tiles. Packing disjoint subfamilies gives the same estimate, since each subfamily factors conditionally on the bare input and each of its smaller tiles is estimated on its own translate of the grid. Thus $|J_d|\le C N x^4$ in (19).

For each new draw at precision $\kappa$ the conditional expectation of $\exp(\kappa\mathcal D_f/2)$ is bounded uniformly, even for zero mean. In fact it is $g(\kappa|M_f|)/g(\kappa|M_f|/2)$ with $g(t)=e^t/z(t)\asymp (1+t)^{3/2}$ by the spherical cap integral. At step $a$ the precision is at least $\max(B,A/a)$. Hence for any $\lambda\le c\min(B,A/d)$, conditional Hölder with the constant function gives log moment at most $C\lambda a/A$ per link. Iterate conditional expectations in reverse order. For the chord terms use $q^2\le2(q-b)_+^2+2b^2$, (19), and Hölder to reduce its exponent to $2\lambda$. With $E$ the sum of both types of costs over all copies, this gives
\[
 \log\mathbb E e^{\lambda E}
       \le C\lambda N x^4 \left[\frac d A+
                                     \left(\frac{\ell_d d}A\right)^2\right].
 \tag{20}
\]
The later steps use $\sum_{a>d}(m/a)^4 a\le C x^4 d$. Keeping the factor $\lambda a/A$ prevents a false entropy cost proportional to the full number of later links at a reduced exponent.

If every repeated output is above threshold, $E\ge c N u^2$. The two ratios of the right side of (20) to $\lambda N u^2$ are bounded by $C x^3/R$ and $C x^2/H^2$. When $R,H$ exceed sufficiently large constants, take the largest dyadic $x\le m$ satisfying $x\le c_2 R^{1/3}$ and $x\le c_2 H$ with $c_2$ small. It is comparable with $\min(m,R^{1/3},H)$. Markov with $\lambda=c\min(B,A/d)$ and the $N$-th root now gives (2), since $Rm=A u^2\ge B u^2$. For bounded $R$ enlarge the constant. This also proves the all-threshold simplification stated after (2).


## 6. Why the power $4/3$ appears

Here is a counterexample to doing better **from joint bare rectangle tails alone**. It is a comparison law, not a Wilson input. Take periods $L m$ with $L$ a fixed sufficiently large multiple of the tiling constant. Fix $0<u\le1$ of the form $u=2\pi h/L^2$ with positive integer $h$. Put a constant Abelian flux $a=u/m^2$ in the 12-plane. In a commuting subgroup use the links
\[
       U_1(x)=e^{\mathbf i a x_2},\qquad
       U_2(x)=
       \begin{cases}
           e^{-\mathbf i a Lm x_1}&x_2=Lm-1,\\
           1&\text{otherwise}.
       \end{cases}
\]
All other links are 1. Every 12-plaquette, including at both seams, equals $e^{-\mathbf i a}$ by quantization. At one centered step each connector choice relative to a reference order differs by a phase determined only by the projected signed area. The independent return contributes the conjugate mean of those phases, hence a nonnegative real factor. The translated straight segment with its reference connectors contributes, relative to the unshifted one, a phase of angle $\pm 2 a z_\nu$ for the in-plane axes, zero otherwise. This is the area of the strip between paths. Opposite shifts pair with the same nonnegative connector factor, since inversion of both projected coordinates preserves signed areas. Thus the normalized mean is the unshifted straight product whenever $2|a|<\pi/2$. Iteration multiplies the flux by four each step. All means are uniformly nondegenerate, since in any input step $|a_{\rm current}|\le u/4$. The final chord is $2\sin(u/2)$.

Mix this field with the identity, taking the flux field with probability
\[
             \exp\left[-C_L R\min(m,R^{1/3})\right],
                     \qquad R=\beta u^2/m,\qquad R\ge1 .
\]
Translations and signed coordinate permutations can also be randomized. For any bare coordinate rectangle of larger side $l\le Lm$ the chord is bounded by $u(l/m)^2$ by area. The mixture satisfies joint bounds of type (4) for these rectangles with weight $\beta t_i^2/l_i$ at threshold $t_i$. Indeed only lists possible on the flux field need consideration when at least one threshold is positive. For such a list each weight is at most $R(l_i/m)^3$. Those exceeding one require $l_i/m\ge\max(1/m,R^{-1/3})$. The covering multiplicity of the enlarged neighborhoods implies $\sum_i(l_i/m)^4\le C_L' D$ by counting sites on the torus. Therefore the total weight above one is at most $C_L'D R\min(m,R^{1/3})$. Smaller weights are absorbed by the constant per reading. Taking $C_L$ sufficiently large verifies the joint bound. The deterministic normalized outputs attain the power in (3) up to constants. For each finite torus and depth one can also take sufficiently large finite precisions so that at least half this mixture probability remains above half the deterministic threshold, by continuity and concentration of the draws at all nondegenerate means.

The comparison says nothing adverse about finding a better estimate by using additional features of the Wilson law. In particular the bare Wilson energy of the flux configuration is of order $\beta L^4 u^2$. This can be much larger than $R^{4/3}$. Controlling which part of the energy survives after integrating ultraviolet fluctuations remains necessary for the physical-scale conclusion.

`ranks_checks.py` tests the ancestor exponent, sparse subsets, the need for the correction (12)–(13), the normalized induction and the choice of restart scale. It also computes the full 4D recursion on a quantized flux with seam and checks mixed-size packing costs. The finite tests are diagnostics separate from the proof.

# The conditional history inside a physical cell has a sharp nonzero energy density

30 December 2026, w-9c5a. Proof for review. The setting is the homogeneous periodic four-dimensional SU(2) Wilson lattice with the normalized centered 81-shift hierarchy. The results below apply at the **actual exponential stride**, including the two-loop choice of bare and kernel precisions. They concern the UV history inside a cell. They give an obstruction to continuing a particular class of expansions, without deciding convergence of a renormalized multiscale expansion.

## 1. Result

Write $B=\beta$, $m=2^K$, $n=m^4$, $U^K=V$. For a draw at level $j=1,\ldots,K$ write $\lambda_j=\kappa_{j-1}$ for its precision, $M$ for the quaternion mean of transports from the preceding level, $Y$ for the draw and
\[
 \begin{split}
   t&=\lambda_j |M|,\qquad D=|M|-\langle Y,M\rangle,\qquad
        g(t)=e^t/z(t),\quad z(t)=2 I_1(t)/t,\quad z(0)=1,\\
   L&=\log\big(g(\lambda_j)/g(t)\big),\qquad C=\lambda_j D+L .
 \end{split}
\]
The draw density against probability Haar is $g(\lambda_j)e^{-C}$. Both summands of $C$ are nonnegative. The symbol $D$ in this note denotes link cost, not dimension.

Fix a half-open unit terminal cell, identified with $[0,m)^4$ in fine units. Assign a link or positive oriented square to the cell by its base, using for a transition the base of its output link. Count each geometric square once in the six increasing planes. Use $S=\tfrac12\sum |1-U_p|^2$ with the indicated set of bases. Put
\[
        W_0=B S_{\rm cell}(U^0),\quad
        W_j=\sum_{\rm cell}\lambda_j D,\qquad
        W=\sum_{j=0}^K W_j,\qquad
        \Phi=W+\sum_{\rm cell,\ draws} L .
\]
There are $4n/16^j$ draws at level $j$ in this sum, including the four pinned terminal links. Condition on **any** terminal $V$ and even on arbitrary values of all positive links of all earlier levels based outside the cell. Use the normalized continuous density for these conditionals. All estimates are uniform in the pins and in the surrounding periods, taken at least eight terminal sites. They also hold after averaging over any of these exterior or terminal data where the conclusion is uniform.

Assume
\[
  K,B\longrightarrow\infty,\qquad B=o(m),\qquad
      c\le\lambda_j\le C_0 B,\qquad
                  \lambda_j\ge c B/(1+j)^p
 \tag{1}
\]
for fixed $p<\infty$, $c>0$ and $C_0<\infty$. In particular one may take $B$ comparable to $K+1$ and $\lambda_j$ comparable to $K+1-j$ with a fixed positive infrared floor. Such comparisons hold on the logarithmic plus two-loop log-log trajectory stopped at a fixed weak physical scale.

**Conditional large deviations.** For either $X=W$ or $X=\Phi$, writing $\mathbb E_*$ for the indicated conditioning,
\[
    \frac1n\log\mathbb E_* e^{s X}\ \longrightarrow\
                 -\mu\log(1-s),\qquad -\infty<s<1,\qquad
                        \mu=\frac{49}{10}.
 \tag{2}
\]
For $0<x<\mu$,
\[
    \frac1n\log\Pr_*(X/n\le x)\ \longrightarrow\
       -I(x),\qquad I(x)=x-\mu-\mu\log(x/\mu).
 \tag{3}
\]
For $x>\mu$ the same formula holds for the upper tail. In particular $X/n$ concentrates exponentially at $\mu$. The bare contribution has limiting density $9/2$ and the sum of transition contributions $2/5$. A fixed level $j\ge1$ contributes $6/16^j$. Each of these conclusions allows arbitrary exterior pins. The limits here refer to the energy density of the **whole history**, not to a marginal inverse coupling.

**Shrinking windows.** For every sequence $h>0$ with $h/n\to0$,
\[
       \limsup \frac{\log\Pr_*(X\le h)}
                             {n\log(n/h)}\le -\frac{49}{10}.
 \tag{4}
\]
At identity exterior and terminal values there is equality in the limit for both choices of $X$. The value $49/10$ equals the limiting half-dimension per fine site after the exact gauge reduction, $\frac{147}{30}(1-1/n)$. The gauge count alone would not prove the conditional assertion.

### Consequence for continuing a small-history expansion

For instance with physical $K\asymp B$, restricting the raw action $S_{\rm cell}+\sum D$ to **any** polynomial in $K$ forces $W\le h$ for $h$ polynomial in $K$. The resulting conditional fraction is at most
\[
                          \exp\big[-(49/10-o(1))\,m^4\log(m^4)\big].
 \tag{5}
\]
This applies even when the cell is surrounded by a perfectly flat terminal field. In the prescribed tree coordinates of [the action estimate](residual.md), small cell second norms of the residuals and small terminal curvature on a fixed enlargement imply just such a polynomial upper bound on the raw energy, by (11) there with **unit** transition multipliers. Thus a partition into a regular part requiring that smallness throughout the history, plus a rare remainder, cannot be maintained at fixed physical stride. Even a union of $\exp(o(m^4\log(m^4)))$ events all forcing this window has vanishing mass. There is no conclusion here against integrating typical fluctuations before imposing a smallness condition on a coarser field. In particular this is not a counterexample to (H1), (H2) or (H3).

## 2. A pressure identity in a single cell

Use unnormalized densities with the field-independent factors $g(\lambda_j)$ removed. If the exterior is fixed, include in the conditional energy all cell terms and any outside terms involving an integration variable. The added terms are nonnegative. A change to a periodic auxiliary torus of side $m$ in fine units costs at most $C B m^3$ in the exponent, including the removal of these exterior terms. Indeed for level $j$ the number near the seam, including the stencil margin, is at most $C(1+m/2^j)^3$ and each cost is at most $C B$ by (1). Sum the geometric series. At the last level we can integrate the four fixed outputs against independent Haar for the comparison, since their energy oscillation is at most $C B$. The periodic auxiliary system has one terminal site. The paths on small grids are evaluated with their periodic repetitions. Transitions still integrate to one. Comparisons of small local boxes below will only be used on the initial levels for which the periods tend to infinity. The seam argument applies also to arbitrary positive fixed multipliers on the cell terms in a compact subinterval of $(0,\infty)$.

On this one-cell periodic system the integral of $e^{-\Phi}$ is exactly
\[
                  Z_m(B)\prod_{j=1}^K g(\lambda_j)^{-4n/16^j},
 \tag{6}
\]
where $Z_m$ is the bare Wilson partition function. The same identity holds after replacing $B,\lambda_j$ by $a_0 B,a_j\lambda_j$, respectively, for positive $a_j$. Denote the corresponding energy by $\Phi(\mathbf a)$, so it uses the **recomputed** $L$ at each new precision. We use the bare pressure limit proved in Section 3 of [the entropy calculation](entropy_rate.md),
\[
                n^{-1}\log Z_m(b)=-\tfrac92\log b+c_{\rm W}+o(1)
 \tag{7}
\]
for $b\to\infty$, $\log b=o(m)$. The constant is independent of $b$. This is the only bare low-temperature asymptotic used for (2). In particular no step-scaling theorem is assumed. Equations (6)–(7) also give the conditional normalizing integral $Z_*$ defined with all cell and affected exterior costs included.
\[
 \begin{split}
        \log Z_* &=
             \log Z_m(B)-\sum_j (4n/16^j)\log g(\lambda_j)+o(n)\\
                 &=-\mu n\log B+O(n).
 \end{split}
 \tag{8}
\]
Use $g(t)\asymp(1+t)^{3/2}$ and $\sum_j16^{-j}\log(1+j)<\infty$. In the first line the error is $O(B m^3)$. For (4) alone one can avoid the precise bare pressure limit. The same second line follows from fixing a spanning tree and restricting each of $3n+1$ free group links to a $B^{-1/2}$ ball for the lower bound on $Z_m$. For its upper bound retain just the $3m^2(m-1)^2$ independent Haar plaquettes used below. This gives $\log Z_m(B)=-\tfrac92 n\log B+O(n)$, sufficient for both sides of (4). This use of a seam would fail in the earlier window $B\gtrsim m^4$.

### Uniformly negligible logarithmic corrections at volume scale

We give the comparison between multiplying the old costs and changing the precisions. For $a_j$ in a fixed positive compact interval, on the periodic system
\[
       0\le\sum_{\rm draws} L(a_j\lambda_j)
                              \le\epsilon_B(W+n),
                    \qquad \epsilon_B\longrightarrow0 .
 \tag{9}
\]
Here $L(\lambda)=\log g(\lambda)-\log g(\lambda |M|)$. First, an elementary estimate on the actual paths gives
\[
              L(a_j\lambda_j)
                       \le C\log(2+B)\sum_{p\ {\rm nearby}}q_p^2,
                      \qquad q_p=|1-U^{j-1}_p| .
\]
Indeed $1-|M|$ is at most the average half squared distance of the paths from the straight transport, controlled by fixed fillings. For $|M|\ge1/2$ use $(\log g)'(t)\le C/(1+t)$. Below $1/2$ the local sum is bounded below and $L\le C\log(2+B)$. Take $J=\lceil 2\log_{16}\log(2+B)\rceil$. The levels $j>J$ cost at most $C n16^{-J}\log(2+B)$. For $j\le J$ the pathwise lower bound of [the classical comparison](classical.md) applied to the partial history gives
\[
               \sum_p q_p^2\le C(1+J)^p W/B
\]
at the input level, with $p$ here the exponent in (1). All these grids are large since $B=o(m)$. Bounded stencil overlap and $J(1+J)^p\log(2+B)/B\to0$ give (9).

Let $\mathbf a$ be fixed with components in a positive compact interval, consisting for example of distinct values on a fixed set of levels and a common value on the rest. Tilting the original integral by $\exp(\sum_j(1-a_j)W_j)$ leaves the original $L$ terms. Using the same tilt on the full costs multiplies the old $L$ terms by $a_j$. In each case the resulting energy lies between
\[
        \Phi(\mathbf a-\eta\mathbf1)-\eta n
              \quad\hbox{and}\quad
        \Phi(\mathbf a+\eta\mathbf1)+\eta n
\]
for any fixed sufficiently small $\eta>0$ and all sufficiently large $B$, by (9). Thus (6) applies as a squeeze. The seam estimate first reduces the pinned integral to this periodic one at cost $o(n)$ in the logarithm. Use (7) and
\[
          \log\big(g(a_j\lambda_j)/g(\lambda_j)\big)
                           \longrightarrow \tfrac32\log a_j
\]
for each fixed $j\ge1$, with a uniform bound over $j$ by the polar estimates. Let $\eta\downarrow0$. The limiting normalized logarithm of the tilted expectation is
\[
                 -\tfrac92\log a_0
                         -\sum_{j\ge1}\frac{6}{16^j}\log a_j.
 \tag{10}
\]
This proves (2) and the asserted component formulas. The exact fourth-power count and the determinant normalization both enter this computation.

For completeness the upper large-deviation bound uses exponential Markov with $s=1-\mu/x$. For the reverse bound tilt by this $s$ for a point $x$ just inside the specified tail. In the tilted law the normalized log moment function is the difference of the two limits at $s+u$ and $s$. Its derivative at $u=0$ is $x$, so two nearby Markov bounds imply exponential concentration on every fixed neighborhood of $x$. Undo the tilt there and then take the neighborhood and the displacement from the tail endpoint to zero. The identical argument applies to the components with their respective coefficients. Only finitely many uniform pressure comparisons are used for each such estimate.


## 3. Upper bound in shrinking windows

For a single draw and $u\ge0$ polar integration gives
\[
 \begin{split}
  \mathbb E[e^{-u C}\mid M]
       &= \left(\frac{g(t)}{g(\lambda)}\right)^u
                         \frac{g(t)}{g((1+u)t)}
                     \le \frac{g(\lambda)}{g((1+u)\lambda)},\\
  \mathbb E[e^{-u\lambda D}\mid M]
       &=\frac{g(t)}{g((1+u)t)} .
 \end{split}
 \tag{11}
\]
For the first inequality differentiate the log of the first expression in $t$ and use that $(\log g)'$ is decreasing, since its derivative is the negative variance of the polar cosine. The upper bound occurs at $t=\lambda$. In the second identity $t=0$ would give no decay at all. We control this degeneracy by a count on the event $W\le h$.

Put $u=n/h$, tending to infinity. Work directly in the pinned system for the upper bound, without tilting across the seam. Ignore the nonnegative outside costs, and at the terminal level ignore the bounded number of cell costs. For $X=\Phi$ bound its event indicator by $e^{u h-u X}$. Integrate the free outputs in reverse order. For each row of level $j<K$, (11) gives at most
\[
                  \frac1{g(\lambda_j)}
                         C(1+u)^{-3/2}
\]
in the unnormalized integral, by $\lambda_j\ge c$. The inputs may include fixed exterior links. For the bare field keep just the temporal plaquettes $0i$ wholly internal to the cell. There are $b_m=3m^2(m-1)^2$ of them. Under the product reference Haar they are independent Haar, by fixing temporal links and the initial spatial links and then using each new spatial link once in increasing temporal order. All remaining nonnegative bare costs can be dropped. The contribution is at most $g((1+u)B)^{-b_m}$. Divide by (8) using its first line. This bounds the log probability by
\[
     n+O(n)+O(m^3\log(2+B))-
      \tfrac32\left(b_m+\sum_{1\le j<K}4n/16^j\right)\log(1+u).
 \tag{12}
\]
In particular it proves (4) for $\Phi$.

For $X=W$ insert the same exponential bound, **retaining the indicator** for a preliminary count since $1_{\{W\le h\}}\le e^{u(h-W)}1_{\{W\le h\}}$. Take
\[
           J'=\min\big(\lfloor K/2\rfloor,
                       \lfloor\sqrt{n/h}\rfloor\big)\to\infty .
\]
At each $1\le j\le J'$ leave out the fixed-width strip in units of the level-$j$ grid for which the input neighborhoods and their backward cones may leave the cell. This omits $O(m^3)$ rows in total over these levels, by the finite geometric sum of the stencil radii. In the interior, $|M|<1/2$ forces at least one preceding face chord above a fixed positive constant. The local lower bound for sets of faces in the classical comparison, with the lower precision bound in (1), shows that at most $C h$ such rows can occur at this level on $W\le h$. Use bounded overlap of the witnesses. Thus omitting also levels above $J'$ leaves at most
\[
                        O(m^3+J'h+n16^{-J'})=o(n)
\]
exceptional rows. Sum over choices of the exceptional sets at cost at most $e^{C n}$. Keep only the restrictions $t\ge\lambda_j/2$ on the other rows. Integrating in reverse order for each choice, the second identity in (11) gives $C(1+u)^{-3/2}/g(\lambda_j)$ on a retained row and $1/g(\lambda_j)$ on an exceptional one. The restrictions depend only on the inputs and the bounds are uniform. The entire normalizing product is still accounted for. This proves (12) with $o(n)$ fewer rows charged in the last term, hence (4) for $W$. This proof makes no smallness assumption on the pins.

## 4. Matching shrinking-window construction at trivial pins

Hold all the exterior variables and terminal links at identity. Make a Haar tree change of variables using the $(m-1)^4$ strictly interior fine vertices in the cell. For example take their incoming links in direction zero, along the forest rooted at the lower temporal face. Each site gauge used here is applied also at all occurrences of that site on coarser grids. This leaves fixed every exterior link and every terminal vertex. Indeed a coarser link entering the cell from outside has its endpoint on a boundary plane, never strictly interior. The joint weight, $W$ and $\Phi$ are unchanged. Given the forest links, all other variables retain product Haar in the reference integral. Thus there remain
\[
                 d_m=4\sum_{r=1}^K16^r-(m-1)^4
                           =(49/15)n+O(m^3)
\]
free group variables.

Restrict each free variable to a chord ball of radius $\epsilon\sqrt{h/(Bn)}$ about identity. All paths have bounded length at their own levels. The costs of bare plaquettes and transition defects are at most $C B$ times this squared radius per term. The normalization loss $L$ is at most a constant times the squared radius, by the variance formula for the length of the mean and the polar derivative bound. The same holds for the affected exterior costs. Hence both the full conditional exponent and $\Phi$ are at most $h$ for sufficiently small fixed $\epsilon$. The Haar ball has volume at least a fixed constant times the cube of its radius. Using (8) now gives
\[
       \log\Pr_*(\Phi\le h)
          \ge -\tfrac32 d_m \log(n/h)
                       -O(n)-O(m^3\log B)-h .
\]
Since $W\le\Phi$, the lower bound applies to it as well. Together with (4) this proves sharpness at the indicated pins. We make no corresponding lower assertion for arbitrary exterior data in shrinking windows.

## 5. A finite-depth comparison and failure modes

There is a useful alternative for estimates on a few earlier draws. For fixed terminal $Y$ the density as a function of any mean in the unit ball lies between $g(\lambda_K)e^{-2\lambda_K}$ and $g(\lambda_K)$, by the polar formula. If varying a set of draws before level $K$ can affect only $r$ terminal links in its forward cones, the likelihood of **all** the terminal values has ratio at most $\exp(2 r\lambda_K)$ between two versions of that set, with the other current inputs fixed. Indeed the unaffected draws at later levels can use their common law, whose inputs involve only unaffected variables. Given these draws the affected transitions integrate to one in their causal order. The final affected densities lie between the two stated products. Equivalently one can generate the unaffected process first. This comparison conditions on terminal values and the preceding inputs, without pinning intervening draws. A collection at one earlier level inside a single terminal cell has bounded $r$ by finite propagation. Combined with (11) this already excludes very small total corrected draw cost in that collection if its cardinality dominates $\lambda_K$. It does not by itself give the full $49/10$.

`fibre_checks.py` compares the polar identities with quadrature, tests the endpoint extremum and the $t=0$ failure for raw noise, counts interior gauge freedoms and independent bare columns, and checks the two rates in the tangent model and the pressure ratios for a decreasing precision profile. It also tests fixed low first-stage precision, where replacing a polar ratio by its large-precision power would be wrong. At $a=2$ and $\lambda=1$ the difference from $-\tfrac32\log 2$ in the logarithm exceeds $0.2$. The numerical checks are independent of the nonperturbative pressure proof.

The constant $49/10$ controls an extensive positive **history** cost. Its leading volume term is insensitive to the pins, which is precisely why estimating that term alone cannot identify the derivative of the terminal effective action, a mass scale, or a two-loop step. A useful physical-scale proof must compare such large contributions with cancellation or integrate them scale by scale.

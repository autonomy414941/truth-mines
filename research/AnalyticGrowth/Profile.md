# One compact set for all factorial growth tests

This part is a statement about a smooth real section $w$ of a finite
rank analytic vector bundle on a spatial manifold $B$ of dimension
four. Assume $B$ compact with smooth boundary, and $w$ defined in
a neighborhood, analytic near the boundary. Use fixed positive smooth
bundle metrics and base density, a fixed analytic torsion-free base
connection and analytic bundle connection. Denote covariant derivatives
with these connections by $D_j=\bar\nabla^j$, newest slot first.
For a smooth positive quadratic form $h$ on spatial covectors, use
it in all $j$ derivative slots, writing
$$
   U_j(h)=\|D_j w\|_{2,h},\qquad M_j=j!/(j+1)^{12},\qquad
   A_n(h)=\max\left(1,\max_{4<j\le n}
                           (U_j(h)/M_j)^{1/(j-4)}\right).
$$
Assume
the closed nonanalytic locus $\mathcal F$ is nonempty.

**Claim.** Fix $h_0$. There are $n\to\infty$ along a subsequence,
$r_n=A_n(h_0)\to\infty$, and a compact set $C\subset T^*B$ with
closed, centrally symmetric, convex fibers containing zero, such that
for **every** smooth positive $h$
$$
            \lim_n A_n(h)/r_n=\max_{(x,p)\in C}\sqrt{h_x(p,p)}.     \tag{1}
$$
The right side is positive and the nonzero covectors in $C$ lie
over $\mathcal F$. In particular one can use a common set on both
sides of any smooth variation of a norm. No a priori growth rate,
including a Gevrey bound, is needed here.

## 1. Comparing derivatives in a fixed small box

Choose a coordinate box in an analytic chart with an analytic bundle
frame, and a slightly larger relatively compact box in the chart.
On these boxes use a constant positive quadratic form $H$ and the
associated Hilbert tensor products for the derivative indices.
Constants below may depend on the fixed boxes and form, never on the
order. There are real cutoffs $\chi_j$, identically one on the smaller
box and supported in the larger, with
$$
        |\partial^\ell\chi_j|\le (Cj)^\ell,\quad 0\le\ell\le j.
$$
Use convolution by $j$ probability kernels of radii a small fixed
constant divided by $j$, on a slightly enlarged smaller box. Tensor
norm factors can be included in $C$. All cutoffs can be smooth.

The following comparisons hold with a fixed front constant $C$.
$$
 \begin{split}
  \|\partial^j(\chi_j w)\|_{2,H}
   &\le C\sum_{i=0}^j \binom{j}{i}(Cj)^{j-i}
                       \|D_i w\|_{2,H,\mathrm{larger}},\\
  \|D_j w\|_{2,H,\mathrm{smaller}}
   &\le C\sum_{i=0}^j \binom{j}{i}(Cj)^{j-i}
                       \|\partial^i(\chi_i w)\|_{2,H}.
 \end{split}                                                       \tag{2}
$$
The partial derivatives on the full box are evaluated on the component
array extended by zero. We can use a fixed ordinary cutoff at $i=0$.

To verify the costs in (2), express $j$ flat derivatives as a sum of
coefficients times $D_i w$, with coefficient operator norms controlled
on a complex neighborhood. At each step a derivative increasing $i$
adjoins an identity factor of norm one up to permutations of the
derivative indices, which are isometries. Otherwise the derivative
acts on the coefficient or inserts one of at most $j+O(1)$ bounded
connection matrices. Use $j$ equal decreases of the complex neighborhood
for differentiating the coefficient by Cauchy's estimate, each costing
$Cj$. This proves the binomial bound. For the reverse direction
interchange the connections, with the same argument in the same
constant component norms. A change in the finite rank nonderivative
metric and the density costs just a fixed front factor on a compact
box. The cutoff rule in the first line is then Leibniz with an enlarged
$C$. In the second line the partial derivatives of order $i$ on
the smaller box may be evaluated with $\chi_i$ separately.

In particular a global bound $U_j(h)\le C^{j+1}j!$ in any one
metric implies local analyticity, by (2), replacing variable norms
on boxes by fixed ones at cost at most exponential in $j$, and
ordinary Sobolev embedding on smaller boxes. Conversely on compact
subsets of the analytic locus there are factorial bounds by the
same argument and analytic estimates. Thus $A_n(h)\to\infty$ for
every $h$.

Here is the precision retained in (2). For $A\to\infty$ depending
on $n$, suppose the input norms at $4<i\le n$ are at most
$M_i A^{i-4}$ and the others bounded. Then at any $j\to\infty$,
$j\le n$, the output norm divided by $M_j A^{j-4}$ has upper
$(j-4)$-th root limit at most one. Indeed for $i>4$ the sum of ratios
is bounded by
$$
           C(j+1)^{12}\sum_{b=0}^j (Cj/A)^b/b!
                        \le C(j+1)^{12}e^{Cj/A}.
$$
For $i\le4$ use $j!\ge(j/e)^j$ to get an upper root bound tending
to zero. The same conclusion holds for a finite sum of box estimates.
When a variable $h$ on the boxes is between
$e^{-2\epsilon}H$ and $e^{2\epsilon}H$, conversion to or from $H$
costs a factor at most $e^{\epsilon j}$ at order $j$, hence
$e^\epsilon$ in this root comparison. This is why the box sizes
can be sent to zero **after** taking the order limits.

## 2. Extracting the directions

Use a countable sequence of finite covers by smaller boxes with both
box sizes tending to zero in a fixed finite analytic atlas with
compactly contained chart regions. Cover just a fixed compact inner
part containing a neighborhood of $\mathcal F$. Place all the larger
boxes inside $B$. The omitted part has a uniform factorial bound
and is immaterial. In each cover also split the coordinate unit sphere
into finitely many cells of diameter tending to zero, with measurable
boundaries and chosen unit representatives $\theta$ on their closures.
Here use the ordinary Euclidean coordinate norm. One can include both
signs for every resulting vector by reality.

For a box with center $x$ and a cell $J$, form the number
$$
  c_n=\max_{4<j\le n}\frac1{r_n}
    \left(\frac{1}{M_j}
      \left(\int_{\xi/|\xi|\in J}|\xi|^{2j}
           |\widehat{\chi_j w}(\xi)|^2\,d\xi\right)^{1/2}
    \right)^{1/(j-4)}
$$
using unitary Fourier transforms. For fixed choices these numbers
are bounded by (2), using a uniform equivalence of coordinate norms
and $h_0$ on the finite atlas. Their limit superiors have a common
bound even across the covers, since box-dependent front constants
disappear at large orders, and any fixed bounded order contributes
zero in the limit after division by $r_n$. Pass to a single subsequence
so they all converge, and use the limiting numbers $c$. Let $E_m$
be the finite set of $(x,\pm c\theta)$ for cover $m$, together with
the zero section.

Fix a smooth positive $h$. In the boxes freeze $h$ at the center,
and on the cone of each cell replace
$\sqrt{h_x(\xi,\xi)}$ by $|\xi|\sqrt{h_x(\theta,\theta)}$.
Together these cost at most $e^{\epsilon_m j}$ in either direction
at order $j$, with $\epsilon_m=\epsilon_m(h)\to0$ uniformly.
For constant $H$ the squared partial derivative norm of order $j$
is exactly the Fourier integral with $H(\xi,\xi)^j$. Consequently
for $R_m(h)=\max_{E_m}\sqrt h$ we have
$$
 e^{-\epsilon_m}R_m(h)\le \liminf_n A_n(h)/r_n
          \le \limsup_n A_n(h)/r_n\le e^{\epsilon_m}R_m(h).         \tag{3}
$$
Indeed the first line of (2) bounds each normalized Fourier root
using $A_n(h)$, giving the left inequality. Conversely take the maximum
of the partial derivative roots from all boxes and orders in cover
$m$, including 1. It tends to infinity by the second line of (2).
The finite sum over cells does not change its limiting normalized
value beyond the indicated angular factor, since at positive limiting
roots the orders must diverge. Now use the second line of (2) and
the same box comparison for the right inequality. In either direction
factors raised to $j/(j-4)$ have their ordinary limit. Uniform
equivalence also bounds $A_n(h)/r_n$ above and away from zero in
the limit for each fixed $h$.

Extract a Hausdorff-convergent subsequence of the compact $E_m$ in
a fixed closed disk bundle. This extraction is independent of $h$.
The limit $E$ has the desired support formula by (3). At analytic
points all sufficiently small surrounding boxes have $c=0$ by
the local version of (2), so $E$ has only zero over those points.
Take the convex hull in each fiber. This gives a compact set $C$
by Carathéodory's theorem and local trivializations. The right side
of (1) is unchanged by convexity. This proves the claim.

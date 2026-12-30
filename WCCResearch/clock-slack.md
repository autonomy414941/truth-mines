# Concentration at the minimal start of a longest escaping clock

**Research proof for audit, 30 December 2026.** A positive terminal time gap cannot be an additive translation of the original proper-time function, even locally. We prove a bound on every spacelike Cauchy cut, a four-volume bound, and a quantitative lower bound for the excess above a translation, with a sharp small-volume coefficient. This is an additional test of the positive branch of [the clock distance theorem](clock-distance.md).

## 1. Statement

Work in smooth globally hyperbolic four-dimensional vacuum with the notation of that theorem. Suppose $\Lambda=L>0$ at fixed caps $K,H$. Let $P=P_0$ be a maximizing minimal TIP and $Q=P_*$ the largest terminal region. Set, on $P^+$,
$$
                   u=u_P,\qquad h=u_Q-L,\qquad w=h-u .
$$
These functions satisfy $0<u\le h$, $w\ge0$ and $h\to0$ uniformly on the escaping tail in $P^+$. Use the intermediate pasts $P_s$ there and write $f_s=u_{P_s}$. In particular
$$
           u+s\le f_s\le h+s,\qquad f_t-f_s\ge t-s\quad(s<t).       \tag{1}
$$
The results also hold for any minimal $P$ and any containing terminal region $Q$ for which $D(P,Q)=L>0$, without maximality over all pairs. Indeed use the construction in §4 of the distance paper with targets inside $Q$. The reverse bound there comes just from (7) along the chain from $P$ to $Q$.

**Theorem 1.** For any smooth spacelike Cauchy cut $Y=\Sigma$ or strictly to its future, use its induced volume $|\cdot|_Y$. For $0<b\le L$ we have
$$
          \int_{Y\cap P}
             \left(\frac{2b}{(h+b)^2-u^2}\right)^3 d\mu_Y
                    \ \le\ \pi^2 .                                 \tag{2}
$$
In particular for $0<r\le L$,
$$
          |\{h\le r\}\cap Y|_Y\le 8\pi^2 r^3,\qquad
          \operatorname{vol}_4\{h\le r\}\le 32\pi^2 r^4 .             \tag{3}
$$
All conditions on $h,w$ here are restricted to $P^+$. There is a sharper estimate on the small-slack part. For a measurable $X\subset Y\cap P$ with $0<h\le r$ let
$$
        v=|X|_Y,\qquad d_v=(3v/(4\pi))^{1/3}.
$$
Then for **any** $r>0$,
$$
      \boxed{\displaystyle
       \int_X w\,d\mu_Y
          \ \ge\ \frac{3v\,d_v^2}{5(1+\sqrt{1+(d_v/r)^2})}
                                   \frac{L}{r(r+L)}.}              \tag{4}
$$
As $d_v/r\downarrow0$ the numerical factor in front of $v\,d_v^2$ tends to $3/10$. This coefficient is sharp for the polar comparison even for regular Minkowski receivers. In particular $w>0$ almost everywhere on each cut. For $0<r\le L$ and $\eta>0$ one obtains
$$
           |\{h\le r,\ w\le\eta r\}\cap Y|_Y
              \le\frac{4\pi}{3}
                  \left[\frac{10}3(1+\sqrt{1+(6\pi)^{2/3}})\eta
                                                           \right]^{3/2}r^3.      \tag{5}
$$
These are necessary conditions from the actual vacuum spacetime. The estimates on their own do not construct any pair at positive distance.

## 2. The inverse cube

On any fixed cut use $a_s=\partial_s f_s$ at almost every pair. Write $\nu_s$ for the boost there. By (4) of [escaping clocks](escaping-clocks.md), the point comparison $\alpha_s\le f_s^3$ and $\nu_s\ge1$ give
$$
                  \int_{Y\cap P} (a_s f_s)^{-3}\,d\mu_Y\le C_3',
          \qquad C_3'=4\pi\int_0^\infty\frac{\sinh^2 y}{\cosh^3 y}\,dy=\pi^2 .
$$
Use $v=\tanh y$ in the hyperbolic integral and integrate $v^2/\sqrt{1-v^2}$ on $(0,1)$. Fubini and monotonicity give for almost every $x$ and $0<b\le L$
$$
      \int_0^b a_s f_s\,ds
               \le\frac{f_b^2-f_0^2}{2}\le\frac{(h+b)^2-u^2}{2} .
$$
This is the integral of the almost everywhere derivative of an increasing function. Any singular part has the favorable sign. Jensen for $x^{-3}$ against $ds/b$ proves (2). Use $b=r$ to get the first estimate of (3).

For spacetime, $a_s$ is likewise defined almost everywhere in the product with spacetime volume. On the indicated set $h\le r$ we have $f_s\le2r$ for $0<s<r$. Apply (3) of [clock cones](clock-cones.md) with $p=3$ and threshold $2r$. On averaging over $s\in(0,r)$ the mean of $a_s$ is at most $(f_r-f_0)/r\le2$, hence that of $a_s^{-3}$ at least $1/8$. This proves the second inequality of (3).

## 3. An angular rearrangement

Use
$$
       F(c)=4\pi\int_1^c\sqrt{a^2-1}\,da,\qquad c\ge1,
$$
the hyperbolic three-volume of a cap of angle cosine at most $c$. We claim the stronger inequality
$$
      \int_X w\,d\mu_Y
           \ \ge\ \int_0^L\int_0^v
              \left(F^{-1}\!\left(\frac{z}{(r+s)^3}\right)-1\right)\,dz\,ds .
                                                                    \tag{6}
$$
We justify the cap estimate carefully in view of possible loss of pointwise convergence of the receiver derivatives. For a nonnegative convex weight $G(a)=(c-a)_+$ with $c>1$, the finite polar estimate on the initial graph in the past of the receiver is
$$
    \int_{\{f_{i,s}>0\}}\frac{\nu_{i,s}}{\alpha_{i,s}}G(a_{i,s})\,d\mu_Y
                 \ \le\ \int_1^c F(t)\,dt .                        \tag{7}
$$
Here $f_{i,s}$ is the distance to the finite event, and the angle is evaluated for unit receiver speed. With speeds $c_i=L_i/L$ converging to one use $a_{i,s}=\partial_s f_{i,s}$ and the right side $c_i\int_1^{c/c_i} F(t)\,dt$ when $c>c_i$. This has the same limit. The proof is just the polar formula and layer cake on the hyperboloid.

For $s$ in a compact subinterval of $(0,L)$, replace the coefficient on the left by the smaller $(f_{i,s})^{-3}$ on the positive set, then truncate this coefficient at an arbitrary constant. These bounded coefficients converge in $L^1$ on compact subsets of $(0,L)\times(P\cap Y)$ by finite-shadow convergence and (1). The function $G$ is bounded on nonnegative arguments. The lower bound for the limit integral is obtained by the dual formula
$$
             m(c-a)_+=\sup_{0\le b\le m} b(c-a)
$$
for coefficient $m$. More explicitly first replace the bounded coefficients by the limiting truncated coefficient $(f_s^{-3})\wedge M$ at a vanishing cost. For every test function $0\le\phi\le1$ continuous with compact support we need to pass to a lower bound using that coefficient times $\phi$. It need not be continuous in both variables. This difficulty is avoided as follows. On an open patch where the coefficient has a positive constant lower bound one can first use constant weights. More generally the measures $G(a_{i,s})\,ds\,d\mu_Y$ are bounded by $c\,ds\,d\mu_Y$ and hence, after subselection on compact sets, converge weakly against *all* integrable multipliers to a density $g$ in $[0,c]$. Against each nonnegative continuous compactly supported test the limit dominates the test integral against $c$ times volume minus the limiting nonnegative derivative measure, since $G(a)\ge c-a$. It also dominates zero. Taking the absolutely continuous parts gives $g\ge(c-a_s)_+$. This proves the desired lower bound for all bounded limiting multipliers. Exhaust, remove the truncation and differentiate in the parameter as for (4) of escaping clocks. Thus
$$
              \int_X (c-a_s)_+\,d\mu_Y
                            \le (r+s)^3\int_1^c F(t)\,dt             \tag{8}
$$
for almost every $s$, first for rational $c>1$ and then for all $c$.

We have
$$
        \int_X(a_s-1)\,d\mu_Y
               \ge (c-1)v-(r+s)^3\int_1^c F(t)\,dt .
$$
Take $c=F^{-1}(v/(r+s)^3)$, using zero when $v=0$. The right side is exactly the inner integral in (6) by the area identity for monotone inverse functions, or ordinary Fubini in the region between the graph and the horizontal cap. Integrate in $s$ and use $\int_0^L(a_s-1)\,ds\le w$ from (1) to prove (6). All assertions may first be made with $X$ in compact patches. The shadow bound makes the cuts of $P^+$ relatively compact.

Substitute $a=\sqrt{1+b^2}$ to see
$$
             F(c)\le\frac{4\pi}3(c^2-1)^{3/2}.
$$
Consequently the integrand of (6) is bounded below by
$$
       \frac{(3z/(4\pi))^{2/3}}
               {(r+s)^2(1+\sqrt{1+(d_v/r)^2})}.
$$
Integrating proves (4). Use (3) to give $d_v/r\le(6\pi)^{1/3}$, and $L/(r+L)\ge1/2$ in the range of (5), then apply (4) to that whole sublevel. This proves the stated bounds. $\square$

## 4. Sharp small balls and geometric implications

Take a regular vertical receiver moving by proper time $L$ in Minkowski space from height $r$ above a flat initial plane. For radius $\rho<r$,
$$
 u=\sqrt{r^2-\rho^2},\qquad h=\sqrt{(r+L)^2-\rho^2}-L .
$$
On the ball of radius $d_v\ll r$ we have $h\le r$ and
$$
        w=\frac{\rho^2 L}{2r(r+L)}\big(1+O((d_v/r)^2)\big).
$$
The average of $\rho^2$ on the ball is $3d_v^2/5$. This verifies the limiting coefficient in (4). This is a regular observer check. It gives no terminal gap in the full Minkowski development.

As another consequence, on any spacelike Cauchy cut, for each fixed $b>0$ on the positive branch the function $(h+b)^2-u^2$ cannot be uniformly small over an arbitrarily large region, by (2). Even at a very late cut the entire portion of $P$ with $h\le r$ has spatial volume at most a constant times $r^3$. The estimate is stronger than the collapse of its total spacetime volume as the cut escapes. It controls the actual **difference** between the time to the largest terminal region and the maximum terminal gap. A bound for $u$ alone would not suffice. For instance in the flat excised cone of [minimal limits](minimal-limits.md), the full layer $0<u<r$ can have four-volume of order $r^2$. There is no conflict with (3), since $\Lambda=0$ in that example.

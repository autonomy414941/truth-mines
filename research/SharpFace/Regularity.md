# The threshold for one timelike direction

## 1. Divergence

Use [the wave and transport estimate](../LogarithmicContinuation/Estimate.md) with an arbitrary nondecreasing $A\ge1$ and divergent integral in (1) of [the statement](README.md). The auxiliary growth bound $A(v)^2=O(v)$ in that estimate may be removed. Indeed use only dyadic comparisons on intervals $[t/2,t]$ with $A(C_0 t)^2\le t$, where $C_0$ is a sufficiently large fixed constant. In §2 there the orders $k$ are at most $C_0 t$. The errors with $e^{-2k}$ are still $O(\tau^2)$ in total since $A(k)^2\le t$ and $\tau\asymp t$ there. The term $\tau A(C\tau)^2 V$ for variance $V\le1/\tau$ is $O(\tau)$ there too. Thus the proof gives
$$
                 \frac{1+G(t)}{t}\ge c\,A(C_0t)^{-2/3}
$$
on all these large scales, where $G$ denotes the nonnegative cost of that proof. On omitted scales $A(C_0t)^{-2/3}<t^{-1/3}$, integrable in $dt/t$. This contradicts (3) of the estimate. Here the choice of $t$ is continuous and the comparisons use a factor two at each such $t$.

In the slab use the coordinate along $B$ locally as the timelike variable. The term $\nabla\Phi(U)$ is bounded by $C|U|$ for a smooth $\Phi$ with $\nabla\Phi(0)=0$ on the range in question. Thus the estimate applies with no transport equation, and likewise to a bounded scalar potential. The counterexamples below concern convergence of the same integral.

## 2. Angular estimates on a complex neighborhood

Use $D_j,L_j$ from [Modes](Modes.md). At every real point of $I_j$ the functions $U,PU,u,V$ extend holomorphically in the two angles to a polydisc of radius
$$
                    \delta_j=c_* D_j^{-3/2},                       \tag{12}
$$
with bound $C e^{-c L_j}$ for small absolute $c_*>0$. Real trigonometric pairs are extended componentwise and their quadratic forms bilinearly. For an angular trigonometric factor at index $i$ with $|i-j|\le1$ the cost, also for any fixed number of derivatives, is at most
$$
                 C_l m_i^l\exp(C m_i\delta_j)
                   \le C_l m_i^l\exp(C' c_* L_i)
$$
by (3). Use the same estimate for products with a fixed number of factors, choosing $c_*$ sufficiently small. In particular the dominant modes retain a bound $e^{-c L_j}$, and the others the stronger $e^{-c H_j}$ by (7). All denominators except $D$ in [Scalar](Scalar.md) are independent of the angles and cost at most $e^{C L_j}$. The identity (10) is exact also on the complex neighborhood. Hence $D-1$ and $R$ remain bounded by $e^{-c H_j+C L_j}$ there, including the fixed derivatives needed in (11). This proves (12) with the claimed bound for the corrected expressions too, since $H_j/L_j\to\infty$. Outside the $I_j$ sum the estimates for each individual uncut index with its own $D_i,L_i$, as $V=0$, $u=g_1$, $P U=0$ there. At most two terms enter.

Cauchy's estimate gives, at order $n\ge1$, at most two bounds of the form
$$
              C^{n+1}n! (D_j^{3/2})^n e^{-c L_j}.
$$
For $n\ge e^j$ use (3) to bound $D_j^{3/2}\le A(n)$. For $n<e^j$ use $D_j\le j^2$ and $L_j\ge e^{2j}$ at large indices. This proves (2) for all mixtures of angular derivatives for either value of $\sigma$.

## 3. Including the transverse derivatives under stronger convergence

Now take $\sigma=2$. We have $w_j=1/D_j$. Write $D(v)=D_{\lfloor\log v\rfloor}$ for $v\ge e$, and extend by $1$ below, using $D_1=1$. Then $D(v)\le\sqrt{A(v)}$ for $v\ge1$, and $\sum_{n\ge1}1/(n D(n))$ converges by grouping in exponential intervals. Use a fixed smooth increasing switch $\chi$, constant zero on $(-\infty,0]$ and one on $[1,\infty)$, satisfying for each fixed $l$ through four
$$
        \|\chi^{(n+l)}\|_\infty\le C_l^{n+1} n!\, D(n)^n
                        \quad(n\ge1) .                           \tag{13}
$$
For example take the distribution function of the convolution of uniform measures of widths $c/(iD(i))$, supported on intervals starting at zero and with total width one. The first $n$ derivatives on distinct factors of the convolution cost at most $C^n n! D(n)^n$ in total variation. Convolving the measures with the step function gives the uniform estimate, and the estimates of all orders give smoothness. Shifts by fixed $l$ are allowed since $D(n+l)/D(n)\le 2^l$ and $D(n+l)$ grows at most polynomially. Use affine rescalings of this switch for the cutoffs.

We check the uniform complex estimates including $s$ when the values of the unscaled switch and its first four derivatives are regarded as **independent variables** in a fixed bounded neighborhood of their real ranges. All factors of inverse transition width from differentiation are kept explicitly. They cost powers of $D_j$ at fixed order. Use formulas after performing the fixed differentiations in $P$, (11) and $P U$, before complexification. On the left or right of $s_j$ in $I_j$ only the appropriate weak index is present. Across the constant parts one may take the corresponding constant formula, with agreement of every jet at the endpoints.

For each basic amplitude on its real interval of use, the analytic ODE (5) gives continuation to $|s-s_{\rm real}|\le\delta_j$ at cost $C\exp(C m_i\delta_j)$ on $(b,b'/m_i)$, by the equation along straight segments. This also works at endpoints by solving from the point. The coefficients are uniformly bounded after factoring out $m_i$ in that system. Fixed additional derivatives cost polynomial factors. Thus the estimates of §2 hold on these polydiscs as far as numerators are concerned, including the independent switch variables. There are two more denominators to control on $I_j$.
* The function $\mu$ stays bounded below in modulus by $c m_j^2 w_j$ since $\delta_j=o(w_j)$.
* For $a$ in (10), use the line segment from the real point $s_*=s_{\rm real}-w_j/20$ to the complex argument $z$. On that segment $Q$ in (5) has positive real part comparable with $m_j^2 w_j$ and imaginary part $o(m_j^2 w_j)$, since $|s_{\rm real}-s_j|\le3w_j/5$ and $\delta_j=o(w_j)$. With $v=z-s_*$, $\operatorname{Re}(v^2 Q)>0$. Writing $b$ along the segment with parameter in $[0,1]$, one has
$$
       \frac{d^2}{dt^2}|b|^2=2|\dot b|^2+
                                     2\operatorname{Re}(v^2 Q)|b|^2\ge0 .
$$
The initial derivative of $|b|^2$ is nonnegative by positivity and growth on the real side. Thus $|b(z)|\ge b(s_*)\ge e^{-2L_j}$. This gives the required bound on $1/a$ and, with the ODE, on its fixed derivatives.

Again (10) controls $D$ after the remaining weak terms are added. This proves an analytic bound $C e^{-c L_j}$ on the functions of the independent variables, at radii $\delta_j$ in $s,\theta,x$ and fixed positive radii in the switch variables. On fully uncut pieces use the same ODE argument index by index without denominators.

Compose with the actual switches. By (13) the coefficients of order $k$ of their Taylor jets divided by $k!$ are bounded by $C^{k+1}(D_j D(n))^k$ for $1\le k\le n$. The direct coordinate cost from (12) is $C D_j^{3/2}$ per order. Hence at total order $n$ the derivative bound is
$$
             C^{n+1}n!\,e^{-c L_j}
                       \big(D_j^{3/2}+D_j D(n)\big)^n.             \tag{14}
$$
For instance majorize the increments on a line of bounded direction by the positive series $\sum_{k\ge1}(C R t)^k$ with $R=D_j^{3/2}+D_jD(n)$ after scaling to unit analytic radii. Composition with the analytic majorant is bounded at $t=c_1/R$ for sufficiently small $c_1$, which gives (14). Mixed partials follow also by polarization at a cost exponential in $n$. Only jets of the switches through order $n$ are used in this majorization after their initial fixed shifts. For $n\ge e^j$, $D_j\le D(n)$ gives the stated result. For smaller $n$ use the same absorption by $e^{-cL_j}$ as in §2. This finishes the joint estimates.

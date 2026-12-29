# Flat nonlinear errors and fixed derivative losses

Let $b$ be a finite array on $[0,R]\times M$ with $M$ closed. It is smooth and flat at $r=0$, and extended by zero to negative $r$. Use fixed smooth coefficients, an auxiliary product connection and density and $\|f\|_\tau=\|r^{-\tau}f\|_{L^2(0,R;L^2(M))}$. Write $D$ for all derivatives. For each pair of finite orders $i,j$, every $m\ge0$, and every $N$,
$$
 \boxed{\quad
 \|r^{-m}|D^i b|\,|D^j b|\|_\tau
                  \le C_{i,j,m,N}\tau^{-N}\|b\|_\tau
        \qquad(\tau\ge4).\quad} \tag{1}
$$
The constants depend on the fixed smooth array. One may take the supremum over $M$ of each derivative separately on the left before taking the weighted $L^2$ norm in $r$. Consequently the same estimate holds for any fixed number of derivatives of a product, including after angular averaging or fixed smooth algebraic projections. No estimate for a single derivative of $b$ relative to its own weighted norm is asserted.

## Proof

Put
$$
 U(r)=\|b\|_{L^2((0,r)\times M)},\qquad
 F(r)=\max_{a\le\max(i,j)}\|D^a b(r,\cdot)\|_\infty
$$
and put $U=0$ on negative arguments. In a finite atlas, Taylor approximation using only a ball of size $h$ in the slab $r-2h<r'<r-h$ gives, for $0<h\le h_0$ and any fixed positive integer $P$,
$$
 F(r)\le C_P\left(h^{-q}U(r-h)+h^P\right) . \tag{2}
$$
Here $q$ may be the largest derivative order plus half the product dimension. Indeed rescale by $h$ around the evaluation point and take the Taylor polynomial of degree $P+\max(i,j)-1$. Evaluation of each derivative at the origin is bounded on this finite polynomial space by its $L^2$ norm on an interior ball of the indicated fixed slab, since that norm has zero kernel. The Taylor remainder there is uniformly bounded by $C h^{P+\max(i,j)}$. Undoing the scaling proves (2), also for $h$ extending into the zero region. Reduce $R$ if necessary so $R/2\le h_0$.

Taking $h=U(r)^{1/(4q)}$ for sufficiently small positive $U(r)$ and $P\ge3q$ gives
$$
                        F(r)\le C U(r)^{3/4}.
$$
It holds when $U=0$ by smoothness and otherwise after increasing the constant. Now take $h=r/\sqrt\tau$. Multiply (2) by $F$. If the first term dominates we obtain $F^2\le C_P h^{-q}U(r-h)F$. Otherwise $F^2\le C_P\min(h^P,U^{3/4})^2\le C_P h^{2P/3} U$ by taking a geometric mean. Thus
$$
 F(r)^2\le C_P\left(h^{-q}U(r-h)F(r)+h^{2P/3}U(r)\right).
$$
For the first term use $F(r)=O(r^{m+q})$ by flatness and
$$
     r^{-\tau} U(r-h) \le (1-1/\sqrt\tau)^\tau\|b\|_\tau
                                   \le e^{-\sqrt\tau}\|b\|_\tau .
$$
For the second use $r^{-\tau}U(r)\le\|b\|_\tau$, taking $P$ arbitrarily large. Both bounds are uniform in $r$, proving (1).

The same reasoning works for $e^{-\tau\phi(r)}$ with smooth $\phi'\ge c>0$ on a finite interval and $m=0$, using $h=\tau^{-1/2}$ in (2). This strengthens the singly weighted estimate in [Flat defect](../FlatDefect/Weighted.md) to two arbitrarily differentiated factors and no derivatives in the denominator.

## Consequence for a comparison problem

Suppose the linearization $L$ about a smooth reference metric has an estimate with a fixed finite loss
$$
 \|v\|_\tau\le C\tau^B\sum_{a\le m}\|D^a Lv\|_\tau \tag{3}
$$
in a common gauge for smooth flat $v$ vanishing near $R$. If the equations of the reference and another metric agree and $b$ is their flat difference, $Lb$ has a Taylor remainder with two factors of derivatives of $b$ and fixed smooth coefficients. The latter can depend on the two metrics. Apply (3) to $\chi b$ with a fixed cutoff one up to $r_1<R$ and zero near $R$. After using (1) and restoring the tail of $b$, this yields
$$
             \|b\|_\tau\le C_N\tau^{-N}\|b\|_\tau+C\tau^B r_1^{-\tau}
$$
for every $N$. Letting $\tau\to\infty$ proves equality on $0<r<r_1$. This argument also applies to systems with extra wave and transport arrays, as long as the left controls the metric difference and every error on the right is at least quadratic in it and its derivatives. The issue is proving a linear bound with finite loss. Exponential frequency loss would not be covered.

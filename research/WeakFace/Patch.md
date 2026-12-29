# A bounded part of a weakly convex face

The second derivative test has a version with edges. The defining function and null Hessian test are motivated by [Chatzikaleas–Shao, §3, especially (3.1)](https://arxiv.org/abs/2201.06010), [Holzegel–Shao](https://arxiv.org/abs/1608.07521) and [Holzegel–Shao on the Einstein system](https://arxiv.org/abs/2207.14217). We work at a finite smooth timelike face in a physical vacuum metric with a spacelike stationary field. The first normal derivative of the tangential metric need not vanish or be pure trace.

## 1. Statement

Let $D$ be a relatively compact open part of the spatial face with smooth boundary. Use a stationary Gaussian slab as in [Weight](Weight.md) about its closure. Suppose
$$
 q'_0(\xi)\ge0\quad(q_0(\xi)=0)
$$
throughout $\overline D$, and there is a smooth defining function $w$ on the closure, positive inside and zero at the boundary, such that
$$
 w q''_0(\xi)+2D^2_{h_0}w(V,V)>0,
 \qquad V=h_0^{-1}\xi,\quad 0\ne\xi\in\operatorname{Ann}(T),\quad
                 q_0(\xi)=q'_0(\xi)=0 . \tag{1}
$$
Use the strict inequality **also at the edge**. The condition is tested only on the null directions with zero first derivative.

The commuting Killing extension and two-metric comparison of [System](System.md) hold in the region $0<r<\delta w(y)$ for some $\delta>0$. The known fields and metrics must have smooth data up to the closure, with vanishing variations flat uniformly at zero on that closure. For instance a commuting Killing field on a fixed negative slab over $D$, with the smooth metric on a neighborhood of the closed slab, has the requisite regularity locally up to smooth edges. To see this, extend the Killing transport section along coordinate segments within half boxes from interior slices using the smooth connection, first up to the spatial edges on a fixed negative level and then normally to zero. The ODE solutions agree with the given section in the interior. One may also start with matching stationary formal data smooth up to the edge. No compactness in $t$ is needed.

## 2. Coordinates and forms

The stationary principal part descends to the Lorentz metric $dr^2+j_r$ on the quotient, $j_r=q_r^{-1}$. For invariant functions the intrinsic Hessian in (1) on horizontal $V$ equals the Hessian for $j_0$ on its projection. Indeed the horizontal part of the connection on horizontal lifts projects to the base connection by the Koszul formula, and vertical derivatives of $w$ vanish.

Set $s=r/w(y)$ in $D$, put $d=1+s^2 q_{sw}(dw)$ and take $s$ small so $d>1/2$. The metric on the graph and the angular shift of the normalized normal derivative are
$$
     H_s=j_{sw}+s^2 dw\otimes dw,\qquad
     \beta_s=-s w H_s^{-1}dw=-s w q_{sw}^\sharp dw/d .
$$
Indeed the base metric in $(s,y)$ is $w^2 ds^2+2sw\,ds\,dw+H_s$. Make the additional coordinate change $y=Y_s(z)$ where $Y_0$ is the identity and $\partial_s Y_s=\beta_s\circ Y_s$. It fixes the edge and is smooth to the closed domain. Write $w_0=w(z)$ and $w_s=w(Y_s(z))$. The ratio $w_s/w_0$ is smooth and bounded above and below by positive constants, by the ODE for $w_s$. In these coordinates the base metric is
$$
         A^2 ds^2+\widehat H_s,\qquad
         A^2=w_s^2/(d\circ Y_s),\qquad \widehat H_s=Y_s^*H_s .
$$
After normalizing the inverse by $A^2$, the angular form is $w_0^2 P_s$ with $P_s=\alpha_s\widehat H_s^{-1}$ and $\alpha_s=A^2/w_0^2$, smooth to the edge.

Here a cancellation is important:
$$
 \partial_s\widehat H_s
    =Y_s^*\!\left[w\big(j'_{sw}-2s D^2_{H_s}w\big)\right]. \tag{2}
$$
In fact $\mathcal L_{\beta_s}H_s=-2s\,dw\otimes dw-2swD^2_{H_s}w$ cancels the derivative of $s^2dw\otimes dw$. Consequently
$$
 P_s'=b_s P_s+w_0 R_s,\qquad b_s=\alpha_s'/\alpha_s,
$$
where
$$
 R_s=\alpha_s(w_s/w_0)\widehat H_s^{-1}
       Y_s^*\!\left[2sD^2_{H_s}w-j'_{sw}\right]\widehat H_s^{-1}.
$$
Both $P_s,R_s$ are smooth to the closure. Since $\beta_0=0$ and $\alpha'_0=0$, we have
$$
      P_0=q_0,\quad P_0'=w_0 q_0',\qquad
      R_0=q'_0,\quad R'_0(\xi)=w_0 q''_0(\xi)+2D^2_{j_0} w(q_0^\sharp\xi,q_0^\sharp\xi).
$$
In the last equality the differentiated inverse factors give the two quadratic terms in the second derivative of the inverse.

Transport the unit null bundle of $P_s$ as in Weight. The initial velocity of that transport vanishes where $R_0=0$ on nulls. Thus $R_s\ge c s$ on this transported unit null bundle throughout the closure by (1). The same separation and partition proof as for (2) of Weight gives a bounded multiplier $a_s$ with derivatives of order $j\le2$ bounded by $C_j s^{-j}$ and $R_s-a_s P_s\ge c' s I$. Use half charts at the edge. Hence
$$
         (w_0^2 P_s)'-(b_s+w_0 a_s)w_0^2 P_s
                          \ge c' s w_0^3 I . \tag{3}
$$

## 3. Estimate through the edge

On stationary functions the normalized operator $A^2\Box_g$ has divergence density $w_0^{-1}m(s,z)\,ds\,dz$, where $m$ is smooth and positive through the closure (use a fixed smooth angular density). Indeed the original volume is smooth and positive, the spatial Jacobian is $w_s$ times a smooth positive factor, and normalization divides the density by $A^2$. Use the fixed measure $ds\,dz/w_0$. Then the principal operator is
$$
 P=\partial_s^2+\operatorname{div}_{dz/w_0}(w_0^2 P_s\,d_z).
$$
The difference consists of $O(1)\partial_s+O(w_0^2)D_z$ terms from $\log m$. Although the measure is singular, the coefficients of the displayed differential operator are smooth up to the edge, by the two powers of $w_0$.

Write $\|\cdot\|_\tau$ now for the $L^2$ norm with this fixed measure and weight $s^{-\tau}$. Apply the commutator calculation of Weight §§1–2 with $s$ in place of $r$, $b_s+w_0 a_s$ as multiplier and (3) for the angular lower bound. The error $P((\tau/s)(b_s+w_0 a_s))$ is still $O(\tau/s^3)$. We get
$$
 \tau^3\|s^{-2}u\|_\tau^2+\tau\|s^{-1}\partial_s u\|_\tau^2
          +\tau\|w_0^{3/2}D_z u\|_\tau^2
            \le C\|A^2\Box_g u\|_\tau^2 . \tag{4}
$$
All first-order corrections above are absorbed. Fixed chart cutoffs in $z$ cost $O(w_0^2)D_z$ and bounded zeroth-order terms. These integrations hold for arrays flat in the original $r$ uniformly to the edge and cut off for $s\ge s_2$ small. The coordinate change is smooth on the closure and $r=s w_s$, so every fixed derivative decays as $O((s w_0)^N)$ for arbitrary $N$. Cut off at both $s=0$ and $w_0=0$, then pass to the limit for each fixed $\tau$. No boundary term survives.

The original coordinate normal $n=\partial_r$ satisfies
$$
             w_s n=\partial_s+O(s w_0)D_z .
$$
This follows from the inverse flow and $\beta_s=O(sw)$. Its normalized field $w_s n$ has bounded divergence in the fixed measure and acts on $\log w_0$ by a bounded coefficient. Integrating by parts as in (6) of Weight gives
$$
           \tau\|s^{-1}w_0 Q\|_\tau\le C\|w_0 w_s n Q\|_\tau .
$$
Every first derivative in the original coordinates multiplied by $w_0^2$ is bounded by $C(w_0|\partial_s u|+w_0^2|D_z u|)$ on an array $u$ (in norm). Use the wave and transport system with these estimates. Its wave right-hand side is multiplied by $A^2=O(w_0^2)$ and its transport right-hand side by $w_0 w_s=O(w_0^2)$. Thus the terms in $Q$ and first derivatives of curvature are all controlled, with room to absorb as $\tau$ grows.

For a Killing variation use [System §2](System.md#2-extending-a-commuting-germ-along-the-whole-cylinder). For two vacuum metrics one can use the exact difference of the two parallel-frame systems there. Both have the same initial fiber metric. Subtract the transport equations and their first derivatives, and subtract the two curvature wave identities, putting the first scalar wave operator on the curvature difference. Its coefficient difference acting on the second smooth curvature uses only the frame and connection differences and their first derivatives. Thus (1) of System holds for differences with $J=0$, using both vacuum equations. All coefficients are uniformly bounded in the original charts. With a fixed cutoff in $s$, one up to $s_1<s_2$, the costs on its support are bounded by $C s_1^{-\tau}$ by flatness at the edge. The limit forces zero on $s<s_1$. This proves the assertion.

## 4. A proper patch

In [Examples §2](Examples.md#2-zero-first-derivative-and-strictly-positive-second-derivative), let $D$ be the portion $0<\theta<L$ over the two remaining circles, with $\sqrt2\pi<L<2\pi$. The only tested directions have $k_y=0$ and $k_x=\pm k_\theta$. For $w=w(\theta)$ the condition becomes $w+2w''>0$. Take
$$
          w=\sin(\pi\theta/L)+\epsilon\sin^2(\pi\theta/L).
$$
The first term gives a strict inequality on the interior and the second gives a strict inequality near the two ends for small fixed $\epsilon>0$. Thus one can use a proper angular interval, despite null tangencies at all points. Conversely for a function of $\theta$ vanishing at the endpoints and positive in between, pairing with $\sin(\pi\theta/L)$ shows the necessity of $L>\sqrt2\pi$ for this test. This is a test threshold, not a nonuniqueness assertion for shorter intervals.

## 5. Isolated degeneracy

In particular, assume weak null convexity on a neighborhood of a point in the spatial face, with strict null convexity at every other point of that neighborhood. No second-derivative sign is required at the exceptional point. Choose coordinates $y$ centered there and take $w=1+C|y|^2$ on a smaller ball. At the center the Hessian on horizontal vectors is twice $C$ times the Euclidean square of their projections, positive uniformly on the compact unit null set. Thus large $C$ gives (1) regardless of $q''_0$. Extend $w$ positively inside the patch with a simple zero at the boundary, which has no tested directions. This gives local continuation at the exceptional point. The same construction works for a smooth submanifold of degeneracy if the tested null directions are uniformly transverse to it and one can localize without introducing other edge obstruction.

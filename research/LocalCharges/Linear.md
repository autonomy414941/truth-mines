# Linear continuation and elimination of the compact error

Here we use the reference with temporal $t$ and timelike levels of $s$ as in the [statement](README.md). No analyticity of the changed metric is involved.

## 1. A distributional gauge lemma

Let $b$ be a stationary $H^1_{\rm loc}$ solution of the linearized vacuum equations at the reference $g_0$ on the product, supported in a spatially compact subset of $I_s\times M$. Then
$$
                         b=\mathcal L_X g_0                       \tag{18}
$$
for a stationary $H^2_{\rm loc}$ field $X$ which is zero at all sufficiently low levels of $s$. In particular it vanishes on any connected open region where $b=0$ which meets those levels. The last assertion uses uniqueness for Killing transport.

To prove this, prolong (18). With covariant components write
$$
           \nabla_i X_j=A_{ij}+\tfrac12 b_{ij},\qquad A_{ij}=-A_{ji}.
$$
Commuting derivatives gives
$$
     \nabla_i A_{jk}-\nabla_j A_{ik}
         =([\nabla_i,\nabla_j]X)_k
                    -\tfrac12(\nabla_i b_{jk}-\nabla_j b_{ik})
         =:F_{ijk}(X,b).
$$
The commutator means its zeroth-order curvature expression. Therefore
$$
           \nabla_i A_{jk}=(F_{ijk}-F_{jki}+F_{kij})/2 .
$$
These formulas are valid for distributions. Solve just the equations for $\nabla_{\partial_s}X$ and $\nabla_{\partial_s}A$ with zero data below the support, on each line of the product. These linear transport equations have $L^2_{\rm loc}$ forcing and smooth stationary coefficients. They give a stationary $L^2_{\rm loc}$ pair, supported spatially in the product of $I$ and a fixed compact subset of $M$. No choice of $s$ as a **geodesic** coordinate has been made.

We prove that all the equations for the first derivative of $X$ hold. Suppose they hold below a level $s_*$ and consider a point on that level. Use an analytic chart of the reference there. Replace the face locally by a real analytic timelike face tangent at the point with the open negative side inside $\{s<s_*\}$. For instance use the linear term of $s-s_*$ plus a sufficiently large multiple of the coordinate distance squared. In analytic Gaussian coordinates $(r,y)$ on this face the metric is $dr^2+h(r,y)$ with $h$ analytic. The equations
$$
       2\partial_r \widehat X^r=b_{rr},\qquad
       h_{ab}\partial_r\widehat X^b=b_{ra}-\partial_a\widehat X^r
$$
extend $X$ from the negative side as a distribution by successive primitives. Equivalently choose any distributional primitives and fix their $r$-independent terms on the overlap. The prescribed equations there guarantee agreement. Now
$$
                      d=b-\mathcal L_{\widehat X}g_0
$$
is a distribution vanishing on the negative side with $d_{r\mu}=0$. It satisfies the linearized Ricci equation by naturality and vacuum, which hold here as identities of linear differential operators. The tangent-tangent components of that equation on $d_{ab}$ have normal second derivative coefficient $-\tfrac12$ times the identity. All other terms contain at most one normal derivative, as seen from the coordinate Ricci formula. This analytic system is noncharacteristic. Holmgren uniqueness for distributions gives $d=0$ near the contact point. One can use the system version directly, or reduce to a first-order noncharacteristic analytic system by adjoining the first derivatives of $d_{ab}$.

The resulting field with its skew derivative solves the prolonged equations there. It agrees with the original transported pair on the known side, hence agrees in a smaller neighborhood by distributional uniqueness along the transverse $\partial_s$ lines. This proves local continuation of the first-derivative equations through the point. Cover the relevant compact set of $M$ at the level by finitely many neighborhoods at fixed $t$ and use stationarity. Thus a first stopping level in $I$ is impossible. This proves (18). The prolonged system now gives one weak derivative of $A$ in $L^2_{\rm loc}$ and then two of $X$.

In particular, if $b$ is supported strictly inside $D$ the field is zero in an inner collar of $\partial D$. Indeed a point of minimum $s$ on $\overline D$ lies on $\partial D$ since $s$ is a coordinate. The support stays above this minimum, and the boundary collar can be taken connected. No assumption about the fundamental group of the angular variables is needed.

## 2. Normalized limit

It suffices by (8) to show $E^2+J\le C D_c$. Otherwise take a sequence with assumed Hölder distance tending to zero, $E^2+J>0$ and $D_c=o(E^2+J)$. By (17)
$$
                 E^2+J\le C L E,\qquad L\le E .
$$
Thus $L>0$, $E\le C L$, $L\to0$ and $J\le C L^2$. The fully gauged differences $h_1/L$ converge on a subsequence weakly in $H^1(D)$ and strongly in $L^2(D)$ to $b$ of norm one in $L^2(D)$.

The limit satisfies the linearized vacuum equations on $D$. Indeed the changed Einstein tensor has $L^1$ norm at most $C J$ also in the full gauge. Testing the nonlinear remainder on a fixed smooth compactly supported test in the interior costs $O(E^2)$ by one integration by parts. Terms with two derivatives of the change already have one extra undifferentiated factor. These facts give the claim on division by $L$ since the reference is vacuum. Testing spatially suffices by stationarity. Also $b$ satisfies the linearized maximal equation and spatial divergence gauge
$$
                 \kappa'(g_0)b=0,\qquad
                 \operatorname{div}_0 b_{\rm spatial}=0 .        \tag{19}
$$
This follows from (6), exact maximality in the full gauge and the same first-order Taylor estimates.

In the buffer of (7), $V/L$ is bounded in $H^2$. Pass to a weak limit $V_0$ there, with zero trace on $\partial D$. The pure-gauge expansion in [Gauge §2](Gauge.md) gives $b=\mathcal L_{V_0}g_0$ on this collar since its quadratic remainder after division tends to zero in $L^2$. Cut off $V_0$ to zero inside, keeping it unchanged on a smaller collar, and call the resulting stationary field $V_1$ on $D$. Extend $b-\mathcal L_{V_1}g_0$ by zero to the full product. It has compact spatial support inside $D$ and is linearized vacuum. By §1 this difference is a Lie derivative with field zero in a collar of the boundary. Adding back $V_1$ on $D$, obtain $b=\mathcal L_Zg_0$ for a stationary $H^2$ field $Z$ with zero boundary trace.

Write $Z=fT+Z_{\rm sp}$ in product coordinates. Linearized maximality in (19) is the scalar equation of [Gauge §1](Gauge.md) linearized at the identity, up to sign and nonzero density. A spatial diffeomorphism alone leaves maximality unchanged. Its Dirichlet coercivity gives $f=0$. Now $b_{\rm spatial}=\mathcal L_{Z_{\rm sp}}\gamma_0$. Testing the spatial divergence equation against $Z_{\rm sp}$ gives zero squared norm of this Lie derivative. The zero boundary trace forces $Z_{\rm sp}=0$ by Korn's inequality. This contradicts the unit norm of $b$ and proves (2).

If the right side of (2) is zero then $g_0=\Psi^*g$. Push forward any reference rotations by this stationary diffeomorphism. Their Killing equations, commutation with $T$, and group relations remain valid. Off the compact region they are the original rotations.

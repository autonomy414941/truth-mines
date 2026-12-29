# Vacuum examples in dimension five

Throughout $t$ is real, angles have period $2\pi$, $T=\partial_t$ and $d\widehat t=dt+2d\theta$. The changes involving $\widehat t$ are understood on a cover. They preserve the noncompact stationary direction. None of these examples is asserted to be a whole black-hole exterior.

## 1. A persistent closed family in the stationary quotient

Put $a=1+r$ and
$$
     g_*=dr^2+a^{4/3}(-d\theta^2+dx^2)
                    +a^{-2/3}dy^2+(dt+2d\theta)^2 . \tag{1}
$$
The four Kasner exponents $(2/3,2/3,-1/3,0)$ sum to one, as do their squares. Thus the metric is vacuum by [Boost §1](Boost.md#1-the-homogeneous-reference). It is nonflat since $R_{rxrx}=2/9$ at zero. Also $T$ has squared norm one and $g^{-1}(dt,dt)=1-4/a^{4/3}<0$ near zero, so $t$ is temporal. On $T$-annihilating angular frequencies,
$$
       a^{4/3}q_r(k)=-k_\theta^2+k_x^2+a^2 k_y^2 .
$$
In particular $q'_0=2 k_y^2$ on the null cone. At every radius the two covectors $d\theta\pm dx$ are null with zero normal derivative to **all orders** of their squared norm. Their tangential duals generate null geodesics at fixed radius by the Hamilton equations. The projections close on the angular torus. Thus no strict stationary null convexity holds in these directions, and the Hessian test in [Lapse](Lapse.md) cannot make the opening strict, by integration around a closed projected ray.

In fact no strictly favorable stationary supporting face touches from the known half at any point of this interface. A defining function increasing toward the unknown side with the known sublevel in $r<0$ has a minimum at the contact along these tangent geodesics. Its Hessian there is nonnegative on them. The strict sign for extension from its negative side would be negative.

Every smooth stationary vacuum metric in the same Gaussian coordinates with the two prescribed forms of (1) at zero equals (1) on a smaller positive collar by [Boost](Boost.md). This is a smooth comparison with no angular symmetry assumed of the competing metric. The word closed concerns the quotient, as $t$ is strictly monotone along every future causal curve.

For the opposite sign, take the equally valid vacuum exponents $(-1/3,2/3,2/3,0)$ in the same order. On the null cone now $q'_0=-2 k_\theta^2<0$. This is the type of slab in [Resonant transfer](../ResonantTransfer/README.md). It shows the failure of automatic weak convexity in vacuum. It does not disprove uniqueness.

## 2. Zero first derivative and strictly positive second derivative

In order $(d\theta,dx,dy,d\widehat t)$ prescribe
$$
 Q_0=\operatorname{diag}(-1,1,1,1),\qquad
 Q'_0=\begin{pmatrix}
 0&0&0&1\\
 0&0&0&0\\
 0&0&1&0\\
 1&0&0&-1
 \end{pmatrix}
$$
for the inverse slice form and its derivative. Then $A=-Q'_0 Q_0^{-1}/2$ is self-adjoint for $h_0=Q_0^{-1}$ and $\operatorname{tr} A=\operatorname{tr}(A^2)=0$. Hence [Boost §1](Boost.md#1-the-homogeneous-reference) constructs an exact vacuum metric. On the restricted angular space $q'_0(k)=k_y^2$, and $q''_0(k)=k_\theta^2+k_y^2$. Consequently [Weight (1)](Weight.md) holds despite two null lines of equality in the first test. The initial inverse form gives $g^{-1}(dt,dt)=-3$ and $T$ spacelike.

## 3. Varying first normal data

Use order $(d\theta,dx,d\widehat t,dy)$ and prescribe
$$
 h_0=\operatorname{diag}(-1,1,1,1),\quad
 h_0^{-1}K_0=\operatorname{diag}(p,p,q,c),\quad
 q=C-2p,\quad c=3p^2/C-2p ,
$$
where $C>0$ is constant and $0<p(y)<C$ is a nonconstant periodic function. The Gauss and Codazzi constraints are
$$
      2p^2+q^2+c^2=(2p+q+c)^2,\qquad
      \partial_y(c-2p-q-c)=0
$$
since the slice is flat and the shape operator depends only on $y$. Both hold identically. Moreover $B'_0=2(p-c)=6p(1-p/C)>0$ for the transverse inverse form of [Block](Block.md), with $z=(\theta,x)$. The principal curvatures and generally even the trace vary over the face.

To see that actual metrics occur take, for instance, $p=C(2+\cos y)/4$. Solve the analytic angular Ricci equations of [System §3](System.md#3-comparing-two-metrics) by Cauchy–Kowalevski for $h$ with $h(0)=h_0$, $h'(0)=2K_0$. The normal is noncharacteristic for this system. The analytic solutions agree on overlaps by uniqueness and the collar can be uniform by compactness of the angles and translation invariance in $t$. The remaining Einstein components vanish by contracted Bianchi. Indeed with zero tangential Ricci components the scalar curvature is $R_{rr}$, so the $r$ component of Bianchi solves for $\partial_r R_{rr}/2$ and the tangential components for $\partial_r R_{ra}$ with only tangential derivatives and order-zero terms in these remaining Ricci entries. The constraints give zero initial values. Analytic uniqueness applies again. This construction provides test data. The symmetry conclusion of Block applies to **any smooth** vacuum metric with those prescribed forms.

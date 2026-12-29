# Geometry, size and distinct roles of the two equations

## 1. Stationarity and the failure of the rotations

For (1) all the inverse changes are in the orbit block, independent of $t$. Equation (14) keeps the base block, the volume density, and $T$ as a Killing field. The perturbations are supported well inside the principal domain. The full metric can be extended as the original one wherever the original is defined outside the support, including the horizon. No assertion of vacuum there is needed beyond equality on those collars.

On the unchanged outer open set test the two scalars
$$
          X=g(T,T),\qquad Y=|dX|_g^2 .
$$
At $(x,y)=(0,-2)$ they have linearly independent differentials by [certify.py](certify.py). In that computation
$$
 X=-H(y,x)/H(x,y),\qquad
 Y=\frac{(x-y)^2(1-\nu)^2}{H(x,y)}
                \big(G(x) X_x^2-G(y)X_y^2\big)
$$
and $X_xY_y-X_yY_x>0$ at the test point. Thus a global Killing field commuting with $T$ has zero base component there on a whole open set of the base times all orbit variables. For **each** fixed orbit point $(t,\phi,\psi)$ its base component on the whole principal domain satisfies the Killing equation of the unchanged Riemannian base. This is the base-base part of the full equation because the block has no orbit dependence and mixed terms vanish. Uniqueness of Killing transport on the connected principal base forces the component to be zero everywhere. Now the mixed equations and invertibility of the orbit block make all orbit components independent of the base.

At one unchanged base point the remaining equations say that this field on $\mathbb R\times\mathbb T^2$ is Killing for a constant nondegenerate form. Its lift is affine by differentiating the Killing equation, since the connection is flat. Periodicity kills the two angular columns of its linear part, and commutation with $T$ kills the time column. The field is therefore a constant combination of $T,\partial_\phi,\partial_\psi$ on the entire principal region.

Choose a tail switch where $E$ in (12) is nonzero at some base point. Such points exist even just on the switch where a new mode is turned on while evanescent, since otherwise its cut amplitude would solve the analytic elliptic equation (6) from zero on an open interval to the strictly positive uncut values. On that base fiber the $X,Y$ off-diagonal component of (12) is a nonzero multiple of $\sin(p\cdot\alpha)\sin(q\cdot\alpha)$ in the dual angular frame of Switch. The changes (14) in the $T,T$ slot do not enter. A constant rotation preserving this component kills both frequencies $p+q,p-q$ by Fourier independence. They are independent, so no such nonzero angular component exists. Continuity gives the conclusion about the algebra on the full exterior. In particular even a single open collar of the old rotations has no such global rotational extension.

## 2. Why these metrics are not vacuum

This can be seen directly without assuming any rigidity theorem. At the turn-on of $H_c$ in [Interior §2](Interior.md) there is a connected open annulus on which every coefficient is independent of the orbit variables. There are no switches there. The new inverse equals the original one on an open subannulus and differs where $\zeta>0$ since $\lambda_m>0$ and the angular term is unchanged by volume compensation.

If the metric were vacuum on this annulus, its orbit block $\Lambda$ would be analytic in the original $x,y$ coordinates. Indeed in the block form with orbit-independent coefficients the orbit-orbit Ricci equations have principal part
$$
                -\tfrac12 g_{\rm base}^{AB}\partial_A\partial_B
                                      \Lambda_{ij}.
$$
This follows immediately from the coordinate second derivative formula since derivatives in orbit directions vanish. The remaining terms are analytic functions of the invertible blocks and first derivatives. The given base block is analytic positive definite. Interior analytic elliptic regularity for analytic systems (Morrey) gives the assertion. The identity theorem would give equality of the orbit blocks across the connected annulus, a contradiction. Thus the nonvacuum assertion is verified separately. In (2) the actual metric is vacuum and the added term in the wave equation is essential.

## 3. Flat error sizes

Localize to the tail. On each $I_j$ in either construction the relevant error satisfies (13), including after the scalar correction in (2). The solution norm $W(s)$ of the statement is at least $e^{-3L_j}$ when $s\in I_j$. To see this, integrate over
$$
                     s_j-4w_j/5<s'<s_j-7w_j/10 .
$$
There the $j$th amplitude is at least $e^{-L_j-C L_j/J_j}$ by Modes, with no corrections, and the neighbor is negligible. Angular orthogonality alone also gives this lower bound up to constants and the factor $\sqrt{w_j}$. Combining (9) and (13), using the monotonicity of $W$, gives the $C^l$ bound by $C_{l,N} W(s)^N$ in the statement. Away from the $I_j$ the tail errors vanish. The statement about $\Box_g f_i$ follows by subtracting (1), since every fixed derivative of $f_i$ is bounded on the collar.

## 4. Angular bounds

Use the argument in [Sharp face, Regularity §2](../SharpFace/Regularity.md#2-angular-estimates-on-a-complex-neighborhood). On $I_j$ extend the trigonometric expressions to complex angular polydiscs of radius $\delta_j=c_* D_j^{-3/2}$. The loss on a fixed number of factors at indices $i$ with $|i-j|\le1$ is at most $\exp(C c_* L_i)$ by (7), since adjacent $D$'s are comparable. Taking $c_*$ small preserves exponential smallness of the dominant and weak terms. One can take all real derivatives of any prescribed fixed finite order used in the formulas before applying this argument. In (12) there is no angle-dependent denominator, and the factors $1/a$ cost at most $e^{C L_j}$. Thus (13) with a smaller $c$ holds throughout these polydiscs. The inversions in (14) are uniformly regular there by smallness. In (2) use the exact complexified identity $D_1=1$ for the uncut dominant mode alone. Every change carries a weak factor of size at most $e^{-c H_j}$, so $|D_1|\ge1/2$ on the same small polydiscs. The base derivatives used for the potential do not change this conclusion by the lower bound on $\mu$ and the real fixed-order estimates for the amplitudes. In the gaps, where no correction occurs, estimate each uncut mode separately.

Cauchy's estimate now gives bounds $C^{n+1}n! (D_j^{3/2})^n e^{-cL_j}$. For $n\ge e^j$ use the upper bound on $D_j$ in Modes and monotonicity of $A$ to prove (4). For smaller $n$ the exponential in $L_j$ absorbs the entire factor $j^{3n}$. All interior changes are finite sums of trigonometric polynomials and analytic matrix operations with uniformly nonsingular real denominators on compact subsets, or angle-independent changes. This yields (4) globally for each example. Constants are allowed to depend on the example.

For divergence in place of (3), a nonempty spatial support compactly contained in this principal rectangle has an extreme point of the coordinate $x$. At such a point $x=\mathrm{const}$ is timelike by positivity of the base inverse. A fixed linear combination of $T,\partial_\phi,\partial_\psi$ is timelike in a neighborhood, and (4) bounds all its iterated derivatives of the stationary wave in the corresponding linear coordinates. The local unique continuation theorem of [Sharp face, Regularity §1](../SharpFace/Regularity.md#1-divergence), applied with the appropriate sign of $x$, contradicts the choice of point. This also explains why an unrestricted passage from differentiability to (4) in the divergent range cannot be part of a general stationary wave proof.

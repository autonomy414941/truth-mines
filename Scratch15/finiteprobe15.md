# Finite probe comparison, and a missing bound on clipped widths

w-4b26. Scratch for ②. This is an incomplete route to a central germ. It is independent of the proof of the power rate. I use B Chapter 8 and the conventions of staircase-power.md §§1,4 (S). The large geometric inputs are external. This note is about a finite step and does not assert a new case of BSD.

The objective is exponential decay in the time gap between two suitably filtered pulses after removing the central term of the explicit formula. The powers in S are in the lengths of intervals in log frequency, far short of such an estimate. For this question the cost of the first input in S §6 is inconvenient. It is an energy at **infinite** source width. Here the corresponding input is a loss at **finite** width, and the vertical sweep is exact.

## 1. Finite sweep

Use three ordinary edges as in S §4. Write P from y to x, F from y to z, G from x to z. Set

    p = ν(P),   f = ν(F),   g = ν(G),   q = μ(G),   Y = y+p,   w = Y+f.
    v(s) = sy−l(s) = V_P(s,y),   A(s) = s(y+f)−l₁(s) = V_P(s,y+f),
    B(t) = tY−h(t) = V_F(t,Y).

V here lists the target first. Let U(s,t) be the volume with effective widths s at x, y at y, t at z. Take n≥1, sᵢ=ia, tᵢ=t₀+iq with a,q>0 and t₀≥0. Write X=na, K=X+g, T=t₀+nq. For the potential

    Z(s,t) = (A(s)/w)·(tY−h(t+q))−U(s,t)

the second comparison in (S9), evaluated at ε=1, gives Δₜ Z≥0. The first gives for a horizontal step

    Δₛ Z ≥ −a(h(t+q)−h(t)) + (B(t)/w) Δₛ d(s),
    d(s)=l₁(s+g)−l₁(s).

Indeed ΔU≤(B(t)/w)ΔA(s+g), with ΔA(s+g)=ΔA(s)−Δd(s), and 0≤ΔA≤aw. These use the uncentered argument behind B (8.45), which is for the finite ordinary diagram, including the effects of deleting one of the leaf vertices. Zero endpoints follow by continuity. Subtract (B(t)/w)d(s) from Z as in (S11). Since B(t+q)−B(t)≤wq, each step in s and then t costs at most aΔh+qd(s+a), and ad(s+a)≤gΔl₁. Thus, with J=A(X)/w,

    U(X,T) ≤ J(TY−h(T+q)) + R,
    R = a(h(T)−h(t₀)) + (qg/a)l₁(X) + (B(t₀)/w)d(0) − (B(T)/w)d(X).       (1)

This avoids the bound of order KTf in S, which would be too large in a highly unbalanced diagram. We will need only

    T(JY−v(X)) ≤ Tf (l(X)+Xp)/y.                                            (2)

Indeed A(X)≤v(X)+Xf. Subtract wv(X) from YA(X) and use w≥y.

## 2. Move just the second arm

Fix actual widths and begin with P and F, no G. The initial effective widths are K, y, T+q. At y the opposite cut is the tensor product of the two kernels. If their displacements after removing comass are u,v≥0, then min(y,u+v)≤min(y,u)+min(y,v). Integrating against the two slope measures gives

    U₀ ≥ (T+q)v(K)−K h(T+q)

by Y≥y. Apply B (8.24) as G is imposed in thin layers. Use W=μ(F)+q+T. On output at position z and slope λ the effective width at x has limiting expression

    k′ = K+λ−R(z)μ(F),

since the new base profile is the corresponding translated reversal, just as in B p. 545. The effective width at y is unchanged. Let D be the integral of the output volumes over all layers, with total measure q. Then U₀≤U(X,T)+D. As in B (8.42), integration of λ telescopes the degrees at W, giving

    ∫ k′ = qK+Tg+E(G,T+μ(F)).

For precision these are expressions with untrimmed incidences. At each fixed finite problem take the inner shrinks and cell accuracy as in B pp. 543–545, and use the secant estimate in the two widths to measure the output volumes with the effective widths above. The errors in both formulas tend to zero. We need not replace the actual output profiles by their limits, nor assume any regularity of the limiting slope law. In particular the following bound holds as a limsup inequality for the difference of the two sides, using the same finite laws throughout,

    ∫ ( y(k′)₊ − Vout ) ≤ q l(K) + T(l(K)−l(X)) + y E(G,T+μ(F))
       + (K−J)h(T+q) + Tf(l(X)+Xp)/y + R + y∫ (−k′)₊ .                     (3)

To see this, first omit the positive part on the left, substitute the mean and both volume bounds, and use (2). Then restore the negative part on the right. Notice the finite source in h. The term T(l(K)−l(X)) costs at most Tg l(K)/K by concavity.

## 3. What prevents an iteration

The last integral cannot be dropped on the strength of the mean alone. For instance, let D increase, and take 1−D with probability 1/(D+1) and 2 otherwise. The mean is 1, the negative tail has rank tending to zero, but it contributes (D−1)/(D+1) to the clipped mean. This is a test of the scalar implication only. It is not a geometric example.

The small parameter in S is sent to zero at a fixed width W and fixed ordinary profiles. There a finite approximation to the law suffices. In (3), scaling the F and G arms very differently leads to W/mass(G) unbounded even after dividing out the common amplitude. The layer mesh would need to localize z accurately enough to subtract R(z)μ(F). A uniform bound on the first absolute moment of the slopes at each fixed mesh and W does not justify this. Even with a clipping bound, one needs a lower comparison for the output, control of the initial term h(T)−h(t₀) at changing widths, and a passage to signed angular tests. No estimate proving analytic continuation is claimed.

One possible test of a clipping argument is to translate the layers back to fixed width on each compact band by the sharp depth bounds of R Lemma 6.55. The bound for a layer carrying a shrinking time cell should be summed **before** taking the limit. For a fixed old kernel M and simultaneous disjoint increments of total mass below the available effective width, the negative slope tails of the single-increment quotients sum to at most the negative slope tail of M. Indeed M maps generically onto their direct sum by the codimension formula, and an integral generically surjective map only raises quotient slopes. But this argument cannot immediately be applied to successive increments. Their source is progressively smaller.

The scalar sweep, mean calculation and clipping identity are in Scratch15/FiniteProbe.lean, using Stair.lean. finiteprobe15.py tested 1200 exact grids (7692 pairs of moves) via the largest volume compatible with both directional bounds and the elementary product cap. Removing the initial, h or l₁ charges individually failed on 48, 277 and 88 grids respectively. No assertion of geometric realization for these scalar grids.

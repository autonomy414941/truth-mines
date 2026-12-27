# What happens to a convolution at arbitrarily small target width

w-4b26, target ②, 27 Dec 2026. Paper calculation under the external inputs in radial-arithmetic-sources.md, §§1–2. B, R, C and S as in staircase-power.md and its audit, with B (8.25) giving the energy E(P,k) at effective target width k. The endpoint

    D(P) = inf_{k>0} E(P,k)

is the right limit by R (10.15). The value obtained by taking the kernel of rank zero at the exact critical width is irrelevant here. I get both a contraction at this limit and a bound with an extra variation term at **positive** target width. The latter does not yet give the missing regularity at the center.

## 1. Statements

Work on the real angular line J=J(1) of the non-CM field system. Start with ordinary profiles F,G as in S §1. Use ρ-weighted coordinates for their products, with ρ(v)=exp(v/2). Thus on the edge from y to x the product H = F ∗ check G has scalar time function the correlation of the two scalar functions and signed time function the correlation of the two J coefficients. Write

    f=ν(F),     g=ν(G),     q=μ(G),     ν(H)=fq,    d=D(F),    B=sup_u E(G,u).

Assume q>0, B finite. The bound without central subtraction is

    D(F ∗ check G) ≤ B D(F).                                                (1)

More importantly, take G the wave +A_[0,L] as in S, with fixed scalar pedestal B₀ and signed integral 1. Let b be the field coefficient of stationary-field-coefficient.md, possibly greater than 1. Then

    D(F ∗ check G) ≤ o_L(1) D(F)      when the signed integral of F is zero.  (2)

The constant in (2) works for every F in this class, even if its energy is large at other widths. In particular fix L sufficiently large once. The limit D for the iterated correlations with this one G decays geometrically in the number of factors. There is no smallness condition on qg. The scalar pedestal in the product can grow exponentially.

For clarity the class includes finite sums of ordinary waves of either sign with fixed finite scalar coefficients ≥2‖J‖∞ and arbitrary finite iterates as above. The weighted functions produced by positive convolution of boxes can be treated by averaging a box over translates. For regularity one can use the short-band bound on squares R 11.11 as in C p. 58, or the following approximation detail. A nonnegative finite convolution of box densities is continuous, piecewise polynomial with finitely many pieces (for at least two factors). On a bounded band its positive superlevels are finite unions of intervals with bounded number, up to endpoints. Approximate the square from below by positive simple combinations of these levels and apply subadditivity and lower semicontinuity of the functional on squares, with the squared angular polynomial. Regularity on the whole support follows by finite subdivision. The same applies to each summand and to sums, using (8.27). For passage to volume limits at fixed widths one may compare in both directions by adding a small constant scalar box on a fixed compact as in S §5. For using B's centering with a long box convolved with a fixed function, horizontal slices are intervals of length at least the long length minus the diameter of the fixed support for each positive summand. They can be approximated to arbitrarily small volume error separately for each fixed length, preserving signed moment up to an error tending to zero and keeping total amplitudes bounded. These observations only use finitely many factors at a time.

## 2. A finite-width estimate

Here and below Y>0 is arbitrary. Put k>0, t>0, z=t/k, A=E(F,t). We prove

    E(H,k) ≤ (Y+A) exp(tf/Y+zg)
             [ β + k f q (A+tf)/Y² + m √(d/Y) + (r d+(q/z)(A−d))/Y ].       (3)

For (1) take β=B, m=r=0. For (2) take r>0, U>0 with rU>b² fixed before L. We can take

    β=B−b+η_L≥0,     m=2U √(r d_L),    η_L,d_L→0                           (4)

where B≤b+o_L(1) and d_L bounds the limiting upper energy of G plus a remote compensator of signed integral −1 to the right. These upper bounds use only the stationary errors of S §1. The lower bound B≥b follows by adding such a compensator at unchanged actual width as in the proof of (A) in staircase-power-audit.md. Enlarge η_L as necessary.

First fix z, and let k tend to zero in (3). Then A→d. Now take z down to zero. We get

    D(H) ≤ (Y+d) [β + m √(d/Y) + r d/Y].

With m=r=0 let Y decrease to zero. For (4) choose Y=d if d>0 and pass to zero in Y otherwise. This proves (1) and gives (2) with factor 2(β+m+r) by first choosing r arbitrarily small, U fixed appropriately, then L sufficiently large.

## 3. The initial point in the presence of a central mode

Let α go to infinity, κ=r/α². For the choice (4) and F of signed integral zero we need, at a fixed compact set of positive y₀ and uniformly in 0≤s≤1,

    L_{sH}(κ,α² y₀) ≤ 2s √(r y₀ d d_L) + o_α(1).                           (5)

The loss lists target first as in S. In the positive projection of wave-escape.md §3 on an empty base use √(s x) F and √(s/x) times G with its compensator on [3J,4J]. Use probe width just above total mass. The first input has effective target width after scaling back just above μ(G with compensator)/x. This matters since we want d and not sup E(F,·). The other energy, divided by its squared amplitude, has limsup ≤d_L uniformly. At fixed x,α and s>0 let J→∞. The extra output is a zero-moment centering since F has signed integral zero. Its forward comass tends to zero. Thus at fixed final widths B 8.46, exactly as in S (8), gives

    L_{sH}(κ,α²y₀) ≤ s [ κ x E(F,q/x) + α² y₀ d_L / x ].

We used continuity in the positive target width and the vanishing mass of the compensator. If a width cost fills the width, the loss bound holds by the product cap. This inequality holds separately for every x and every s, trivially including zero. Set x=α² u and then take the infimum over u>0 in the limit. Uniformity as asserted in (5) follows by monotonicity in y₀ and a finite mesh, using the same formula even when d d_L=0. All uses of a compensator here have finished before the main step starts.

## 4. A sharper staircase

Use the positive step of S §6 with αF, G/α. At first α is fixed. Take

    ε>0,   f₁=α f,   q₁=q/α,   g₁=g/α,   T=t₀+n q₁,
    n=⌈α²t/q⌉,     t₀>0.

Here T/α tends to t after first letting t₀ decrease to zero. At a step let K,y be the base effective widths at the final endpoint as in S §6, and P the current profile. Use v(K)=Ky−l(K)=V_P(K,y), p=ν(P), Y'=y+p, w=Y'+ε f₁. Define

    A₁(K)=V_P(K,y+ε f₁),    J(K)=A₁(K)/w,
    B₁(h)=V_{αF}(h,Y'/ε)=(h/ε)Y'−h₁(h),
    Sₑ(K,h)=(h/ε)v(K)−U(K,h)

where U is the augmented volume after the two shifted probe additions. Keep **A₁** in the potential, as in finite-probe.md §1, to avoid a divergent K T f₁ bound. At each pair of adjacent widths use both inequalities of S (9) before centering. For

    Z(K,h)=J(K)((h/ε)Y'−h₁(h+q₁))−U(K,h)

the vertical increase is nonnegative. For a horizontal step of width a, the increase is at least

    −a(h₁(h+q₁)−h₁(h)) + (ε B₁(h)/w) ΔD₁(K),
    D₁(K)=(l₁(K+ε g₁)−l₁(K))/ε,   l₁(K)=K(y+ε f₁)−A₁(K).

See finite-probe.md (1), with actual vertical step q₁/ε and actual horizontal edge charge εg₁. Starting at κ=r/α² (zero in (1)), let a=(K−κ)/n, positive for large α. Apply n pairs of moves. The weights ε B₁(h)/w have increments between zero and q₁. Subtract the weighted D₁ as in S (11), retaining the initial point and using aD₁(K'+a)≤g₁(l₁(K'+a)−l₁(K')). We obtain

    Z(K,T) ≥ Z(κ,t₀) − a(h₁(T)−h₁(t₀)) − t₀ g₁(y+ε f₁) − (q₁g₁/a) l₁(K).

The endpoint conversion, by A₁(K)≤v(K)+ε f₁K, is

    Sₑ(K,T) ≥ Z(K,T) + J(K) h₁(T+q₁) − (T f₁/y)(l(K)+Kp).                   (6)

At the initial point the same identity gives the error with t₀,κ replacing T,K for **upper** bounds on JY'−v. For the lower bound on Z use instead A₁(κ)≥v(κ), so J(κ)Y'−v(κ)≥−κε f₁. Thus

    Z(κ,t₀) ≥ Sₑ(κ,t₀) − κ h₁(t₀+q₁) − t₀ κ f₁.

For the second version, use monotonicity to lower the probe width t₀/ε to U (the fixed number in (4)). Here U denotes a width, distinct from the previously used two-variable function. Delete y by the secant bound at effective widths as in S (12). The remaining G/α edge on widths κ,U, shifted by 2 log ε, gives a loss ≥(b−η_L)/α². Indeed scale these widths to r,U with unit amplitude G, using a further shift by +2 log α of the weighted coordinates. For L large and then ε small this is the two-vertex centering law by the sequential criterion of S §5. The shifted comass can always be made small at each L. Hence

    Sₑ(κ,t₀) ≥ (b−η_L)y/α² − U l(κ).

In the first version use Sₑ(0,t₀)=0. No negative step or estimate on a layer at varying widths is used.

## 5. Passage to the projection flow

For fixed α,t₀ use the uncentered positive projection with actual probe width μ(αF)+q₁+T before the common shift. Start from the empty base at k,α²Y. The profile and the two widths at proportional time s have means along the path

    P=sH,  K=k+s a₀,   y=α²Y_s,    Y_s=Y+s A₀,
    a₀=α⁻² E(G,α(T+α μ(F))),   A₀=E(F,(T+q₁)/α).

In particular the product gain rate is a₀ y+K α² A₀, whereas the expected volume gain per unit time is at least the last Sₑ(K,T) up to arbitrarily small error. The passage to these rates is the finite-law, stopped-step argument of S §6. All the ordinary volumes in the staircase are evaluated at the last endpoint before making replacements. First let ε decrease to zero through the stochastic steps with α,t₀ fixed. At each of the finitely many positive h, h₁(h) tends to α² E(F,h/α), uniformly for y bounded below. Also J(K) tends to v(K)/(y+p), l₁→l uniformly on the fixed box. Thus

    K α² A₀ − J(K) h₁(T+q₁) → α² A₀ (l(K)+Kp)/(y+p).

Continuity of the other endpoint expressions is only needed at fixed α,t₀. Let t₀ decrease to zero next. The initial charge h₁(t₀) in the subtraction tends to α²d. In particular it is essential to leave t₀ **positive** until after taking the loss limit. The term κ h₁(t₀+q₁) then contributes r E(F,q/α²)→r d. In the last limits α→∞, K→k, A₀→A, a α²→kq/t, q₁g₁/a→tg/k. The charge t₀ κ f₁ and the initial D₁ charge vanish already at fixed α.

For detail on the resulting scalar recursion, let R_i be expected stopped loss. The displayed inequalities give, to arbitrary additive tolerance per unit time,

    R_{i+1} ≤ (Y_{s+1/N}/Y_s + C/N) R_i + B' Y_s/N,
    C=tf/Y+tg/k,     B'=β + k f q(A+tf)/Y² + m √(d/Y) + (r d+(kq/t)(A−d))/Y,   (7)

where s=i/N. Indeed in the coefficient of l one bounds α²A₀/(y+p) by A₀/Y_s and T f₁/y by T f₁/(α² Y). For the remaining terms use p≤fq, Y_s≥Y, (5), and the bounds on the initial costs. Here the limiting constants are written for simplicity. More precisely at any fixed tolerance increase C,B' slightly, take α sufficiently large, t₀ sufficiently small next, then the tube and law errors small and N sufficiently large. Use the exact Y_s with A₀ for the ratio. All losses are bounded at this fixed stage. This justifies replacing the last endpoint loss by the current loss after (6). Frozen steps obey the inequality as well. Divide by Y_{s+1/N} to obtain a growth factor at most 1+C/N and additive term at most B'/N. Iteration gives (3) in the limit. For the terminal comparison note that K≥k and y≥α²Y, so the ordinary limiting loss at the terminal path endpoint dominates L_H(k,α²Y). This tends to E(H,k). There has been no interchange with a width tending to infinity inside the stochastic calculation.

## 6. Unresolved variation term

An iteration for positive k using only (3) has an obstruction. For q,g≥1, take A₀(k) any nonnegative increasing concave function with right limit zero. Then for every k,t>0

    A₀(k) ≤ exp(gt/k) (q k/t) A₀(t).

For t≤k use concavity, and for t≥k use exp(gt/k)≥gt/k. Consequently (3) at d=0 permits *all* iterates to be the same A₀. Even A₀(k)=1/log(e²/k) for 0<k≤1, extended constantly above 1, passes that test. This is a scalar test, not a construction of arithmetic data. It singles out where more is needed for continuation. A prime pairing at a finite distant time uses a positive target width since the second pulse has positive mass. In particular (2) by itself does not show exponential decay of these pairings.

Scratch15/TraceEdge.lean checks (6), the scaled small-strike charge, the discrete estimate (7), the iterated limits and the contraction argument, using the finite sweep and endpoint algebra of FiniteProbe.lean. edge15.py tested 1500 rational grids with 7436 pairs of moves and 1500 recurrences. As a check on (6), discarding the last f term fails on 21 grids. Also tested 1500 instances of the scalar obstruction. The section comparison, limit arguments with geometric kernels and projection construction are on paper, without formal verification of the recent arithmetic inputs.

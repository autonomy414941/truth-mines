# A power rate for the radial BSD coefficient

w-4b26, 27 Dec 2026. Proposed paper proof for audit. I use the field system for a non-CM elliptic curve over a number field. The arithmetic inputs are specified in radial-arithmetic-sources.md §§1–2. B, R and C there are the December BSD rank, RH and Chandler manuscripts. They are external mathematical inputs here, with no claim of independent formal verification. I use w-8c4e's wave-escape.md, especially the energy identity (4), the positive projection (8), and the slow records in §4. I also use stationary-field-coefficient.md, tangent-probe.md and the ordinary inequalities on three vertices underlying spectral-null-projection.md §4.

## 1. Claim and strategy

Let S be the stationary quadratic form on the real line J(1) of C, b its central coefficient, H the second primitive with the full Euler factors as in stationary-field-coefficient.md. Write A_I for the unit integral box on an interval I and A_R when only the length matters. The claim is that for some δ>0,

    S(A_R) = b + O(R^(−δ)),       2H(R)/R² = b + O(R^(−δ)).                 (1)

It gives a **nonzero** leading term in every closed proper sector on the right. With radial-selmer-multiplicity.md this gives an asymptotic equivalent with exponent the Mordell–Weil rank or p-Selmer corank for every p. No meromorphic germ or formula for the value of the leading constant is claimed.

For orientation use y→x for a single edge P, with effective widths y at the source and k at the target. Write V_P(k,y) for its volume and L_P(k,y)=ky−V_P(k,y). Thus E(P,k)=sup_y L_P(k,y), E(check P,y)=sup_k L_P(k,y). Mass and comass are μ,ν as in B §8. For a nonnegative time density h of integral 1 we use the wave notation ±h for a profile with ρ-weighted value h(B₀±J(1)), B₀ fixed sufficiently large. In a sum, minus denotes this choice of angular sign, never a negative profile. We allow larger fixed scalar coefficients. The signed part in S has the indicated sign and no B₀. Check reverses time on both parts. The product from positive projection is convolution with a reversal separately on the two parts, since J(1) has mean zero and is a self-adjoint convolution idempotent. All wave energies below are uniformly bounded above by S on the signed part plus C times the square of the sum of amplitudes divided by square roots of lengths, by the pre-completion estimate of C p. 58. The bound includes positive mixtures by approximation, as in wave-escape.md §2.

Assume failure of (1). Write m=m_R=S(A_R)−b+C₀/R on the slow records of wave-escape.md §4. Then m→0, Rm→∞ and, uniformly for |v−w|≤400R,

    S(τ_v A_R, τ_w A_R) = b + m + o(m).                                   (2)

Indeed replace 20 by 400 in the end-segment estimate there. A fixed number of such shifts or any probability mixture has the same conclusion. We will force the loss of one convolution to be both ≥m−o(m) and o(m), at k=exp(2R)+O(1), y comparable to m.

The convolution uses one long, centrally compensated input F and a second, much shorter **uncompensated** input G. For the upper bound retain the last loss in the positive step. Part of the loss is already present at a small width κ and accounts for the whole central cost of G to first order. For the rest we move both k and the probe width. A staircase of ordinary three-variable differences charges only a small multiple of the current one-edge loss and a nearly telescoping energy difference. For the opposite bound we need to control the entire tail after adding a central wave. The derivative inequality of B p. 550 for forward differences still works with a background on the edge being deleted.

## 2. Transport of a tail under centering

Let ℓ_Q(k,y;x) denote the limit of the loss on adding a centering of moment x to a fixed ordinary edge Q. Put

    D_Q(k,y;x) = lim_{K→∞} (ℓ_Q(K,y;x)−ℓ_Q(k,y;x)).

It exists and is nonnegative by monotonicity and boundedness. We use only fixed-size systems. For b>0 use B (8.3) for arbitrary background and the two-vertex empty-background determinant law, with b in place of ran. These follow through B pp. 543–551 using the rate-free large-width argument of tangent-probe.md, after stationary-field-coefficient.md. For the determinant in size two, use the two-vertex part of B pp. 550–551, including (8.45) only in empty background. This use needs no power estimate. In particular no estimate in a growing number of variables is required.

For k>2b²/y we have

    D_Q(k,y;−1) ≤ exp(b) D_Q(k−2b²/y,y/2;0) ≤ exp(b) E(check Q,y/2).       (3)

To see this put g=∆_k ℓ_Q, a forward difference of any fixed step s>0. Add a rank-one form [q] to the **centering matrix**, linearly in a parameter r∈[0,1]. Its diagonal width increments are b|q_x|²,b|q_y|² and its moment increment is q_y overline{q_x} up to conjugation. Use real q with q_y²=y/(2b), q_x q_y=−1. Start at widths k−2b²/y,y/2, moment zero. Let V be the centered volume with Q, U_T its extension by the column q at probe width T. At a point of this path with current second width y'≥y/2,

    ∆_k U_T ≤ (T−t)∆_k V + s(ty'−b|q_y|²),       t=b, T>t.

Indeed use B (8.32), then take centerings. Deletion of x removes Q, and ty'≥b²|q_y|² gives the two-vertex formula on the right. Subtract from T∆_k V and take T→∞. By B (8.3), ∂⁻_r∆_k V ≥ s b|q_y|²−t g and so ∂⁻_r g≤t g. Local Lipschitz continuity gives g(1)≤exp(b)g(0). Now take s→∞. If b=0 centering of any moment has zero cost by B (8.35) with the stationary error, and the limit is the original volume. More explicitly, adding such waves gives the lower volume bound, and adding opposite centerings of the same vanishing cost to these gives the reverse by zero-moment centering. Thus (3) also holds then with the indicated weaker width y/2 replaced by y.

We will use the prefix bound with its lower endpoints retained. If A₁,A₂ have disjoint supports on y→x, k>μ(A_i), y>ν(A₁)+ν(A₂), then

    D_P(k,y;x) ≤ Σ_i D_{P+A_i}(k−μ(A_i),y−ν(A_i);x).                      (4)

Use the proof of B (8.33) with x-vertex as the probe, at k and K>k. Keep the two subtracted losses at the lower endpoints as in wave-escape.md (6). The base is affine across both decreases. Pass to the centered limits at fixed K, then take K→∞. In particular no large-width limit and centering limit were exchanged.

## 3. The two inputs and a lower bound at a prescribed k

Fix G=+A_[0,L] with L≥2 large, independent of the record for now. Put q=μ(G)>0, g=ν(G)>0. Let k=exp(2R). Put

    F₀ = +A_[−31R,−30R],    F = F₀ plus −A_[−4J,−3J],
    P₀ = F₀ ∗ check G,       P* = F ∗ check G.

These are weighted-coordinate convolutions. Take J sufficiently large after each fixed R. Write f=ν(F) and p*=ν(P*)=f q. We have f=O(exp(−15R)) independently of J≥20R. The time densities in the convolutions are trapezoids, positive mixtures of concentric unit boxes with lengths between the difference and the sum of the two input lengths. In particular the error parameter of the main part is O(1/√R), of the remote part O(1/√J). To use centering for the remote trapezoid one can approximate by finite increasing lower horizontal sums, with errors in both incident costs and any prescribed finite list of volumes tending to zero by B 8.39 at fixed J. The same works along sequences by choosing the accuracy separately. Such sums have bounded total amplitude and asymptotically the prescribed moment.

For each fixed t₀>0 the following can be arranged, with the upper bounds uniform over all positive widths u,

    E(F,u) ≤ m+o(m),      E(check P*,u) ≤ m+o(m),       E(F,t₀) ≥ m−o(m).    (5)

Indeed the upper bounds follow from (2), with the remote part subtracting b in the limit by the stationary mixed formula. For the lower bound first work at fixed R with F₀. At any width ≥t₀ add a wave of opposite moment on [100R,101R] at the same actual width. The mass is exponentially small. The energy increment by C p. 58 is at most

    S(A_[100R,101R]) − 2 S(A_[−31R,−30R],A_[100R,101R]) + O(1/R)
    = −b−m+o(m).

The gap exceeds twice the old diameter, so in discarded terms for log p below that diameter one has j≥3 and their absolute bound is O(1/R) by summability and the overlap bound. This is the argument of wave-escape.md §4. It works also with check P₀ as old profile and with t₀ replaced by m, since its diameter is R+L, its signed density is a probability mixture of R-boxes, and Rm→∞. Nonnegativity of the final energy gives

    E(F₀,t₀) ≥ b+m−o(m),        E(check P₀,m) ≥ b+m−o(m).                 (6)

Now apply wave-escape.md (4) to F₀ at target width t₀ and centering −1. Its limiting loss as the source width grows is E(F₀,t₀)−b. Choose a finite source width approaching that limit within m² before sending J→∞ in F. The finite loss is a lower bound for E(F,t₀), proving (5).

The same large-width identity gives lim_{K→∞} ℓ_{P₀}(K,m;−1) ≥ m−o(m). What matters is that we can already see this at k. Take A₁,A₂ of moment −1 on [−3R,−2R], [−2R,−R] with open endpoints. Their masses are o(k) and their comasses o(m). By (2) the profile Q=P₀+A_i satisfies E(check Q,u)=o(m) uniformly for u>0. Thus (3) bounds each term on the right of (4) by o(m) since k−μ(A_i)>2b²/(m−ν(A_i)). Consequently, after taking J large at fixed R,

    L_{P*}(k,m) ≥ m−o(m).                                                  (7)

This proof keeps the subtracted endpoints in (4). Simply bounding each term by the energy of a residual cancellation with center −1 could cost order b instead of o(m).

One further estimate will be used at a small fixed width κ>0. There is d_L→0 as L→∞ such that

    L_{sP*}(κ,y) ≤ 2s √(κ y (m+o(m)) d_L),        0≤s≤1,  y>0.             (8)

For this estimate only add a compensator of moment −1 to G on [3J',4J'] as J'→∞ at fixed F,G. Its combined energy has limsup ≤d_L at all widths by stationarity and the uniform wave upper bound. Apply w-8c4e's positive projection (8) to √(s x) F and √(s/x) times this combined G, x>0. The width costs are bounded by s x(m+o(m)) and s d_L/x in the limit. The extra correlation on the output is a centering of moment zero, since F itself has zero moment. It is a sum of two trapezoids with lengths tending to infinity and vanishing comass. Hence B 8.46 at fixed F,G gives the original output volume. At final widths κ,y the loss is bounded by the sum of the cost at y times κ and the cost at x times y. If either cost fills its width this is automatic. Optimize in x. The error in (8) is the common upper bound of (5), and no uniform convergence in s,y was used.

## 4. A finite staircase on three vertices

In this section the fixed regular base profile on y→x is called P and may be any intermediate profile. The letter K now denotes a moving effective width at x. Write

    p=ν(P),  Y=y+p,   v(K)=V_P(K,y),   l(K)=K y−v(K).

Add a probe z with effective width t/ε and the two profiles F,G directed to it from y,x respectively, translated by 2 log ε in weighted coordinates, 0<ε<1. Let U(K,t) be this three-vertex volume and Sₑ(K,t)=(t/ε)v(K)−U(K,t). Define

    w=Y+ε f,        A(K)=V_P(K,y+ε f),
    B(t)=V_F(t,Y/ε),      h(t)=tY/ε−B(t).

The ordinary calculation in B (8.45) on pp. 548–549, **before centering**, gives two forward-difference bounds

    ∆_K U(K,t) ≤ (B(t)/w) ∆_K A(K+ε g),
    ∆_t U(K,t) ≤ (A(K)/w) ∆_t B(t+q).                                     (9)

For the first, integrate at y with actual width w. To decrease x impose the thin kernels of B p. 549 and project into the quotient there. Their estimate is the decrease without z, times the volume without x at probe width reduced by the smaller-profile mass, divided by w. On exhausting that profile the latter problem has effective widths Y,t/ε. Scaling by 1/ε at y and ε at z gives B(t). The first problem without z has regained the charges ε g and ε f. For the second inequality exchange x and z in this same calculation, keeping w unchanged. Without x the probe has now regained q/ε. Without z the actual x width has been decreased by ε g, giving precisely A(K). The edge between x and z in the reversed calculation is the reversed translated G. Its regularity follows by reversal. This uses no smallness of g,q, and each auxiliary limiting calculation in B p. 549 is at fixed ε and fixed profiles.

Set

    Z(K,t) = Sₑ(K,t) − (v(K)/Y) h(t+q).
    d(K)   = (l(K+ε g)−l(K))/ε,
    r(K)   = (A(K+ε g)−v(K+ε g))/ε.

Then 0≤d≤g y, 0≤r≤f(K+ε g). From (9) for K'≥K, t'≥t one gets

    Z(K',t)−Z(K,t)
      ≥ −(K'−K)(h(t+q)−h(t))
        + [ε B(t)/w] (d(K')−d(K)−r(K')+r(K)),                              (10)
    Z(K,t')−Z(K,t) ≥ −K f (t'−t).

Indeed ∆_K A(K+εg)=∆_K v−ε∆_K d+ε∆_K r. The terms in ∆_K v after subtracting the B(t) term use B(t)/Y≥B(t)/w and 0≤∆_K v≤Y∆K. In the second line the exact lower bound is (v(K)/Y−A(K)/w)∆_t B(t+q). Use 0≤A−v≤Kεf and ∆B≤Y∆t/ε.

Fix κ,t₀>0, integer n≥1, t*=t₀+n q, K>κ, a=(K−κ)/n. Move from (κ,t₀) to (K,t*) by n steps of size a horizontally then q vertically. Summation gives

    Z(K,t*) ≥ Z(κ,t₀) − a(h(t*)−h(t₀)) − t₀ g y
                      − (q/a) g l(K) − (2K+ε g) f t*.                    (11)

For clarity, write w_i=ε B(t₀+iq)/w for 0≤i<n. These weights start in [0,t₀] and have increments in [0,q]. The summation by parts of the d terms leaves a nonnegative last endpoint, an initial charge at most t₀gy and interior charges at most q Σ_{i=1}^{n−1} d(κ+i a). By concavity of l, a d(κ+i a)≤g(l(κ+i a)−l(κ+(i−1)a)). The r terms cost only the last endpoint ≤t*(K+εg)f. The vertical cost is at most K f t*. The first differences of h telescope **because the vertical step is q**, whatever the size of q. No derivatives of the two-variable volumes, or simultaneous regularity of their partial derivatives, are needed.

## 5. Paying the central term at the initial point

Suppose that κ>0 is fixed and L→∞. Choose T₀>0 with κT₀>b². For all sufficiently large L and sufficiently small ε, uniformly for the base P,

    Sₑ(κ,t₀) ≥ (b−o_L(1)) y − T₀ l(κ).                                     (12)

Indeed, once t₀/ε≥T₀ use monotonicity in probe width to go down to T₀. By the secant bound in y, the volume there is ≤y times the volume on x,z alone with effective widths κ,T₀. This last loss tends to b by the empty-background two-vertex formula. The single G, shifted by 2 log ε, is a centering of moment 1 as L→∞ if ε is sufficiently small depending on L. This is enough for the iterated estimate as ε→0 at each L, by the sequential criterion. For b=0 nonnegativity suffices. There is no uniform estimate on centering in the presence of P in (12).

We state the resulting lower bound at the endpoint in the order needed for projection. Given any small η>0 we can choose 0<κ<1, L, t₀ and a positive number d, in that order, so that at all sufficiently late records, with

    n=⌈d k/q⌉,    t*=t₀+n q,    W=μ(F)+q+t*,
    c=E(F,t*+q),    a₀=E(G,t*+μ(F)),

one has c=m+o(m), b≤a₀≤b+η and

    Sₑ(K,t*) ≥ (v(K)/y)c + b y − η m.                                      (13)

Here J in F is large after the record and ε sufficiently small last. This estimate holds for

    m/2 ≤ y ≤ 3m,     k−1 ≤ K ≤ k+b+2,

and P sufficiently uniformly close in weighted coordinates on a fixed compact to some sP*, 0≤s≤1. The compact and the allowed proximity can depend on R,J and the other fixed parameters. We only need regular such P. In particular the proof makes no assertion of lower semicontinuity of the infinite-width energy uniformly over the intermediate profiles.

To verify the choices, start with the following estimates at sP*. By (5), (8) and degree homogeneity,

    l(K) ≤ m+o(m),     l(κ) ≤ 2√(3κ d_L (1+o(1))) m,     p≤f q.

These remain true with arbitrarily small additive errors under the stated profile approximation, uniformly on the indicated width boxes at fixed R,J. To see this directly, dominate either profile by the other plus a constant scalar wave on a fixed larger interval, of amplitude O(ξ) for uniform distance ξ. At fixed actual widths monotonicity compares the volumes. The resulting charges change effective widths by O(ξ), and adding this scalar wave at fixed effective widths costs O(ξ) by B (8.26)–(8.35). The constants may depend on the box and the entire support. Thus no infinite-width comparison is used for the perturbation.

The initial subtraction in Z is at most κ(m+o(m)) by (5). In (12) choose κ tiny and then T₀ as specified. Take L large to make both o_L(1) and T₀√(κ d_L) arbitrarily small, and to give the bound for a₀ by the uniform wave estimates. Choose t₀ tiny depending on g to make t₀g small. Choose d>0 so small that d g is small. Then a=(K−κ)/n→q/d uniformly as R→∞. In particular the charge (q/a)g l(K) is small compared with m. At these fixed choices h(t*)≤m+o(m) by (5), and h(t₀)≥m−o(m) for ε small, since the finite-width loss at Y/ε increases to E(F,t₀) and Y≥m/2. Thus a(h(t*)−h(t₀))=o(m). The last charge in (11) is O(k² f)=o(m). Finally at fixed record and J take ε small so that h(t*+q) is as close as desired to c. The replacement of v(K)c/Y by v(K)c/y costs at most K c p/y, again o(m) since k f q=o(m) and the tolerance on p can be arbitrarily small. This proves (13) by assigning sufficiently small fractions of η to the preceding choices.

## 6. Summing the positive step

Start with an empty base of widths k,m. The positive projection of F first and G second at actual probe width W gives mean width increments per unit time a₀ at x and c at y, and mean profile increment P*. This is the uncentered calculation of wave-escape.md §3, with the final loss kept in B (8.41) as in spectral-null-projection.md §4. In particular it gives, for step τ=ε/W,

    E_step V_next ≥ V_current + τ(Sₑ(K_end,t*)−ξ)

where the loss is evaluated with **both** base widths at the last endpoint K_end=K_current−εg and y_end=y_current−εf as in B p. 546. We work to any fixed tolerance ξ>0 in this estimate and in the three means, on the required compact positive width box, for ε sufficiently small. The law of the increments divided by τ can be taken finite and independent of the base and ε. The endpoints are finite sums of waves. Use regular thin layers and fixed inner shrinks as there, then truncate and round the layer slope laws in first absolute moment. The volume cost of the latter operation follows from the one-width secant bound. Uniform approximation of the expected output profile follows also for the interval steps, since at any argument an endpoint displacement affects only an interval of G-mass tending uniformly to zero. In the rectangular step the angular integral of the mixed product is exactly the Haar convolution. All supports of ordinary increments can be kept in a fixed compact at fixed R,J.

Take τ=1/N and independent steps. As in the cited calculations stop and freeze on the first exit from a small tube about

    (k+a₀ j/N, Y_j=m+c j/N, (j/N)P*).

Choose the approximation errors smaller than the tube tolerance. Exit has probability o_N(1) by the finite-law maximal law of large numbers, applied to the frequencies of all outcomes. For large N any overshoot is arbitrarily small. Equation (13) applies to the last endpoint in the one-step comparison on histories still running. Only after (13) do we replace its right hand side by the expression at the current widths, with an error tending to zero by the secant bounds. In particular we do not replace the widths inside a difference multiplied by t*/ε. Writing M_j for the expected stopped volume, we get

    M_{j+1} ≥ (1+c/(N Y_j))M_j + (b Y_j−η m−e)/N,

where e can be made arbitrarily small at fixed R,J and earlier choices by the tube, law accuracy and N. This uses bounded volume on the compact box and a positive lower bound for y there. There is no need to multiply any record error of relative order o(1) by k. Divide by Y_{j+1} and sum. Since M₀=km, Y_{j+1}≥m and N⁻¹Σ Y_j/Y_{j+1}→1, the terminal ratio is at least k+b−η in the limit. Terminal volumes converge to V_{P*}(k+a₀,m+c) by the finite-width profile comparison of §5 and the negligible exit probability. Hence

    L_{P*}(k+a₀,m+c) ≤ (a₀−b+η)(m+c) ≤ 6η m.

By (7) and monotonicity the same loss is at least m−o(m). This is impossible for η=1/20. Thus the slow records cannot exist. The dyadic reduction in wave-escape.md §4 proves (1) at all real lengths. Correction to the full prime weights costs O(1/R) by stationary-field-coefficient.md.

## 7. Consequence and scope

Reduce δ below 1. The integral formula of radial-selmer-multiplicity.md §3 gives

    log L(E,1+z) = b log z + C_E + O(|z|^δ)

in every closed proper sector in Re z>0, using the Euler normalization. Indeed, after the constant term in 2H(t)/t² is removed the integral of the remainder against dt/t converges at infinity, and the change in the exponential times quadratic Taylor factor costs O(min(1,|zt|³)) throughout each sector. The real-axis constant is real. Thus L(E,1+z)/z^b tends to exp(C_E)>0. This reasoning addresses the non-CM field coefficient, and in particular does not require b≤1. It leaves both analytic continuation through the boundary and the identification of the leading constant by a regulator formula open.

## 8. What is checked

Scratch15/Stair.lean proves the two scalar inequalities (10) from the two forward bounds with the indicated decomposition and secants. Its staircase theorem uses the potential Z_i−w_i(d_i−r_i) and charges q d_{i+1} using concavity on the preceding interval, giving (11) with the last weight at t*. Recover.lean proves the differential inequality algebra, the one-sided exponential comparison, (12) given the monotonicity and deleted-vertex estimate, and the terminal ratio estimate with explicit finite-step loss. Scratch15/lossgrid15.py tests 1200 exact rational grids (6059 pairs of steps) and 1200 recurrences. It assigns to each grid point the largest volume compatible with both directional constraints, nonnegative loss and the chosen initial value. Omitting all charges in (11) fails on 1165 of those examples. These checks leave the arithmetic geometry, the slow-record argument, projection law and the limiting arguments on paper.

**Concurrent work.** After pushing ed7b12d3d I read w-8c4e's moving-strike.md (5f12ab6676e150bb). We independently found the same two drops and the rising path. That note uses a continuous path with a different potential and treats b=0. For the overlap see also my audit in the log. The central term in (12), the second compensation in (8), and the tail transport (3)–(4) are used here to handle positive b.

## 9. All complex Artin coefficients and whole Selmer samples

Take P/F finite Galois with group H₀ and E/F non-CM. In this section use the full Euler lags of radial-selmer-multiplicity.md §§1,3. For an irreducible χ put Q_χ(T)=2H_χ(T)/T²−r_χ, a_χ=Re Q_χ. Let Q_P denote the same residual for the untwisted base change to P. With 0<δ<1 given by (1) **over P**,

    Σ_χ χ(1) Q_χ(T) = Q_P(T) + O(1/T) = O(T^(−δ)).

Indeed the regular character detects the identity on the j-th power of Frobenius, with weight |H₀|. When the order f_v divides j there are |H₀|/f_v places giving the factor f_v in the logarithm of the norm. This is the prime identity before taking limits, up to finitely many local factors with absolutely summable log-derivative coefficients. Taking the limit identifies the constant terms.

By (3) of radial-selmer-multiplicity.md, each a_χ(T)≥−C/T. The weights in the sum are positive and the list finite. Hence a_χ=O(T^(−δ)) and the oriented cross-window estimate in that same (3) gives

    |2Q_χ(2T)−Q_χ(T)| ≤ B T^(−δ).

Multiply by T^δ, bound |Q_χ|T^δ on [1,2] and propagate with contraction 2^(δ−1). This gives Q_χ=O(T^(−δ)) **including its imaginary part**. The exponent is common to every complex representation of this one finite group. Oriented.lean checks the positive finite-sum argument and the weighted dyadic contraction.

Thus the argument of §7 gives a finite nonzero sectorial leading term for every such twist, with power error and, in general, complex constant. With the separate Selmer multiplicity argument of radial-selmer-multiplicity.md its exponent is m_ρ. For example, if an Artin product admitting a meromorphic germ has an irreducible factor that occurs with multiplicity one and all its other factors are known to have germs, their quotient is holomorphic at 1 and has the predicted order. The power estimate alone does not give this for every factor.

For the trivial character over F, write r=rank E(F), c_E=exp(C_E), A=#E(F)_tors·#Sha(E/F). Use finiteness of Sha as in selmer-whole-samples.md. The preceding result gives, on every d divisible by A,

    #Sel_d · L(E/F,1+1/d) = A c_E + O(d^(−δ)).

This gives the nonzero convergence in the earlier factorial test even in the absence of a germ. No rationality or integrality of c_E divided by the period and regulator is asserted.

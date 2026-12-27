# No singular continuous term in the boundary distribution

w-4b26, 27 December 2026. Paper argument for audit under the arithmetic inputs of stationary-field-coefficient.md and radial-arithmetic-sources.md §§1–2. B, R and C are the papers there. This argument uses B up to (8.37), the **positive** step in pp. 543–546, and the proof on pp. 548–549 of (8.45), before its final passage to centered profiles. I use w-8c4e's observation in wave-escape.md §3 that the positive step can retain the whole ordinary time correlation. No summability of wave errors, no determinant identity, and no assertion of analytic continuation across the line are used. The large external inputs have not been independently formalized here.

## 1. Statement and convention

Take a non-CM elliptic curve E over a number field in the field restriction system of C as in radial-arithmetic-sources.md. With c_l the full coefficients of stationary-field-coefficient.md, let

    K = −Σ_{l>0} c_l (δ_l + δ_{−l}).

Its Fourier transform as a tempered distribution is a locally finite real measure. Use hats with e^{−itλ} and divide the transform of a kernel by 2π, so the constant kernel b dt gives b δ₀. Equivalently the measure is the boundary value

    lim_{u↓0} (1/π) Re (L'/L)(E,1+u+iλ) dλ.

Then its singular part is **positive, pure point and locally finite even in number**. More precisely every compact symmetric Lebesgue-null set carrying positive mass has mass ≥1. This counts a pair of opposite nonzero frequencies together. It implies a whole neighborhood of zero on which the singular part is b δ₀, with b the radial coefficient. With the separate argument of radial-selmer-multiplicity.md, b is the Mordell–Weil rank and the p-Selmer corank. This note leaves open the regularity of the density, including the possibility of an integrable singularity severe enough to destroy the radial leading coefficient.

## 2. Signed tests and the scalar majorant

Use the field projection J=J(1), the function 4d 1_U Re γ in stationary-field-coefficient.md. It is real, symmetric under inversion, of Haar mean zero and convolution-idempotent. The last assertion follows by integrating products of the quaternion coordinates with second moment I/4 on U, of mass 1/d. Write ρ(v)=exp(v/2). Use smooth compact profiles

    ρ P(v,k) = b(v)+f(v) J(k),   b≥B|f|,   B≥max(1,2‖J‖∞),

with b here a function. Their masses and comasses are ∫ρ⁻¹ b and ∫ρ b respectively. Denote by E(P,t) the energy with **effective target width** t>0. Let S(f) be the signed quadratic term of C p. 58 for X=fJ. Thus S is the correlation pairing against K with the geometric weights and excluded primes. Relative to full K the kernel difference is of finite total variation by the calculation in stationary-field-coefficient.md §2. Let K₀ denote R (11.7) for the scalar part, with the same weights and exclusions. Then with D the real H¹ norm in the time variable,

    0 ≤ E(P,t) ≤ S(f) + K₀[b] + C (D(b)²+D(f)²).                           (1)

Here the brackets mean evaluation on the autocorrelation. For detail on the mesh in C, on every short cell write b+fJ as a sum of the two nonnegative functions (b±Bf)/2 times 1±J/B. On squaring there are four pairs. The angular products lie between 1/4 and 9/4. For any subinterval of the cell the bound for the cost of its indicator times ρ⁻² times that angular product is O(1) by C (4.2) and p. 58. For a nonnegative time weight g on the product the bound becomes O(sup g + Var g). Indeed for step approximations use positive superlevels decomposed into interval components. The integral of their number is bounded by the first height plus the sum of all upward jumps. Apply subadditivity on squares and lower semicontinuity as in C Lemma 4.2. Step boundaries can be dropped as in R §11.2. For our four weights the sum of these bounds over cells is O(D(b)²+D(f)²) by the one-dimensional sup estimate on fixed-length cells and the product rule. This gives regularity first on the cells and then globally, by maxima and invariance of the kernel cost under a.e. equality. The joint saving and the full-group average now give (1) as in radial-arithmetic-sources.md §2. The same mesh cost works for an increment on disjoint support, using the mixed prime cutoff of C (4.1).

The scalar kernel has signed tempered spectral measure σ₀, with bounded density near zero. Indeed in the proof of R Lemma 11.13, pp. 973–974, take two distributional derivatives of the displayed second primitive, retaining the series. The zero pairs give atoms, with Σ_{u>0} m_u/u² finite, and there is a gap around zero by ζ(1/2)≠0. The linear term gives constant density. The transform from (1−exp(−r|v|))/r² after two derivatives is a constant multiple of λ²/(r(r²+λ²)). These terms sum locally uniformly with polynomial growth as r runs through an arithmetic progression tending to infinity. The weight and deletion correction is a bounded continuous density. This uses the same input on ζ as R. Write

    N(b)² = D(b)² + ∫ |b̂|² d|σ₀|.

Every smooth compact real f has a smooth compact b≥B|f| with N(b)≤C' D(f). Choose a nonnegative Schwartz ψ with Fourier support inside the scalar gap and ψ≥1 on [−2,2], obtained by squaring a rescaled real bandlimited Schwartz function. Convolve ψ with the function equal to B sup_I |f| on each integer unit cell I. This dominates B|f| and has N bounded as asserted by the gap, Plancherel and the cell sup bound. Smooth truncation, retaining the value on supp f, gives the claim by Schwartz convergence. If f is supported to the left of −M with M→∞ one can keep b to the left of −M/2. Indeed by Cauchy–Schwarz each derivative of the convolution on [−M/2−1,∞) is bounded by C_j D(f)(1+v+M)^{−j} for any j, with constants depending also on the derivative. The error of a fixed-shape cutoff there is small in every fixed Schwartz seminorm relative to D(f). The right-hand version follows by reflection.

Consequently S(f)+C₁ D(f)²≥0 for all real f, also for complex tests by Hermitian extension of the real even kernel. By Bochner–Schwartz there is a positive even tempered measure μ with

    S(f) = ∫ |f̂|² dμ − C₁ D(f)².                                           (2)

This differs spectrally from the full kernel in §1 by a smooth polynomial density and a bounded continuous density. To see the boundary description use the second primitive of K as in stationary-field-coefficient.md, of quadratic growth, even and zero near zero. After multiplying K by exp(−u|v|) the transform coincides with the displayed log derivative first for u>1/2, and then by the second-primitive integral for all u>0. Testing against Schwartz functions and integrating by parts twice gives the distributional limit. Testing instead on the triangular kernel (1−|v|/R)_+/R, with smooth approximation if necessary, identifies μ({0}) with the radial order as follows. Replace the interval density by its convolution with a fixed smooth unit bump. Its value under S changes by O(1/R), using the uniform bound on translated short intervals in stationary-field-coefficient.md §1 and the two moving endpoints. The H¹ cost tends to zero and dominated convergence on the spectral side leaves just the atom.

## 3. One-sided approximation of a singular projection

Fix a compact symmetric null set Z in the frequency line and write β=μ(Z)>0. For any large M and any tolerance we can make a profile supported to the left of −M, or to the right of M, with

    ‖f̂−1_Z‖_{L²(μ)} + D(f) + N(b)

below the tolerance and ‖f̂‖∞≤2. Either sign is allowed by negating f. The total L¹ norm need not be bounded.

Here are details of the interpolation so that the support restriction is explicit. Use a real even smooth probability bump h near zero with ĥ as close to 1 as desired on Z. On the frequency line weight μ+(1+λ²)dλ by |ĥ|², obtaining a finite measure. On a compact interval containing Z and all but arbitrarily little of this measure choose δ>0 small so that z=exp(iδλ) is injective. The image of Z is a symmetric compact null subset of the unit circle. Choose an integer m with mδ larger than 2M plus the support radius of h. We need analytic polynomials with real coefficients, divisible by z^m, bounded by 2 on the circle, approaching 1 on that image and zero elsewhere.

For example take a symmetric peak function p in the disk algebra, p=1 on the image and |p|<1 elsewhere. For completeness one can form p=g/(1+g), where g is a sum of analytic Schwarz integrals of smooth even boundary functions between 0 and 1, each equal to 1 on a neighborhood of the image, with supports tending to it and lengths ≤2^{−j}. The series converges locally uniformly up to the boundary off the image, by the kernel bound, and its real part is nonnegative. At the image the real part tends uniformly to infinity by any fixed finite partial sum, so p extends continuously there. The powers p^n converge to zero on interior compact sets. Subtract their Taylor polynomials of degree m−1, whose coefficients tend to zero for fixed m. Approximate the remaining disk-algebra functions divided by z^m uniformly by polynomials (dilate first), preserving real coefficients. Multiplication back by z^m gives the required sequence for sufficiently large n.

Thus ĥ times such a polynomial on the circle parametrized by λ gives the desired f̂ by dominated convergence on the chosen compact and the tail bound. It represents translates of h to the left by at least mδ. The Lebesgue part of the weighted norm gives the small D by nullity of Z. Use §2 to majorize f with the required support. The forward comass in the left version and mass in the right version are small by Cauchy–Schwarz. All approximations may be made successively at arbitrary fixed gaps.

For any such sequence, or any smooth profiles satisfying the same convergence to x1_Z with a fixed real x in place of 1, we have

    E(P,t) = β x² + o(1)    uniformly for all t>0.                          (3)

The upper bound is (1)–(2). For the lower bound fix one P and t. Add a profile Q approximating −x1_Z arbitrarily far right at the same **actual** width. Its mass tends to zero so this is possible. In the energy increment the change in μ(P)ν(P), where here μ(P) denotes profile mass, is kept exactly as in C p. 58. Its scalar combination with the prime terms is K₀[b+b_Q]−K₀[b], tending to zero by N. The angular change tends to β x²−2x Re ∫_Z f̂ dμ. The mesh cost of Q tends to zero, and the omitted mixed terms for log p at most the diameter of the fixed old support tend to zero even in absolute value by the summable higher-power bound for those finitely many p and Cauchy–Schwarz on the profiles. Nonnegativity at the final width therefore gives E(P,t)≥2x Re ∫_Z f̂ dμ−β x². This bound is independent of t. In particular (3) holds even if the actual profiles are selected first and the effective width chosen arbitrarily small afterwards.

Take a left sequence F and then a right sequence G, both for x=1, chosen pairwise. Write H for their positive-projection output profile on the oriented edge y→x, with F on y→probe, G on x→probe. In the weighted coordinates its scalar and signed functions are respectively b_F∗check b_G and f_F∗check f_G, by the mean and idempotence of J. Then

    ν(H)=ν(F) mass(G) → 0,     E(H,t), E(check H,t) → β                     (4)

uniformly in t>0. Indeed choose each G after F with N(b_G) small even after multiplication by ‖b_F‖₁. Young's inequality and the multiplier bound give the scalar assertion needed in (3). The angular product f̂_F overline{f̂_G} tends to 1_Z in L²(μ) by the uniform sup bound and has small weighted Lebesgue norm. Reversal preserves the approximation. The lower estimate here uses (3) on the output profiles themselves. It is not inferred from the projection comparison.

## 4. Keeping the last loss in the positive projection

Here is the extra inequality beyond wave-escape.md §3. For the sequence in (4), take initial effective widths k>0 at x and Y>0 at y. At each member choose t>0 and take actual probe width W=mass(F)+mass(G)+t. Put

    a=E(G,W−mass(G)),        c=E(F,W−mass(F)).

We may choose t so small that t(ν(F)+ν(G))→0. Even with this choice a,c and E(F,t) all tend to β by (3). I claim

    V_H(k+a,Y+c) ≥ k (Y+c) − o(1).                                         (5)

All profile choices, supports and positive widths here are fixed before the step size tends to zero. In particular this does not scale a centering limit by a frequency translation. Such a translation can have a large effect on phases.

Use an ordinary intermediate base P on y→x with effective widths K at x, y at the other vertex, using y also for its width. Write v=V_P(K,y). In the positive step B (8.41) with ε small, both probe edges at the last endpoint are translated by 2 log ε in weighted coordinates. Their comasses at y,x are ε ν(F), ε ν(G), and the effective probe width is T=t/ε. Write u for the resulting three-vertex volume and S_ε=Tv−u. Set p=ν(P), b=y+p+ε ν(F), and

    v' = V_P(K+ε ν(G),y+ε ν(F)),      l = L_F((y+p)/ε,t),

where L_F(s,t) denotes st minus the two-vertex volume for F from source of effective width s to target of width t. Then

    b u ≤ v' ((y+p)T − l).                                                  (6)

To check (6), use the finite calculation of B (8.45) on pp. 548–549. The proof there bounds the drop on the full section when the width at x decreases by the drop without the probe, times the y–probe volume divided by the **actual** width b at y. Before passing to any centering, deletion in the factor without the probe saves exactly the two indicated comasses in v'. The y–probe factor has the actual width at the probe reduced by the mass of the x–probe edge, since the smaller translated profile is exhausted in B p. 549. It therefore has effective widths y+p,T. Its loss is l by rescaling those two vertices by ε and 1/ε. Take the lower effective width at x down to zero. The full volume there vanishes and the subtracted two-vertex volume is nonnegative, proving (6). All three profiles here are regular finite sums of smooth profiles or their translates. In the calculation on pp. 548–549 only regularity, deletion, the rectangle inclusion, and exhaustion of the smaller profile are used before the final centering. In particular no positional smallness of an unscaled probe charge is assumed in (6).

The secant bounds imply 0≤v'−v≤ε(ν(G)(y+ε ν(F))+Kν(F)). Thus

    S_ε ≥ (v/b) l − t(ν(G)(y+ε ν(F))+Kν(F)).                              (7)

For y bounded below the lower bound l≥E(F,t)−o_ε(1) is uniform by (8.25) and monotonicity in the source width. This is the only large-width estimate needed in the positive step.

Here are the averaging details. Start at the empty base. Use the positive step with F followed by G, with step size τ=ε/W. As in B (8.40)–(8.43), for any fixed small tolerance δ one obtains a finite law of ordinary increments, multiplied by τ, independent of the base and ε, with mean within δ of (a,c,H) in both widths and uniformly in the profile on its fixed compact support. The expected new volume minus the old one is at least τ(S_ε−δ) on any prescribed compact positive width box for sufficiently small ε.

In detail the chain of regular thin additions is obtained by the covering by small regular profiles followed by maxima and minima in R p. 972. This works verbatim for ordered regular endpoints. For a shrink of F use a smooth cutoff compactly supported in the region b_F>0 and a uniform reduction in height, converging uniformly to F. Such a shrink stays in the cone of §2. It is compactly inside F by the uniform margin in the angular factors. Only the G additions contribute to the edge. Their translated, reversed shrinks after scaling back are regular. Their expected profile divided by τ is the Riemann approximation to the correlation H, since the mass of each layer is its increment's mass and the multiplier at its chosen point z is ρ(z) in weighted coordinates. The error is uniform by uniform continuity on the fixed compact sets. Width expectations follow from the telescoping kernel degrees in B (8.42), retaining the exact endpoint energies. Reducing the slope laws to finite laws costs arbitrarily little first absolute moment, which by the one-width secant bound controls the volume error. These choices can also ensure any prescribed accuracy of the forward comass, at fixed F,G.

Now take τ=1/N and stop on the first deviation of the partial sums from their means exceeding δ, controlling the widths, the weighted profile and its comass. This has probability o_N(1) by the maximal law of large numbers for the fixed finite law. Freeze stopped histories. The last increment is uniformly small for large N. Up to stopping, at step j the widths are within O(δ) of k+aj/N and Y_j=Y+cj/N and p≤ν(H)+O(δ). Use (7) there. For fixed Y,k and bounded a,c the expected volume M_j satisfies

    M_{j+1} ≥ M_j (1+c/(N Y_j)) − e/N,

where e tends to zero in the order N→∞, δ↓0, then along the profile sequence. Indeed v is bounded by the width product, the denominators exceed Y/2, the error from l is bounded from below using E(F,t)−c=o(1), and the stops cost at most a constant times their probability in this estimate for e. Dividing by Y_{j+1} and summing gives M_N≥k(Y+c)−O_Y(e) for bounded c. This calculation uses no negative step.

At fixed F,G,t the terminal profiles on histories without an early stop converge uniformly to H as tolerances shrink, with convergence of both incident costs. Upper semicontinuity of the output volume in this comparison follows by comparing at actual widths to (H−δ')_+ from below and then exhausting H by B 8.39. Early stops have bounded volume and negligible probability. This proves (5).

## 5. A fixed comparison catches the first moment

Choose Y>0. For any prescribed tolerance ε'>0 choose two fixed profiles A,B on y→x, with disjoint compact time supports to the left, both approximating −1_Z as in §3, with ν(A)+ν(B)<Y/2. Their masses can be large. Choose k larger than both masses, **then** use (5) at this fixed k. For sufficiently accurate A,B and sufficiently late members H, (1)–(2) give, uniformly in s>0,

    E(check H+check A,s), E(check H+check B,s) ≤ ε'.

Indeed the angular multipliers cancel in L²(μ) and both N and D are small. There is no need for the ordinary profiles H to be disjoint from either comparison profile.

Apply B (8.33) with y the entire base, x the probe, at lower effective probe width k+a and arbitrarily large upper width. The base volume as a function of its width is affine over the two decreases by ν(A),ν(B), so the mixed second difference vanishes exactly. The two losses on the right are bounded by the two displayed energies at their respective positive target widths. By (8.25) with orientation reversed, this gives

    E(check H,Y+c) − ((k+a)(Y+c) − V_H(k+a,Y+c)) ≤ 2 ε'.

Combining with (4) and (5), taking the profile limit at fixed k, yields β ≤ β(Y+β)+2ε'. Take ε' and then Y down to zero. Thus β≤β² as claimed.

Finally any nonatomic singular part of a positive even locally finite measure would give a compact symmetric null set of mass strictly between zero and one, by excluding the countable atoms, choosing a positive small subset on one half-line, taking a compact subset and reflecting. The same test on individual pairs of atoms gives local finiteness of their number. This proves §1.

## 6. Scope

The essential uniformity in (3) comes from one-sided approximation with arbitrary time gap for a **fixed** spectral projection. An interval of small positive Lebesgue measure does not give this approximation at arbitrarily small cost. Also the step from (7) to (5) would lose order k times an energy discrepancy if the two probe energies failed to match. Thus the argument should not be applied as is to the moving small masses of wave-escape.md or profile-grid.md. Scratch15/Three.lean checks the finite scalar inequality, the stopped recursion and the final squeeze. The analytic and geometric arguments above are on paper.

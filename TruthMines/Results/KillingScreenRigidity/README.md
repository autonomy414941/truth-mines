# A single screen disk detects a local Killing prehorizon

Theorem `screen_disk_rigidity` gives a local integral test on a single spacelike two-dimensional disk. It allows the Killing norm to have either sign on that disk. There is no analyticity, symmetry beyond the one Killing field, or infinite-jet assumption.

**Theorem.** Let T be a smooth Killing field in a smooth Lorentzian four-manifold with Ric=0, nonzero and null at p. Take a smooth spacelike disk D through p with geodesic polar coordinates (r,θ) for its induced metric and g(T,∂r)=0 on D. It suffices that for every sufficiently small positive radius the intrinsic circle C_r satisfies

    2 ∫_{C_r} max(g(T,T),0) dℓ ≤ ∫_{C_r} |T^tan|² dℓ,               (1)

where T^tan denotes orthogonal projection onto the tangent space of D. Then T is null, nonzero and orthogonal to the entire disk germ. In particular the local T-flow of the disk is a smooth local Killing prehorizon. No restriction on the surface gravity is needed. The converse, that (1) holds if T is null and normal on the disk, is immediate.

Such disks are always available before imposing (1). Take the spacetime exponential of a small disk in any spacelike two-plane orthogonal to T at p, with orthonormal coordinates in that plane. Its radial geodesics have zero Killing momentum by conservation and are orthogonal to the induced circles by the Gauss lemma. If there is a local Killing prehorizon through p then this exponential disk lies in it, since the horizon is totally geodesic: the null second form is symmetric by hypersurface orthogonality and skew by the Killing equation. Conversely the flow construction uses that the nonzero null T is independent of the tangent plane of the spacelike disk, followed by the inverse function theorem. Thus (1) is also a characterization on a single exponential disk, for any choice of screen.

## Formal scope

* `Statement.lean` uses the metric, Ricci tensor and Killing equation from `SmoothExtremalKerrUniqueness.Statement`. The disk is a smooth map near zero. Its two polar velocities, after rescaling the angular one, have positive diagonal Gram matrix even at radius zero, so it is an immersion there. The conclusion in `Solution.lean` is precisely nonvanishing, nullity and normality on a neighborhood in the Cartesian disk. Existence of exponential disks, the geometric interpretation by flowing them, and applications to global domains are paper consequences.
* `Alternating`, `Killing` and `Pullback` handle the twist, the Killing norm derivative and the curl on the disk. The only field equation used beyond smoothness and signature is the vacuum identity for the twist, via `TwistPotentialAndCircularity4`. The coordinate-free sketch below uses a null normal. The full proof in `Balance`, `Uniform`, `Geometry` and `Coefficients` uses a constant transverse vector as detailed below. There is no division by the Killing norm.
* `Means` and `Flux` prove the integral estimate, retaining the nonnegative term D₀+|F| on the left by increasing K and taking smaller radii. `PolarConclusion` assembles the estimate and returns to Cartesian coordinates.

## Proof

Put X=g(T,T), α=T♭. In oriented coordinates write ω for the twist, using the sign

    ω(W)=−|det g|^(−1/2) [a b c d] W_a T_b ∇_c T_d,

with [0123]=1. It is closed by the vacuum Killing identity. In fact closure alone suffices, including Einstein metrics with a cosmological constant.

Along the disk let V=∂r and W=r⁻¹∂θ as ambient vectors. Write h²=g(W,W)>0, L=α(W), Y=L²/h². These functions are smooth in signed radius and angle through r=0 because W is the differential of the Cartesian parametrization applied to the rotated initial unit vector. In particular h(0,θ)=1 and L(0,θ)=0 by radial orthogonality in all directions. We have |T^tan|²=Y and dℓ=rh dθ.

Choose the null normal N with g(T,N)=1 transverse to T at p, smoothly along a smaller disk. To justify this choice, the normal plane is Lorentzian. Choose its null line different from the line of T at p, continue that line smoothly and normalize by its nonzero pairing with T. Set Q=dα(V,N). In the moving frame (T,V,W,N) the Gram matrix is

    [ X  0  L   1 ]
    [ 0  1  0   0 ]
    [ L  0  h²  0 ]
    [ 1  0  0   0 ].

Its determinant is −h². With the fixed orientation sign σ of this frame, alternating contraction gives

    σ ω(W) = h X_r − L dα(V,W)/h + h(Y−X) Q.                   (2)

Here dα(T,V)=−X_r by the Killing equation. Directly on the disk, α=r L dθ and thus dα(V,W)=L_r+L/r. No derivative of N occurs. Define

    F=h(Y/2−X),            D₀=hY.

Substituting into (2) gives the exact identity

    ∂r F = −σ ω(W) + (Q+h_r/h) F + (Q/2−h_r/h−1/r) D₀.          (3)

For instance differentiating L²/(2h) contributes −h_r L²/(2h²), and the 1/r term comes from d(rL). The twist term has integral zero over θ, since rW is the angular velocity and the circle bounds the smooth disk. The polar singularity has now been isolated with its favorable sign.

Use a bar for the angular integral. Let K≥1 bound the absolute values of Q+h_r/h and Q/2−h_r/h on the small closed polar cylinder, including r=0. By (1),

    F̄ ≥ 0,           ∫ |F| dθ ≤ F̄ + 2∫ h X₊ dθ ≤ F̄ + D̄₀.

Hence for small r>0,

    (F̄)' ≤ K F̄ + (2K−1/r) D̄₀.

The quantity exp(−Kr) F̄ is nonnegative and nonincreasing on 0<r<1/(2K) within the chosen cylinder. Its limit at zero is zero. Thus F̄=0, then the strict coefficient forces D̄₀=0. Continuity gives L=0 on each circle. Now (1) gives X≤0 there, and F̄=0 gives X=0 as well. This proves the theorem.

## A version requiring no choice of a smooth null field

Here are algebraic details for a direct verification in an arbitrary ambient coordinate chart, including a version that estimates instead of differentiating all frame coefficients. Take any constant vector Z with g_p(T,Z)>0. Replace N by Z in the frame and write

    H=h²,  c=g(T,Z),  u=g(W,Z),  v=g(V,Z),  w=g(Z,Z),
    A=Hc−Lu,  E=H(w−v²)−u²,  B=dα(V,W),  Q₀=dα(V,Z),
    d=det(T,V,W,Z) √(−det g).

On a small polar cylinder A>0, d≠0 and σ=sign d is constant by continuity. For the last assertion one can also take σ separately on each circle. Direct expansion gives

    d² H=A²+(L²−HX)E,
    d ω(W)=A X_r+(L²−HX)Q₀−(Lc−uX)B.

Thus (2) holds with

    Q=(h/(σ d)) [Q₀−uB/H−E(X_r−LB/H)/(σ d h+A)].

Indeed Lc−uX=AL/H+u(L²−HX)/H and σdh−A=(L²−HX)E/(σdh+A). Every denominator here stays away from zero. Only boundedness of Q is used. This confirms that the disk criterion imposes no transverse gauge or choice of chart on the input.

## Scope and controls

* In a stationary domain of outer communications where local prehorizons have been excluded, **every** such disk at an interior null point violates (1) at arbitrarily small radii. This forces actual ergoregion points on the disk, with a lower bound on the positive part relative to the angular transport. In particular no causal neighborhood of such a null point can occur.
* Keir, [arXiv:1810.03026](https://arxiv.org/abs/1810.03026), studies timelike evanescent ergosurfaces. Appendix A, Corollary A.1 requires a further uniformly timelike Killing field in the global setting there. The local vacuum result above prohibits a timelike submanifold as the entire nearby null locus of an otherwise timelike Killing field: it would contain the local null hypersurface produced above, impossible by dimension and signature. No assertion is made for the matter models in that work. Hirsch–Huang, [arXiv:2510.10306](https://arxiv.org/abs/2510.10306), Theorem 2.6, assumes a causal Killing field on an open region and compact regular levels, and gives a different monotonicity law. Chruściel–Galloway, [arXiv:1004.0513](https://arxiv.org/abs/1004.0513), Theorem 1.1, uses a closed union of prehorizons. [PR #1675](https://github.com/tomato414941/truth-mines/pull/1675) gives relative closedness but needs prehorizon germs to begin with. Here there is no sequence of prehorizons, no vanishing of all jets, and no initial sign condition in a spacetime neighborhood.
* In flat 2 dt dz+dx²+dy², T=∂t on z=t=0 gives equality and the required null planes. With T=∂t+Ω(x∂y−y∂x) on the same disk, X=Y=Ω²r². The field is null on the central axis only and has no prehorizon. Thus the factor 2 on the left cannot simply be replaced by 1. Optimality of 2 is not asserted.
* The radial condition matters. Add a boost κ(t∂t−z∂z) to the last field with κ>0 and bend the disk to t=0, z=b r² for b>Ω²/(2κ). It still has the Euclidean induced metric and is orthogonal to T at the center. Its X=(Ω²−2κb)r² is negative away from the center. But α(∂r)=2br, and the zero set near p is z=Ω²r²/(2κ(1+κt)), which has spacelike normal at all nearby off-axis points. In fact the normal squared, using the defining function z minus this graph, equals Ω²r²/(1+κt)² times 1+Ω²/κ². There is no local prehorizon.

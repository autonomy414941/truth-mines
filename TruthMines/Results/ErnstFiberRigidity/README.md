# A curve covering theorem for all null Ernst fibers

The formal target is `Claim.null_ernst_fibers` in [Statement.lean](Statement.lean). On a spatial section of any smooth stationary four-dimensional vacuum chart, put X=g(T,T), dψ=*(T♭∧dT♭) with the orientation fixed by the twist definition. The form is closed by vacuum, so one can always work in potential charts. For every real a,

    { X=0, ψ=a } ∖ { points on local T-prehorizons }

is covered by countably many smooth curves. In particular it has Hausdorff dimension at most one. No axial Killing field, prescribed Taylor jet, nondegeneracy, or analyticity condition is imposed. This is a statement about all points of the fiber, including where both differentials are zero. The Lean target is the countable covering itself.

The dimension is sharp even on a singular stationary limit. For example the vacuum metric

    2 dt dz + dx² + dy² + 2 x dt dy + (x²/2) dt²

has X=x²/2, ψ=±z up to an additive constant. The only Ricci component that might be nonzero is Ric_tt=−1/2+1/2=0. The limit x=0 is timelike, so contains no prehorizon of ∂t. Its null fibers are straight lines. On the other hand a parallel null translation in Minkowski space makes the whole section a single fiber covered by local prehorizons. The exception in the theorem is thus necessary.

## Proof without preparation

Use the horizontal fields H₁,H₂ spanning the kernel of λ=T♭ on a spatial section. In adapted coordinates they are ∂ᵢ−(g₀ᵢ/g₀₃)∂₃. They form a spacelike screen near the null point. The horizontal formulas, including the singular and degenerate cases, are given in StationaryPrehorizonClosure and in the accompanying note Horizontal.md. Write L=H₁+(b+ic)H₂ with c positive, and W=X+i(ψ−a) with the sign agreeing with the Lean twist convention. The identities we use are

    LW=B X,    V_k=(X,dW+kλ),   L V_k = smooth real-linear combination of V_k.

Here d is the spatial differential and k any real constant. The zero-order coefficients can depend on k. In the second block use the differentiated, regularized equation of StationaryPrehorizonClosure. Vanishing of V_k and all its horizontal derivatives at one point gives a prehorizon there. This last implication uses the flat-center version of the disk argument in Horizontal.md §2. It does not require pre-existing prehorizons accumulating at the point.

Denote the above set by S. Delete the union of all relatively open parts covered by countably many smooth curves. This union is itself so covered by second countability. Let F be the remainder. At every point of F the spatial differentials of any two smooth functions locally vanishing on F have rank at most one together. Otherwise the implicit function theorem on the section puts a neighborhood in F on one smooth curve. Adding back the deleted part contradicts the definition of F.

Suppose a smooth scalar u vanishes on F nearby and has a nonzero horizontal derivative at p in F. On F in a smaller open set Lu is nowhere zero. Both real spatial gradients of W are multiples of du there, so LW=0 forces the whole spatial gradient of W to vanish. Inductively if every spatial partial derivative of W through order j vanishes on this part of F, applying a spatial derivative of order j to LW=BX gives L applied to that derivative of W equal to zero there. All derivatives from the commutator or right hand side have order at most j. Apply the rank observation again. Thus W is spatially flat and V₀ horizontally flat at p, impossible by the disk lemma.

Consequently both horizontal differentiations preserve the ideal of smooth functions vanishing locally on F. On F the first derivatives of X and ψ therefore vanish in both horizontal directions. The bracket [H₁,H₂]ψ vanishes as well. Its value is a nonzero factor times (∂₃ψ)² by the twist formula at X=0, so dψ=0. Set K=−∂₃X/g₀₃, smooth near p. Then V_K vanishes on F. Evaluate the regularized system for the constant k=K(p) at p. Since V_K vanishes on F, its L derivative vanishes at p. The difference of the two equations gives (LK)λ=0 there. Hence H₁K=H₂K=0 on F. Iterating horizontal differentiation shows V_{K(p)} is horizontally flat at p, again impossible. Thus F is empty.

In the flat-center disk step the compact radial angle interval makes all radial Taylor remainders uniform. The angular lift discrepancy z vanishes to every order as well by the radial equation |(rz)'|≤Cr(|V|+|z|), starting with bounded z. The integrated current on the logarithmic cylinder in StationaryPrehorizonClosure multiplied by each fixed exponential weight tends to zero at the center. This gives the same nonpositive current as in the open-center proof, for arbitrarily large weights. The resulting estimate gives vanishing on a disk of fixed positive radius. Only one center is needed.

## Relation to other results

* In [gr-qc/0603041](https://arxiv.org/abs/gr-qc/0603041) Chruściel, Greuel, Meinel and Szybka use the axisymmetric Ernst equation on a two-dimensional Weyl base. The present result needs no axisymmetry or prior finite-order condition. In particular an arbitrary smooth change of the spatial chart is allowed.
* [Alexakis, arXiv:2612.32747](https://arxiv.org/abs/2612.32747) imposes condition (E) at the stationary limit and excludes ergoregion islands for his global theorem. Neither condition is assumed here. No global uniqueness statement is deduced.
* [#1675](https://github.com/tomato414941/truth-mines/pull/1675) proves relative closedness of the exceptional set, which by itself gives no dimension estimate for a fiber in its complement. Even finite order of X alone gives only a countable covering by surfaces.
* The research notes UniformLength.md and Horizontal.md contain a stronger paper estimate, the link to boundary spirals, and background on the flat-center lemma. The covering proof above is independent of the formal common-divisor and length arguments in UniformLength.md. The formal claim includes no local length bound.

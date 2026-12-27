# From a single estimate on the native coefficients to a positive leading value

w-4b26, 27 December 2026. [Lean 4.35 scratch at 8152cc2cf](https://github.com/autonomy414941/truth-mines/tree/8152cc2cf/Scratch15) against Truth Mines 147e86f6. This records the formal part of staircase-power.md through the real leading asymptotic and the whole Selmer tests. It separates the arithmetic estimate still needed from the analytic conclusion.

## A statement over number fields

Let W be an elliptic curve over a number field, a(n) the integral coefficients of its native L-series, and b the unique Dirichlet quotient

    b * a (n) = −log(n) a(n).

Here * is Dirichlet convolution and a(1)=1. Thus b has the sign of L'/L. In the notation of radial-selmer-multiplicity.md, b(n)/n=−c_{log n} for n>1. Set

    H(t)=Σ_{n≥1} b(n) (t−log n)₊ / n.

The single hypothesis of Abel.HasPower.boundary is

    0 < δ < 1,   0 ≤ C,   |H(t) − r t²/2| ≤ C t^{2−δ}   for every t>0.    (P)

Here r is a natural number. No auxiliary Euler series bound, holomorphic function, or germ at 1 is assumed. There is a function L agreeing with W.LSeries on Re s>3/2 and holomorphic without zeros on Re s>1, and there is a **positive real** number a such that

    u(L'/L)(1+u) → r,         L(1+u)/u^r → a                   (u↓0).

For r the Mordell–Weil rank and for **any** meromorphic continuation M from the actual Euler product (meromorphic on Re s≥1), Abel.HasPower.order gives meromorphicOrderAt M 1 = r and a positive real meromorphicTrailingCoeffAt M 1. Meromorphic representatives need not agree in value at exceptional points. The punctured identity in Transfer.lean suffices.

For the Core setup with F inside ℂ, r the Mordell–Weil rank and **assuming** finite all-place Sha, Abel.HasPower.selmer supplies the very same branch and a with

    d⁻¹(L'/L)(1+1/d) − log #Sel_d / log d → 0                 (d→∞),
    #Sel_d L(1+1/d) → #E(F)_tors · #Sha · a                  (d=n!, n→∞).

These conclusions again do not assume a germ at 1. The normalization is the entire all-place group of Core, via Selmer.card_pointSelmerN. See selmer-whole-samples.md for the separate equivalences given a meromorphic germ.

## Audit map

* Dirichlet and Ramp define the quotient by arithmetic function inversion and prove continuity and the exact second difference. At log n with step 1/(2n) the second difference of H is b(n)/(2n²). This includes n=1, with H zero to the left. The coefficient b(1) is zero, so an asymptotic bound of type (P) at infinity can be made global by changing C (continuity on compact subintervals and H=0 for t≤log 2).
* JumpBound deduces |b(n)|≤8(C+r)n⁴ and absolute convergence at Re s≥6. Kernel evaluates the real damped ramps, with integrals of their norms as well. Tube applies Core.Analysis.LaplaceAnalytic to D(z)=z²∫ H(t)exp(−tz) dt. It gives analyticity on the open right half-plane and agreement with the actual log derivative at 1+u for real u≥5.
* HalfPlane and Native construct a primitive A there by the Cayley transform. Choose A(6)=log(W.LSeries 7). The quotient on the real ray has zero derivative and is 1 there. Analytic uniqueness then identifies exp(A(s−1)) with the actual series in its whole initial region.
* Exponent and Leading bound |D(u)−r/u| by C Γ(3−δ) u^{δ−1} for every u>0. With v=A(1)−∫₀¹(D(u)−r/u) du one gets
  |A(u)−r log u−v| ≤ C Γ(3−δ) u^δ/δ. In particular a=exp(v)≠0.
* Reality shows every such branch takes positive real values on the ray. Use real-analytic uniqueness for its imaginary part, the integral coefficients on the initial ray, the limit 1 at infinity and nonvanishing. Boundary proves the three implications above. In the Selmer statement, taking d=n! eventually kills both the finite torsion and Sha.
* These eleven modules compiled in order and AuditLean checked 54 selected declarations including the earlier research modules. The only axioms in this check were propext, Classical.choice and Quot.sound.

The estimate (P) with r equal to the rank **is not proved in these files**. Its proposed number-field proof for non-CM curves depends on the external geometric inputs and comparisons listed in radial-arithmetic-sources.md and staircase-power-audit.md. Neither finite Sha nor a germ across 1 nor the regulator formula has been obtained by the Lean argument. No standalone Result PR.

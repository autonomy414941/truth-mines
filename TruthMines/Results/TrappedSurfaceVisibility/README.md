# Sharp Causal-Shadow Area Bound and Cauchy-Anchored Asymptotic Exterior Invisibility for Weakly Future Trapped Surfaces

## Overview

`TruthMines.Results.TrappedSurfaceVisibility` proves `Claim.trappedSurfaceVisibility` in
`Solution.lean`, establishing conformal-completion-free
causal-shadow area bounds and Cauchy-anchored asymptotic exterior invisibility for compact
boundaryless weakly future trapped `2`-surfaces `S` in smooth four-dimensional globally hyperbolic
Lorentzian spacetimes `(M, g)` satisfying the null convergence condition `Ric(v, v) ≥ 0` for all
null `v` (in particular, all four-dimensional pure Einstein vacuum developments `g.IsVacuum`,
`Ric(g) = 0`).

### External Problem Context and Mathematical Delta

In the four-dimensional Einstein vacuum **Weak Cosmic Censorship** program (D. Christodoulou,
*Class. Quantum Grav.* **16** (1999), A23–A35, A26 & A34; J. Luk, *Proc. ICM* (2018), §4.4,
Conjecture 4.8; Y. Shlapentokh-Rothman, *C. R. Mécanique* **353** (2025), 379–410, Conjecture 5),
a foundational bridge between local interior trapped-surface formation (Christodoulou A34) and
physical-spacetime future null infinity (Christodoulou A26) asks why compact weakly future trapped
`2`-surfaces formed during gravitational collapse cannot send causal signals into an asymptotic
exterior region when no conformal completion is assumed:

- **Conformal non-visibility theorems require global conformal completions:** Hawking and Ellis
  (*The Large Scale Structure of Space-Time*, 1973, Proposition 9.2.1) asserted non-visibility of
  closed trapped surfaces from `ℐ^+` in weakly asymptotically simple and empty spacetimes.
  C.-M. Claudel (`arXiv:gr-qc/0005031`, §3 & Figure 4, pp. 7–8) showed that Hawking and Ellis's
  proof fails (and gave a pictorial scenario, leaving the null convergence condition open, where
  every null generator of `∂J^+(S)` focuses or terminates before reaching `ℐ^+` while timelike
  curves from `I^+(S)` reach `ℐ^+`), establishing conformal non-visibility under future asymptotic
  predictability and asymptotic chronological consistency (Theorem 3.2). P. T. Chruściel,
  G. J. Galloway, and D. Solis (`arXiv:0808.3233`, Theorem 6.1, p. 13) proved conformal
  non-visibility of compact *weakly* future trapped submanifolds assuming a regular future conformal
  completion `M̃ = M ∪ ℐ^+` in which `I^-(ℐ^+, M̃) ∪ ℐ^+` is globally hyperbolic together with
  `i^0`-avoidance (compare I. P. Costa e Silva, J. L. Flores, and J. Herrera, `arXiv:1807.00152`,
  Corollary 5.9, for regular ample past-complete `c`-boundary null infinity).
- **Physical-spacetime trapped barriers:** Chruściel, Galloway, and Solis
  ([arXiv:0808.3233](https://arxiv.org/pdf/0808.3233), Proposition 3.3 and Theorem 6.4)
  establish exterior non-visibility using uniform-in-time asymptotic decay to order one,
  full inward-trapped coordinate spheres and global hyperbolicity of the domain of outer
  communications. The hypotheses here are *different*, not claimed to be strictly weaker.
  We assume global hyperbolicity of the physical spacetime, which in particular implies
  global hyperbolicity of any open causally convex domain of outer communications. The
  new exterior conclusion uses an incoming sheet family anchored on a Cauchy surface,
  local angular control and a finite-window quantitative estimate, rather than a theorem
  excluding visibility throughout a full exterior. On an exterior initial-data
  domain of dependence alone, invisibility of a surface inside the complementary
  initial-data domain is immediate from causality; the claim concerns the causal shadow
  past that elementary regime.
- **Horizon area control and null-sheet seams:** Chruściel–Delay–Galloway–Howard
  ([arXiv:gr-qc/0001003](https://arxiv.org/pdf/gr-qc/0001003), Theorem 6.1) compare sections
  of a single horizon, including the Alexandrov divergence and multiplicities on rough
  horizons. Minguzzi ([arXiv:1406.5919](https://arxiv.org/pdf/1406.5919), Theorems 13–14)
  treats finite-perimeter domains in a past horizon. Wall
  ([arXiv:1211.3494](https://arxiv.org/pdf/1211.3494), Theorem 3) concerns generalized
  entropy on a causal horizon. May–Penington–Sorce
  ([arXiv:1912.05649](https://arxiv.org/pdf/1912.05649), Section 3.2, equations 3.19–3.22)
  use an especially close two-stage null-membrane seam estimate with caustics and ridges,
  where the second leg runs backwards on a particular causal horizon. These are substantive
  prior ingredients. The precise statement here is a bulk shadow bound for an arbitrary
  prescribed smooth incoming sheet starting outside the causal future of a weakly future
  trapped source. Its proof independently handles transverse first-entry points on the
  possibly nonsmooth source causal boundary, including the first focal endpoint, and
  shows that a given source-normal ray cannot be counted twice. The second area transport
  proceeds forward on the prescribed sheet and includes the *entire* causal shadow,
  not a comparison between two regular cuts of the same horizon. It also yields the
  quantitative finite-window estimate below.

Working strictly in the **physical** globally hyperbolic four-dimensional spacetime `(M, g)` with
no conformal completion, no affine-completeness assumption on generators of `∂J^+(S)`, and no
regularity assumption on the first-arrival crease or cut locus of `∂J^+(S)`,
`Claim.trappedSurfaceVisibility` combines first-entry interception on a smooth embedded achronal
incoming null sheet `N`, transversality and corner-rounding single-hit uniqueness per normal
generator of `S`, `2 × 2` Jacobi focusing up to first entry (including first-focal endpoints), and
non-expanding forward projection along `N` to establish:

1. **Universal Incoming-Sheet Bulk Causal-Shadow Area Bound (`Area(B_end ∩ J^+(S)) ≤ 2 Area(S)`):**
   For every compact boundaryless smooth embedded spacelike `2`-surface `S ⊂ M` with nonpositive
   future null expansions (`θ_±(S) ≤ 0`) and every smooth embedded achronal future-directed null
   hypersurface sheet `N ⊂ M \ S` whose starting cut `{τ = 0}` lies outside `J^+(S)` and has
   nonpositive initial null expansion (`θ_N|_{B_start} ≤ 0`), the induced `2`-area of the **entire
   bulk causal-future shadow** `B_end ∩ J^+(S)` (including interior points in `I^+(S)`) is at most
   `2 Area(S)` (with `Area(S) < ∞`).
2. **Cauchy-Anchored Quantitative Retardation-Width Deficit and Uniform-Margin Asymptotic Exterior
   Invisibility (`S`-Independent Exterior Family):**
   Given an achronal Cauchy surface `A_cauchy ⊂ M` and an `S`-independent sequence of physical
   exterior double-null strips `[u_{-,n}, u_{+,n}] × [R_n, 2 R_n] × B₂(0, r_ang)` (`R_n → +∞`) with
   **uniform** constants `(r_ang, c_lapse, c_met, C_met, C_shift)` whose outer cuts `{u = u_cut,
   v = 2 R_n}` are covered by `CauchyIncomingNullSheet`s starting on `A_cauchy` and escaping
   compact sets as `n → ∞`, global hyperbolicity automatically forces `(J^-(S) ∪ J^+(S)) ∩ A_cauchy`
   to be compact — deriving both `start_outside` and disjointness from `S` for every compact weakly
   future trapped `2`-surface `S ⊂ M` without assuming anything about `J^+(S)`. Consequently:
   - Eventually in `n`, every causally visible point `χ_n(u_p, R_n, 0) ∈ J^+(S)` satisfies
     `R_n * min (u_{+,n} - u_p) (c₀ R_n) ≤ C₀ Area(S)` with explicit universal constants
     `c₀, C₀ > 0` (pinning any visible signal to within `O(Area(S) / R_n)` of `u_{+,n}` even when
     `u_{+,n}` is finite);
   - For every fixed margin `Δu > 0`, eventually for all large `n`, every `u_p ∈ [u_{-,n}, u_{+,n}]`
     with `Δu ≤ u_{+,n} - u_p` satisfies `χ_n(u_p, R_n, 0) ∉ J^+(S)` — valid on local angular disks
     `B₂(0, r_ang)` without uniform-in-time full-sphere trapped barriers. These margins are in
     the supplied chart parameters; the hypotheses do not prescribe a common physical
     normalization of the retarded coordinate or affine completeness. This does not assert
     weak cosmic censorship.
3. **Connected-Sheet Sharp Attainment of the Factor `2` in 4D Pure Einstein Vacuum (`g.IsVacuum`):**
   A connected globally hyperbolic four-dimensional flat pure-vacuum (`g.IsVacuum`, `Ric(g) = 0`)
   quotient of `ℝ^{1,1} × 𝕋²` by the free isometric involution `(t, x, y, z) ~ (t, -x, y + 1/2, z)`,
   in which the connected compact marginal torus `S = {t = x = 0}` (`θ_±(S) = 0`) has half the
   covering torus area and the two mirror incoming sheets descend to **one connected** compact torus
   sheet (`ConnectedSpace B₀`, `CompactSpace B₀`) on a nonorientable spacetime and with a one-sided spatial source, as
   allowed by the claim. At the fixed initial normal distance 1, the end parameter 3/4 puts the
   entire end cut in the actual causal future J⁺(S), attaining exact equality
   `Area(B_end ∩ J^+(S)) = 2 Area(S) > 0`.
4. **Joint Curved 4D Pure Einstein Vacuum (`g.IsVacuum`, `Riem|_S ≠ 0`) Schwarzschild Witness:**
   A single connected globally hyperbolic four-dimensional pure-vacuum (`g.IsVacuum`) Cartesian
   Kerr–Schild Schwarzschild spacetime (`M = ℝ × (ℝ³ \ {0})`, `2m = 1`) with global spacelike Cauchy
   surface `A_cauchy = {t = (1/2) log r}` simultaneously admitting (i) an `S`-independent
   `CauchyExteriorStripFamily` with `R_n → +∞`, `u_{-,n} → -∞`, `u_{+,n} → +∞` and connected `S²`
   incoming null sheets anchored on `A_cauchy`, and (ii) inside `I^+(A_cauchy)`, a connected compact
   round **strictly** future trapped `2`-sphere `S = {t = 1, r = 1/2}` (`θ_±(S) < 0`) on which the
   Riemann curvature tensor is everywhere nonzero.

## Proof organization

- The universal bound uses the actual first-arrival and normal-generator
  construction (`FirstArrival`), Jacobi focusing (`JacobiFocusing`), the
  area formula (`AreaMeasure`) and first-entry projection (`ShadowAreaBound`).
  `ExteriorCensorship` supplies the quantitative strip-fan estimate;
  `cauchy_exterior_strip_censorship_of_ncc` connects it to the same bound.
- `TwistedFlatAtlas`, `TwistedFlatMetric` and `TwistedFlatCausality` use
  the genuine free discrete glide action on Cartesian spacetime, including
  the Lorentzian metric and curvature, all native causal lifts and compact
  causal diamonds. `TwistedFlatTorus`, `TwistedFlatAreas` and
  `TwistedFlatSheet` prove the embedded compact two-dimensional torus
  geometry, affine null generators, zero source expansion and the exact
  ratio of induced area measures. `TwistedFlatVisibility.sharpness_witness`
  is the precise third clause, including connectedness, achronality, the
  initial cut outside the causal future, and the whole visible final cut.
- `SchwarzschildMetric`, `SchwarzschildVacuum` and `SchwarzschildCauchy`
  establish the native ingoing Schwarzschild spacetime and its global
  Cauchy level. `SchwarzschildSphere`, `SchwarzschildAngularConnection`
  and `SchwarzschildTrappedSphere` verify all tangent and expansion
  conditions for the actual unit-sphere parametrization. The native
  radial field in `SchwarzschildRadialConnection` gives the nonzero
  curvature identity R(K,T)K = -K/r³. `SchwarzschildTortoise`,
  `SchwarzschildStereographic` and `SchwarzschildDoubleNull` compute the
  globally smooth exterior coordinate map and its physical metric;
  the Cauchy-anchored incoming sheets and the uniform strip family are
  assembled by `SchwarzschildIncomingSheet` and `SchwarzschildExteriorFamily`.
  `SchwarzschildCurvedWitness.curved_witness` supplies the fourth clause, including
  an explicit timelike radial join from the global Cauchy section to each point
  of the trapped sphere. `Solution.trappedSurfaceVisibility` proves the single
  four-clause claim.

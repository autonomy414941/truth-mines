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

The main theorem is a sharp two-stage causal-shadow area comparison advancing the
null-congruence representative and seam comparisons of Wall (Theorem 3) and
May–Penington–Sorce (Section 3.2), as well as the geometric non-visibility argument of
Chruściel–Galloway–Solis (Theorems 6.1, 6.4), cited below. The quantitative conclusion
is a chart-relative finite-window estimate under the supplied exterior-family
hypotheses. It is not an unconditional strengthening of the qualitative exterior
theorems, which have different assumptions.

The four-dimensional Einstein vacuum **Weak Cosmic Censorship** program
(D. Christodoulou, *Class. Quantum Grav.* **16** (1999), A23–A35, A26 & A34; J. Luk,
*Proc. ICM* (2018), §4.4, Conjecture 4.8; Y. Shlapentokh-Rothman,
*C. R. Mécanique* **353** (2025), 379–410, Definition 1.2 & Conjecture 5)
provides the broader motivation, but neither formation of trapped surfaces nor
normalized affine completeness of future null infinity is established here.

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
  exclude compact weakly trapped submanifolds contained in their exterior domain, using
  uniform-in-time asymptotic decay to order one, full inward-trapped coordinate spheres
  and global hyperbolicity of the domain of outer communications. Their containment
  conclusion is not a pointwise shadow estimate for an arbitrary source in the spacetime. The hypotheses here are *different*, not claimed to be strictly weaker.
  We assume global hyperbolicity of the physical spacetime, which in particular implies
  global hyperbolicity of any open causally convex domain of outer communications. The
  new exterior conclusion uses an incoming sheet family anchored on a Cauchy surface,
  local angular control and a finite-window quantitative estimate, rather than a theorem
  excluding visibility throughout a full exterior. On an exterior initial-data
  domain of dependence alone, invisibility of a surface inside the complementary
  initial-data domain is immediate from causality; the claim concerns the causal shadow
  past that elementary regime.
- **Holographic trapped-surface non-visibility:** Engelhardt–Folkestad
  ([arXiv:2012.11445](https://arxiv.org/pdf/2012.11445), Introduction and Sections 2–4)
  derive trapped-surface confinement using the HRT prescription, causally propagating
  boundary unitaries, and classical non-evaporation/null-energy hypotheses in a
  holographic setting. The present purely Lorentzian area inequality assumes none of
  those holographic inputs and is not a corresponding event-horizon confinement theorem.
- **Boundary structure, representative area and two null sheets:** Akers–Bousso–Halpern–Remmen
  ([arXiv:1711.06689](https://arxiv.org/pdf/1711.06689), Theorem 1) characterize the future boundary
  of a compact acausal codimension-two source by orthogonal null generators with no earlier
  focal point or crossing. That is an important antecedent of the normal-ray and focal-point
  arguments here. The source in this statement need not be acausal; the proof only uses the
  necessary normal-ray condition for a first arrival, and does not claim a new general
  necessary-and-sufficient characterization. Wall
  ([arXiv:1211.3494](https://arxiv.org/pdf/1211.3494), Theorem 3) bounds the area of an
  extremal surface's null representative on an achronal slice under the null curvature and
  generic conditions, accounting for loss of generators at collisions and caustics. The
  weak non-expansion from the source to its first arrival on the sheet is the corresponding
  first leg here. Chruściel–Delay–Galloway–Howard
  ([arXiv:gr-qc/0001003](https://arxiv.org/pdf/gr-qc/0001003), Theorem 6.1) compare sections
  of a single horizon by spacelike hypersurfaces, including the Alexandrov divergence
  and multiplicities on rough horizons. Minguzzi
  ([arXiv:1406.5919](https://arxiv.org/pdf/1406.5919), Theorems 13–14) treats
  finite-perimeter domains in a past horizon. May–Penington–Sorce
  ([arXiv:1912.05649](https://arxiv.org/pdf/1912.05649), Section 3.2, equations 3.18–3.22)
  use a close two-stage null-membrane seam estimate with caustics and ridges, where the
  second leg runs backwards on a particular causal horizon. Their equation 3.12 already
  gives the area identity for regular generator sections; the direction alone is not a
  novelty claim. Lima–Pasterski–Waddell
  ([arXiv:2509.26264v2](https://arxiv.org/html/2509.26264v2), Section 3.2)
  reverse focusing directions in a null membrane associated with entanglement-wedge
  boundaries on a maximin slice. May–Sorce–Yoshida
  ([arXiv:2210.00018v3](https://arxiv.org/html/2210.00018v3), Section 7)
  correct the claimed higher-dimensional extension of the connected-wedge proof: the
  component-counting argument for boundary-anchored HRRT surfaces fails in higher
  dimensions. This is a limitation of that connected-wedge argument, not a claim that
  smooth focusing identities themselves fail in four dimensions. These are substantive
  prior ingredients, not merely superficially related results.

  The distinction is the bound for the entire shadow on a final spacelike cut of a
  separately prescribed smooth embedded achronal forward incoming null sheet with no
  caustics over its given parameter domain. Its intersection with the source's causal
  boundary need not itself be a regular spacelike section. The proof establishes a
  genuine first-entry covering for every visible generator (including one first entering at
  the final cut), transversality of the source-normal rays to the incoming sheet, and
  single-hit uniqueness even when the source boundary has a crease or its first focal
  endpoint. Sheet projection then proceeds forward, with non-expansion, from that entry
  to the actual end cut. Thus neither bounding one regular horizon section nor applying
  the two-leg estimate in its original backward causal-horizon setting directly gives
  the stated conclusion. The finite-window strip estimate is an application of this
  area comparison, not a new qualitative censorship principle.

| Antecedent | Mathematical comparison | Distinction in the present statement |
| --- | --- | --- |
| Wall, Theorem 3 | One null representative on an achronal slice; generator loss at caustics/collisions | First-entry coverage on a separately prescribed forward incoming sheet and then projection to its end cut; weak nonpositive expansions |
| Akers et al., Theorem 1 | Characterization for compact acausal source using normal rays and earlier conjugate/crossing exclusions | No source acausality assumption; transverse first-entry construction and counting for a second sheet |
| Chruściel–Delay–Galloway–Howard, Theorem 6.1 | Area comparison with Alexandrov divergence and multiplicity on a single horizon between embedded achronal spacelike sections | Source-to-incoming-sheet first-arrival geometry rather than a comparison of sections of a single horizon |
| Minguzzi, Theorems 13–14 | Past-horizon domains with finite perimeter | The forward projection bounds a bulk causal shadow, not only a horizon domain |
| May–Penington–Sorce, Section 3.2 | Two-null-sheet seam and collisions; second leg backwards on a causal horizon | Arbitrary prescribed smooth embedded achronal forward second sheet with nonpositive initial expansion, including first-hit and source-normal multiplicity control |
| Lima–Pasterski–Waddell, Section 3.2 | Reversed focusing in a particular entanglement-wedge null membrane on a maximin slice | Arbitrary prescribed sheet with an irregular first-entry locus and no holographic assumptions |
| Chruściel–Galloway–Solis, Theorems 6.1, 6.4 | Qualitative conformal or full-exterior non-visibility for trapped sources contained in the domain | Chart-relative quantitative finite-window bound for any compact weakly trapped source under a supplied Cauchy-anchored family of incoming sheets; different, not proven weaker, hypotheses |
| Engelhardt–Folkestad, Sections 2–4 | Holographic trapped-surface confinement with HRT and non-evaporation assumptions | Purely geometric bulk area comparison, not a new global event-horizon non-visibility theorem |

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
   bulk causal-future shadow** `B_end ∩ J^+(S)` (including any interior points in `I^+(S)`) is at most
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
     `R_n * min (u_{+,n} - u_p) (c₀ R_n) ≤ C₀ Area(S)` with explicit constants
     `c₀, C₀ > 0` depending only on the strip bounds and uniform in n and S (pinning any visible signal to within `O(Area(S) / R_n)` of `u_{+,n}` even when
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
   `Area(B_end ∩ J^+(S)) = 2 Area(S) > 0`. The example is marginal and one-sided;
   optimality among strictly trapped sources or among two-sided sources with connected
   generator base is not asserted. The elapsed time 3/4 exceeds the remaining normal
   distance 1/4 in the flat covering description, so the final cut is in fact strictly
   timelike reachable in the model. Its complete shadow can have positive area even
   though it does not meet the causal boundary. The formal equality clause only
   requires causal reachability.
4. **Joint Curved 4D Pure Einstein Vacuum (`g.IsVacuum`, `Riem|_S ≠ 0`) Schwarzschild Witness:**
   A single connected globally hyperbolic four-dimensional pure-vacuum (`g.IsVacuum`) Cartesian
   Kerr–Schild Schwarzschild spacetime (`M = ℝ × (ℝ³ \ {0})`, `2m = 1`) with global spacelike Cauchy
   surface `A_cauchy = {t = (1/2) log r}` simultaneously admitting (i) an `S`-independent
   `CauchyExteriorStripFamily` with `R_n → +∞`, `u_{-,n} → -∞`, `u_{+,n} → +∞` and connected `S²`
   incoming null sheets anchored on `A_cauchy`, and (ii) inside `I^+(A_cauchy)`, a connected compact
   round **strictly** future trapped `2`-sphere `S = {t = 1, r = 1/2}` (`θ_±(S) < 0`) on which the
   Riemann curvature tensor is everywhere nonzero. This is a satisfiability witness, not
   a new censorship regime: the sphere at r = 1/2 is already confined by the radial cone.
   The strip-family assumptions are verified in this particular vacuum model; they are not
   derived here for dynamical radiating developments. Divergent endpoints in independently
   parameterized charts do not on their own describe a common physical null infinity.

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

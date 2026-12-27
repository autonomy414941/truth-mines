# Sharp Causal-Shadow Area Bound and Cauchy-Anchored Asymptotic Exterior Invisibility for Weakly Future Trapped Surfaces

## Overview

`TruthMines.Results.TrappedSurfaceVisibility` specifies `Claim.trappedSurfaceVisibility` (with
formal proof modules in progress toward `Solution.lean`), establishing conformal-completion-free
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
- **Physical-spacetime trapped-barrier non-visibility requires uniform-in-time order-one cylinders
  and a globally hyperbolic domain of outer communications:** Without conformal completions,
  Chruściel, Galloway, and Solis (`arXiv:0808.3233`, Proposition 3.3 & Theorem 6.4, pp. 4, 14)
  proved non-visibility of compact weakly future trapped submanifolds in `⟨⟨M_ext⟩⟩ = I^-(M_ext) ∩
  I^+(M_ext)` when `(M, g)` has asymptotic decay **uniform in time `t` to order one** (making full
  closed spheres `{t = const, r = R}` both future and past inward-trapped for all `t`, which fails
  in general for radiating vacuum metrics as noted in their Appendix A, p. 15, and fails whenever
  transverse expansion vanishes as in Remark 3.2(2)) and **presupposes global hyperbolicity of the
  domain of outer communications `⟨⟨M_ext⟩⟩`** (which already breaks whenever a naked singularity is
  visible from `M_ext` or the controlled exterior covers only a bounded retarded-time window or a
  single angular patch). Note also that on an exterior initial-data domain of dependence
  `D^+(Σ \ B_R)` alone (such as D. Shen, `arXiv:2405.00735`, Theorem 3.3, or D. Shen and J. Wan,
  `arXiv:2506.16117`, Proposition 6.4), invisibility of surfaces inside `D^+(B_1)` is immediate by
  Cauchy domain-of-dependence causality; the nontrivial visibility regime lies past the reference
  outgoing cone `C_0^+` where incoming sheets starting on `Σ \ B_{R'}` enter `I^+(B_R)`.
- **Horizon / lightsheet cross-sectional area monotonicity vs. two-stage bulk causal-shadow bounds:**
  Rough-horizon and lightsheet area monotonicity theorems — P. T. Chruściel, E. Delay,
  G. J. Galloway, and R. Howard (*Ann. Henri Poincaré* **2** (2001), 109–178,
  `arXiv:gr-qc/0001003`, Theorem 6.1, pp. 35–36), A. C. Wall (*Class. Quantum Grav.* **31** (2014),
  225007, `arXiv:1211.3494`, Theorem 3, p. 6), and A. May, G. Penington, and J. Sorce (*JHEP*
  **08** (2020) 132, `arXiv:1912.05649`, §3.2, pp. 15–20) — bound the area of a cross-section of
  `∂J^+(S)` itself across generator collisions and caustics (`Area(Σ ∩ ∂J^+(S))`), which can vanish
  even when `Σ ∩ I^+(S)` is large if all generators of `∂J^+(S)` focus and enter `I^+(S)` earlier.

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
     `B₂(0, r_ang)` without global hyperbolicity of `⟨⟨M_ext⟩⟩` or full-sphere trapped barriers.
3. **Connected-Sheet Sharp Attainment of the Factor `2` in 4D Pure Einstein Vacuum (`g.IsVacuum`):**
   A connected globally hyperbolic four-dimensional flat pure-vacuum (`g.IsVacuum`, `Ric(g) = 0`)
   quotient of `ℝ^{1,1} × 𝕋²` by the free isometric involution `(t, x, y, z) ~ (t, -x, y + 1/2, z)`,
   in which the connected compact marginal torus `S = {t = x = 0}` (`θ_±(S) = 0`) has half the
   covering torus area and the two mirror incoming sheets descend to **one connected** compact torus
   sheet (`ConnectedSpace B₀`, `CompactSpace B₀`) achieving exact equality
   `Area(B_end ∩ J^+(S)) = 2 Area(S) > 0`.
4. **Joint Curved 4D Pure Einstein Vacuum (`g.IsVacuum`, `Riem|_S ≠ 0`) Schwarzschild Witness:**
   A single connected globally hyperbolic four-dimensional pure-vacuum (`g.IsVacuum`) Cartesian
   Kerr–Schild Schwarzschild spacetime (`M = ℝ × (ℝ³ \ {0})`, `2m = 1`) with global spacelike Cauchy
   surface `A_cauchy = {t = (1/2) log r}` simultaneously admitting (i) an `S`-independent
   `CauchyExteriorStripFamily` with `R_n → +∞`, `u_{-,n} → -∞`, `u_{+,n} → +∞` and connected `S²`
   incoming null sheets anchored on `A_cauchy`, and (ii) inside `I^+(A_cauchy)`, a connected compact
   round **strictly** future trapped `2`-sphere `S = {t = 1, r = 1/2}` (`θ_±(S) < 0`) on which the
   Riemann curvature tensor is everywhere nonzero.

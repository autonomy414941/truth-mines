# Physical-Spacetime Visibility Area and Exterior Retardation-Width Bounds for Weakly Future Trapped Surfaces

## Overview

`TruthMines.Results.TrappedSurfaceVisibility` specifies and proves `Claim.trappedSurfaceVisibility`,
establishing conformal-completion-free visibility and causal-shadow bounds for compact boundaryless
weakly future trapped `2`-surfaces `S` in smooth four-dimensional globally hyperbolic Lorentzian
spacetimes `(M, g)` satisfying the null convergence condition `Ric(v, v) ≥ 0` for all null `v`
(in particular, all four-dimensional pure Einstein vacuum developments `Ric(g) = 0`).

### External Problem Context and Mathematical Delta

In the four-dimensional Einstein vacuum **Weak Cosmic Censorship** program (D. Christodoulou,
*Class. Quantum Grav.* **16** (1999), A23–A35, A26 & A34; Y. Shlapentokh-Rothman, *C. R. Mécanique*
**353** (2025), 379–410, Conjecture 5; D. Shen and J. Wan, `arXiv:2506.16117`, Theorem 6.1,
Remark 6.2, Proposition 6.4, and Question 6.5), a central global-structure bridge asks why closed
trapped or weakly future trapped `2`-surfaces formed during gravitational collapse cannot send
causal signals into the asymptotic exterior region:

- **Conformal non-visibility theorems require global conformal completions:** Hawking and Ellis
  (*The Large Scale Structure of Space-Time*, 1973, Proposition 9.2.1) asserted non-visibility of
  closed trapped surfaces from `ℐ^+` in weakly asymptotically simple and empty (WASE) spacetimes.
  C.-M. Claudel (`arXiv:gr-qc/0005031`, §2 & Figure 4) showed that Hawking and Ellis's proof and
  statement fail without stronger global causal hypotheses at infinity because every null geodesic
  generator of `∂J^+(S)` can terminate or focus before reaching `ℐ^+` while timelike signals from
  `I^+(S)` bypass an interior singularity to reach `ℐ^+`. Subsequent conformal repairs — Claudel
  (`arXiv:gr-qc/0005031`, Theorem 3.2), Chruściel, Delay, Galloway, and Howard (*Ann. Henri
  Poincaré* **2** (2001), 109–178, `arXiv:gr-qc/0001003`, Theorem 6.1), and Chruściel and Galloway
  (`arXiv:1906.02151`, Theorem 2.3) — assume a smooth future conformal completion
  `M̃ = M ∪ ℐ^+` in which `I^-(ℐ^+) ∪ ℐ^+` is globally hyperbolic (or asymptotically chronologically
  consistent and future asymptotically predictable) together with `i^0`-avoidance.
- **Gap to physical vacuum Cauchy developments:** Nonlinear exterior stability theorems for
  four-dimensional vacuum Cauchy data (Christodoulou–Klainerman 1993; Klainerman–Nicolò 2003;
  Shen `arXiv:2405.00735`, Theorem 3.3; Shen–Wan `arXiv:2506.16117`, Proposition 6.4) construct
  physical double-null exterior regions inside the globally hyperbolic maximal development `(M, g)`
  on `D^+(Σ \ B_R)` without controlling the interior evolution `J^+(Σ ∩ B_R)` (Shen–Wan
  `arXiv:2506.16117`, Question 6.5) and without producing a globally hyperbolic conformal
  completion `I^-(ℐ^+) ∪ ℐ^+`. Likewise, light-sheet non-expansion along a single regular
  congruence before caustics (Flanagan, Marolf, and Wald, *Phys. Rev. D* **62** (2000), 084035,
  `arXiv:hep-th/9908070`) bounds only the cross-sectional area of that congruence itself before
  conjugate/focal points, not the full spacetime causal shadow `Σ_end ∩ J^+(S)` on a separate
  incoming null hypersurface across arbitrary caustics and cut points of `∂J^+(S)`.

Working strictly in the **physical** globally hyperbolic four-dimensional spacetime `(M, g)` with
no conformal completion, no affine-completeness assumption on generators of `∂J^+(S)`, and no
regularity assumption on the first-arrival crease or cut locus of `∂J^+(S)`,
`Claim.trappedSurfaceVisibility` establishes:

1. **Universal Incoming-Sheet Causal-Shadow Area Bound (`Area(Σ_end ∩ J^+(S)) ≤ 2 Area(S)`):**
   For every compact boundaryless smooth embedded spacelike `2`-surface `S ⊂ M` with nonpositive
   future null expansions (`θ_±(S) ≤ 0`) and every smooth embedded achronal future-directed null
   hypersurface sheet `N ⊂ M \ S` whose starting cut `{τ = 0}` is disjoint from `J^+(S)` and has
   nonpositive initial null expansion (`θ_N|_{Σ_start} ≤ 0`), the induced `2`-area of the entire
   causal-future shadow `Σ_end ∩ J^+(S)` is at most `2 Area(S)` (and `Area(S) < ∞`).
2. **Quantitative Double-Null Exterior Retardation-Width Deficit and Conformal-Completion-Free
   Exterior Invisibility:**
   On any physical exterior double-null strip `[u_-, u_+] × [R, 2R] × B₂(0, r_ang)` with
   `Ω ≥ c_lapse > 0`, `c_met R² I₂ ≤ γ ≤ C_met R² I₂`, `‖b‖ ≤ C_shift / R`, and outer incoming
   cuts `{u = u_cut, v = 2R}` covered by achronal incoming null sheets starting outside `J^+(S)`
   with nonpositive initial expansion, every point `χ(u_p, R, 0) ∈ J^+(S)` satisfies
   `R * min (u_+ - u_p) (c₀ R) ≤ C₀ Area(S)` with explicit universal constants `c₀, C₀ > 0`.
   Whenever `u_+ - u_p > 0` and `R > max(√(C₀ Area(S) / c₀), C₀ Area(S) / (u_+ - u_p))`,
   `χ(u_p, R, 0) ∉ J^+(S)` — excluding causal signals from `S` at every fixed retarded time `u_p`
   at large radius whenever exterior incoming sheets extend past `u_p` inside `(M, g)`.
3. **Sharp Attainment of the Factor `2` in 4D Pure Einstein Vacuum (`Ric(g) = 0`):**
   Explicit globally hyperbolic four-dimensional pure-vacuum (`Ric(g) = 0`) witness with a
   connected compact weakly future trapped `2`-surface `S` (`0 < Area(S) < ∞`) and a smooth
   embedded globally achronal incoming null sheet `N` achieving exact equality
   `Area(Σ_end ∩ J^+(S)) = 2 Area(S)`.
4. **Curved (`Riem(g) ≠ 0`) 4D Pure Einstein Vacuum (`Ric(g) = 0`) Strictly Future-Trapped Witness:**
   Explicit non-flat globally hyperbolic four-dimensional pure-vacuum (`Ric(g) = 0`,
   `curvatureTensor ≠ 0`) Kasner spacetime witness containing a connected compact **strictly**
   future trapped `2`-surface `S` (`θ(x, ν) < 0` for all future null normals `ν`) and a strictly
   contracting (`θ_N < 0`) globally achronal incoming null sheet `N` with strictly positive causal
   shadow area `0 < Area(Σ_end ∩ J^+(S))`.

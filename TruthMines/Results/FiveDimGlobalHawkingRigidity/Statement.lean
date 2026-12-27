/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import TruthMines.Core.Geometry.Lorentzian.CoordinatePullback

/-!
# Global Smooth (`C^∞`) 5D Hawking Rigidity Across Ergoregions & Topology Transitions

Formal specification on `ℝ⁵` (`Vec5 := EuclideanSpace ℝ (Fin 5)`) of global smooth (`C^∞`,
non-analytic) 5-dimensional Hawking symmetry extension across ergoregions, Morse index-`≥ 2`
`S¹ × S² → S³` black-ring topology transitions, and codimension-`≥ 2` spatial rotation axes,
unconditional closed `2π`-periodic `U(1)` Killing extraction on asymptotically flat 5D pure-vacuum
(`Ric(g) = 0`, `Λ = 0`) stationary black-hole exteriors with `ℝ⁴`-embedded compact smooth 3D
horizon cross-sections (`S³`, `S¹ × S²`, or multi-component combinations), explicit verification of
`T`-conditional strict pseudoconvexity `(PC)` across all 5D Myers–Perry black holes, all balanced
singly-spinning Emparan–Reall black rings, and super-threshold unpinched doubly-spinning
Pomeransky–Sen'kov black rings (together with formal Cartesian `ℝ⁴` exterior + exhaustion
realizations for both `S³` and `S¹ × S²` horizons), and the sharp `B_T` near-horizon dichotomy and
near-extremal helical zero-energy photon-trapping obstruction on doubly-spinning
Pomeransky–Sen'kov black rings:

* **External Problem & Prior-Art Delta**:
  - **S. Hollands, A. Ishibashi, and R. M. Wald** (*Commun. Math. Phys.* **271** (2007), 699–722,
    `arXiv:gr-qc/0605106`) proved higher-dimensional (`D ≥ 4`) black-hole rotational rigidity
    producing at least one closed `2π`-periodic `U(1)` Killing field under **real analyticity
    (`C^ω`)** and **non-degenerate bifurcate (`κ > 0`)** horizons; **S. Hollands and A. Ishibashi**
    (*Commun. Math. Phys.* **291** (2009), 443–471, `arXiv:0809.2659`, Theorem 2) extended this to
    global **real-analytic (`C^ω`)** degenerate (`κ = 0`) exteriors (treating `N = 1` automatically
    and requiring an `N ≥ 2` Diophantine condition).
  - **A. D. Ionescu and S. Klainerman** (*Invent. Math.* **175** (2009) / *J. Amer. Math. Soc.*
    **27** (2014), `arXiv:1108.3575`, Theorem 1.2; *Ann. of Math.* **182** (2015),
    `arXiv:1501.01587`, Defs. 2.1–2.2 & Theorem 2.4) established smooth local Killing extension in
    arbitrary dimension across regular (`dh ≠ 0`) boundaries under full or `T`-conditional
    pseudoconvexity, and **R. Beig and P. T. Chruściel** (*J. Math. Phys.* **37** (1996), 1939,
    `arXiv:gr-qc/9610034`) analyzed 4D stationary asymptotic Killing vectors. Those regular-level
    local extension theorems require `dh ≠ 0` and do not cross **Morse critical levels** (`dh = 0`,
    required for `S¹ × S² → S³` topology transitions), remove **codimension-`≥ 2` spatial axes**
    via Killing-transport holonomy, extract global `2π`-periodic `U(1)` / `ℝ × U(1)²` tori via 5D
    `O(r⁻²)` positive-mass screw elimination in `SO(4)`, or verify global `(PC)` and its sharp
    breakdown across 5D Myers–Perry and black-ring exteriors.
  - **A. F. Radu** (`arXiv:2609.23872v3`, Dec 2026), **Y. Huang, J. Li, J. Li, and X.-P. Zhu**
    (`arXiv:2611.16853v1`, Nov 2026), and **S. Alexakis** (`arXiv:2612.32747v1`, Dec 2026) treat
    exclusively **4D (`3 + 1`) non-degenerate bifurcate (`κ > 0`)** exteriors, while **Y. Zhou**
    (`arXiv:2611.11495v2`, Dec 2026) requires `Λ > 0` and pre-assumes `K` is Killing on the collar.
    In 5D (`4 + 1`), `T`-only twist is a non-exact 2-form on `H₂(D; ℤ) ≅ ℤ` ring exteriors, and
    `1 + 2`-dimensional toroidal null cones over the 2D orbit space admit constant-`(y_*, x_*)`
    helical zero-energy trapped null geodesics in a narrow near-extremal unpinched window
    `2 √ν < λ < λ_PC^*(ν) < 1 - ν` on balanced doubly-spinning Pomeransky–Sen'kov black rings
    (`arXiv:hep-th/0612005`, regularized across ergosurfaces following **P. T. Chruściel,
    J. Cortier, and A. García-Parrado**, `arXiv:0911.0802`, §3.2 eq. (3.4)). Using the separated
    zero-energy equations of **M. Durkee** (`arXiv:0812.0235`, §3.3.2 & eqs. (14)–(16)), double-root
    equilibria explain why coarser parameter samples in Durkee (`arXiv:0812.0235`) and **S. Grunau,
    V. Kagramanova, and J. Kunz** (`arXiv:1212.0416`, §3 & Table 1) missed the `< 0.4%` unpinched
    helical trapping window while `h = y` satisfies global `(PC)` above `λ_PC^*(ν)` (`Claim 3` &
    `Claim 4`).

* **Four Headline Claims**:
  1. `Claim.unconditional_closed_u1_extraction_five_dim` (**Theorem D**): on any smooth (`C^∞`) 5D
     pure-vacuum (`Ric(g) = 0`) stationary asymptotically flat black-hole exterior (`μ > 0`),
     **every** smooth global Killing field `Z ∉ ℝ T` tangent to `H⁺` and commuting with `T`
     unconditionally yields a smooth effective **`2π`-periodic closed-orbit `U(1)` Killing flow
     `(Z_rot, Φ_rot)`** preserving `D` and `H⁺` and commuting with `T` and `Z`, together with the
     automatic `Z = c • T + ω₁ • Z_rot` versus `ℝ × U(1)²` full biaxiality dichotomy.
  2. `Claim.global_morse_pseudoconvex_hawking_extension_five_dim` (**Theorems B + D**): under a
     Morse `T`-conditionally strictly pseudoconvex exhaustion `h_spatial` on `Q \ A_axis`
     (allowing non-degenerate critical points of **Morse index `≥ 2`** and embedded spatial
     submanifolds `A_axis` of **codimension `≥ 2`**), any local horizon-collar Killing symmetry
     `Z_col ∉ ℝ T` (`[T, Z_col] = 0`, tangent to `H⁺`, from either `κ > 0` or `κ = 0` collar
     rigidity) extends **uniquely** across `D ∪ H⁺` and unconditionally extracts `(Z_rot, Φ_rot)`
     together with the explicit `Z = c • T + ω₁ • Z_rot` / `ℝ × U(1)²` biaxiality dichotomy.
  3. `Claim.unconditional_pseudoconvexity_myers_perry_and_emparan_reall_five_dim`: **all** 5D
     Myers–Perry black-hole exteriors (subextremal and extremal, `h = r`), **all** balanced
     singly-spinning Emparan–Reall black-ring exteriors (`0 < ν < 1`, `h = y`, smooth across the
     ergosurface), and super-threshold unpinched bifurcate balanced doubly-spinning
     Pomeransky–Sen'kov black-ring exteriors (`2 √ν < λ < 1 - ν`, `h = y`, smooth across the
     ergosurface) satisfy `SatisfiesEinsteinVacuum5` and global `(PC)`, and `Claim 2`'s full
     Cartesian `ℝ⁴` exterior + collar Killing + Morse `(PC)` exhaustion bundle is jointly realized
     for both **`S³`** (`A_axis = ∅`) and **`S¹ × S²`** (`A_axis` nonempty codimension-`2` axis)
     horizon cross-sections.
  4. `Claim.degenerate_bt_dichotomy_and_pomeransky_senkov_trapping_obstruction_five_dim`
     (**Proposition C & Theorem F**):
     (i) closed-form near-horizon twist dichotomy with certified positive lapse curvature and
     angular-velocity norm across **all** extremal 5D Myers–Perry horizons
     (`B(θ) = 1 + a b / σ² > 1`, `B_T(θ) = 1 - a b / (σ σ') ≤ ((a - b) / (a + b))² < 1`, attained
     at `θ = π / 4`) versus **all** extremal balanced Pomeransky–Sen'kov black rings
     (`B_T(x) = 4 A (A + E) / ((A + 2 E)(3 A + 2 E)) ≤ 4 / 3` for all `x ∈ (-1, 1)`, attaining
     `B(-√ν) = 4` and `B_T(-√ν) = 4 / 3 > 1` at `x = -√ν`);
     (ii) smooth subextremal unpinched bifurcate (`κ > 0`, `2 √ν < λ < 1 - ν`) balanced
     Pomeransky–Sen'kov black rings realize exact 5D pure vacuum (`Ric(g) = 0`) together with an
     interior helical constant-`(y_*, x_*)` zero-energy trapped-photon torus that obstructs
     **every** above-seed `(t, φ, ψ)`-periodic `T`-conditionally strictly pseudoconvex function
     `h` on `belt \ A_sub` whose sublevel `{h < c₀}` lies in a horizon collar `{y < y_col}` below
     `y_*`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimGlobalHawkingRigidity

/-! ### 1. Ambient 5D and 4D Euclidean coordinate spaces -/

/-- Five-dimensional spacetime coordinate space `ℝ⁵`. -/
abbrev Vec5 : Type := EuclideanSpace ℝ (Fin 5)

/-- Four-dimensional spatial quotient coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁵`. -/
def basisVec5 (μ : Fin 5) : Vec5 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Standard `i`-th coordinate basis vector `e_i` in `ℝ⁴`. -/
def basisVec4 (i : Fin 4) : Vec4 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Continuous linear projection `π_μ : ℝ⁵ →L[ℝ] ℝ`. -/
def proj5CLM (μ : Fin 5) : Vec5 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) μ

/-- Explicit constructor `(x₀, x₁, x₂, x₃, x₄) ∈ ℝ⁵`. -/
def mkVec5 (x₀ x₁ x₂ x₃ x₄ : ℝ) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![x₀, x₁, x₂, x₃, x₄]

/-- Explicit constructor `(X₀, X₁, X₂, X₃) ∈ ℝ⁴`. -/
def mkVec4 (X₀ X₁ X₂ X₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![X₀, X₁, X₂, X₃]

/-- Spatial projection `(t, X₀, X₁, X₂, X₃) ↦ (X₀, X₁, X₂, X₃) ∈ ℝ⁴`. -/
def proj4 (x : Vec5) : Vec4 :=
  mkVec4 (x 1) (x 2) (x 3) (x 4)

/-- Spacetime lift `(t, X) ↦ (t, X₀, X₁, X₂, X₃) ∈ ℝ⁵`. -/
def embed4_5 (t : ℝ) (X : Vec4) : Vec5 :=
  mkVec5 t (X 0) (X 1) (X 2) (X 3)

/-- Stationary spacetime cylinder `ℝ_t × W ⊆ ℝ⁵` over `W ⊆ ℝ⁴`. -/
def stationaryCylinder5 (W : Set Vec4) : Set Vec5 :=
  {x : Vec5 | proj4 x ∈ W}

/-- Canonical stationary Killing vector field `T(x) = ∂_t = e₀` on `ℝ⁵`. -/
def timeKillingGen5 (_x : Vec5) : Vec5 :=
  basisVec5 0

/-- Canonical stationary time-translation flow `ΦT_s(x) = x + s • e₀` on `ℝ⁵`. -/
def timeKillingFlow5 (s : ℝ) (x : Vec5) : Vec5 :=
  x + s • basisVec5 0

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁵` via `Coordinate.partialAlong`. -/
def pderiv5 (μ : Fin 5) (f : Vec5 → ℝ) (x : Vec5) : ℝ :=
  Coordinate.partialAlong basisVec5 μ f x

/-- `i`-th coordinate partial derivative `∂_i f (X)` on `ℝ⁴` via `Coordinate.partialAlong`. -/
def pderiv4 (i : Fin 4) (f : Vec4 → ℝ) (X : Vec4) : ℝ :=
  Coordinate.partialAlong basisVec4 i f X

/-- Covariant `(0, 2)` tensor field on `ℝ⁵` represented by its `5 × 5` matrix components. -/
abbrev Sym2Field5 : Type := Vec5 → Matrix (Fin 5) (Fin 5) ℝ

/-- Smooth vector field on `ℝ⁵`. -/
abbrev VecField5 : Type := Vec5 → Vec5

/-- Bilinear form `u^μ M_{μν} v^ν` associated to a `5 × 5` matrix `M` on `ℝ⁵`. -/
def bilinForm5 (M : Matrix (Fin 5) (Fin 5) ℝ) (u v : Vec5) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5, M μ ν * u μ * v ν

/-- Quadratic form `v^μ M_{μν} v^ν` associated to a `5 × 5` matrix `M` on `ℝ⁵`. -/
def quadForm5 (M : Matrix (Fin 5) (Fin 5) ℝ) (v : Vec5) : ℝ :=
  bilinForm5 M v v

/-! ### 2. 5D Lorentzian Einstein vacuum equations, covariant Hessian, and periodic `U(1)` flows -/

/-- Exact 5D Lorentzian metric condition of signature `(-, +, +, +, +) = (1, 4)`. -/
structure IsLorentzianMatrix5 (M : Matrix (Fin 5) (Fin 5) ℝ) : Prop where
  isSymm : M.IsSymm
  det_neg : M.det < 0
  timelike_exists : ∃ t : Vec5, quadForm5 M t < 0
  spacelike4_exists : ∃ e : Fin 4 → Vec5,
    ∀ c : Fin 4 → ℝ, (∃ i : Fin 4, c i ≠ 0) →
      0 < quadForm5 M (∑ i : Fin 4, c i • e i)

/-- Pointwise 5D Lorentzian metric of signature `(-, +, +, +, +)` on `Ω ⊆ ℝ⁵`. -/
def IsLorentzianMetric5 (g : Sym2Field5) (Ω : Set Vec5) : Prop :=
  ∀ x ∈ Ω, IsLorentzianMatrix5 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of a 5D metric `g`. -/
def christoffel5 (g : Sym2Field5) (x : Vec5) (σ μ ν : Fin 5) : ℝ :=
  Coordinate.christoffel pderiv5 g x σ μ ν

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of a 5D metric `g`. -/
def riemann5 (g : Sym2Field5) (x : Vec5) (σ ρ μ ν : Fin 5) : ℝ :=
  Coordinate.riemann pderiv5 (christoffel5 g) x σ ρ μ ν

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of a 5D metric `g`. -/
def ricci5 (g : Sym2Field5) (x : Vec5) (μ ν : Fin 5) : ℝ :=
  Coordinate.ricci (riemann5 g) x μ ν

/-- Exact `C^∞` 5D pure-vacuum (`Λ = 0`) Einstein equations `Ric(g) = 0` on an open domain
`Ω ⊆ ℝ⁵`. -/
structure SatisfiesEinsteinVacuum5 (g : Sym2Field5) (Ω : Set Vec5) : Prop where
  isOpen_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric5 g Ω
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 5, ricci5 g x μ ν = 0

/-- Lorentzian covariant Hessian `(∇²h)_x(u, v) = u^μ v^ν (∂_μ ∂_ν h(x) - Γ^σ_{μν}(x) ∂_σ h(x))`
of a scalar function `h : Vec5 → ℝ` with respect to `g`. -/
def covHessian5 (g : Sym2Field5) (h : Vec5 → ℝ) (x u v : Vec5) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5,
    u μ * v ν *
      (pderiv5 μ (pderiv5 ν h) x - ∑ σ : Fin 5, christoffel5 g x σ μ ν * pderiv5 σ h x)

/-- Lorentzian squared gradient norm `|∇f|_g²(x) = g^{μν}(x) ∂_μ f(x) ∂_ν f(x)`. -/
def gradNormSq5 (g : Sym2Field5) (f : Vec5 → ℝ) (x : Vec5) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5, (g x)⁻¹ μ ν * pderiv5 μ f x * pderiv5 ν f x

/-- Lie bracket `[X, Y](x)` of two vector fields on `ℝ⁵`. -/
def lieBracket5 (X Y : VecField5) (x : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun σ =>
    ∑ μ : Fin 5,
      (X x μ * pderiv5 μ (fun z => Y z σ) x - Y x μ * pderiv5 μ (fun z => X z σ) x)

/-- Metric Lie derivative `(ℒ_K g)_{μν}(x)`. -/
def lieDerivMetric5 (K : VecField5) (g : Sym2Field5) (x : Vec5) (μ ν : Fin 5) : ℝ :=
  (∑ σ : Fin 5, K x σ * pderiv5 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 5, g x σ ν * pderiv5 μ (fun z => K z σ) x) +
  (∑ σ : Fin 5, g x μ σ * pderiv5 ν (fun z => K z σ) x)

/-- `K` is a Killing vector field of `g` on `Ω` (`ℒ_K g = 0`). -/
def IsKillingField5 (K : VecField5) (g : Sym2Field5) (Ω : Set Vec5) : Prop :=
  ∀ x ∈ Ω, ∀ μ ν : Fin 5, lieDerivMetric5 K g x μ ν = 0

/-- `5 × 5` Jacobian matrix `J_{m, a}(x) = ∂_a Φ^m(x)`. -/
def jacobianMat5 (Φ : Vec5 → Vec5) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Coordinate.jacobian basisVec5 proj5CLM Φ x

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J(x)ᵀ T(Φ(x)) J(x)`. -/
def pullbackSym2_5 (Φ : Vec5 → Vec5) (T : Sym2Field5) : Sym2Field5 :=
  fun x => (jacobianMat5 Φ x).transpose * T (Φ x) * jacobianMat5 Φ x

/-- `5D` Minkowski background matrix `η = diag(-1, +1, +1, +1, +1)`. -/
def minkowskiMat5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1, 1]

/-- Smooth effective `2π`-periodic `U(1)` Killing flow `(ΦZ, Z)` on an open `T`-invariant domain
`V_ext ⊆ ℝ⁵` preserving both the exterior `E_dom ⊆ V_ext` and horizon `H_set ⊆ V_ext`, commuting
with `(timeKillingFlow5, timeKillingGen5)`, and acting effectively with minimal period `2π` on
`E_dom`. -/
structure IsEffectiveExteriorPeriodicKillingFlow5
    (g : Sym2Field5) (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5)
    (V_ext E_dom H_set : Set Vec5) : Prop where
  isOpen_domain : IsOpen V_ext
  exterior_subset : E_dom ⊆ V_ext
  horizon_subset : H_set ⊆ V_ext
  time_invariant : ∀ s : ℝ, MapsTo (timeKillingFlow5 s) V_ext V_ext
  smooth_Z : ContDiffOn ℝ (⊤ : ℕ∞) Z V_ext
  killing_Z : IsKillingField5 Z g V_ext
  smooth_flow_Z : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ V_ext)
  flow_mapsTo_domain : ∀ θ : ℝ, MapsTo (ΦZ θ) V_ext V_ext
  flow_mapsTo_exterior : ∀ θ : ℝ, MapsTo (ΦZ θ) E_dom E_dom
  flow_mapsTo_horizon : ∀ θ : ℝ, MapsTo (ΦZ θ) H_set H_set
  flow_zero : ∀ x ∈ V_ext, ΦZ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ V_ext, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x)
  flow_period_two_pi : ∀ x ∈ V_ext, ΦZ (2 * Real.pi) x = x
  flow_effective_on_exterior :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ E_dom, ΦZ θ x ≠ x
  flow_isometry : ∀ θ : ℝ, ∀ x ∈ V_ext, pullbackSym2_5 (ΦZ θ) g x = g x
  flow_generator : ∀ x ∈ V_ext, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0
  commutes_with_T : ∀ x ∈ V_ext, lieBracket5 timeKillingGen5 Z x = 0
  flows_commute_with_T : ∀ s θ : ℝ, ∀ x ∈ V_ext,
    timeKillingFlow5 s (ΦZ θ x) = ΦZ θ (timeKillingFlow5 s x)

/-! ### 3. 5D Asymptotically Flat Stationary Exteriors & Morse `T`-Conditional Pseudoconvexity -/

/-- Outer spatial end `{y ∈ ℝ⁴ | R_end < ‖y‖}` in `ℝ⁴`. -/
def outerSpatialEnd4 (R_end : ℝ) : Set Vec4 :=
  {y : Vec4 | R_end < ‖y‖}

/-- Exact 5D Tangherlini (`O₂(r⁻²)`, `O₁(r⁻³)`) asymptotically flat stationary outer end with
positive 5D ADM mass parameter `μ > 0`:
`Φ_end(t, y) = embed4_5 (t + τ_end y) (ψ_end y)` maps `ℝ_t × {‖y‖ > R_end}` diffeomorphically
onto `ℝ_t × U_end ⊆ ℝ_t × Q`, and `g_end = pullbackSym2_5 Φ_end g` satisfies
* `g_end(t, y) = η + O₂(‖y‖⁻²)` (`|g_end_{μν} - η_{μν}| ≤ C ‖y‖⁻²`,
  `|∂_i g_end_{μν}| ≤ C ‖y‖⁻³`, `|∂_i ∂_j g_end_{μν}| ≤ C ‖y‖⁻⁴`),
* `g_end_{00}(t, y) = -1 + μ / ‖y‖² + O₁(‖y‖⁻³)`, and
* `g_end_{0, i+1}(t, y) = O₁(‖y‖⁻³)`. -/
structure IsFiveDimAsymptoticallyFlatEnd5
    (g : Sym2Field5) (Q : Set Vec4) (μ : ℝ) : Prop where
  hμ_pos : 0 < μ
  exists_end_chart :
    ∃ (R_end C_end : ℝ) (U_end : Set Vec4) (τ_end : Vec4 → ℝ) (ψ_end ψ_inv : Vec4 → Vec4),
      0 < R_end ∧
      0 < C_end ∧
      IsOpen U_end ∧
      U_end ⊆ Q ∧
      ContDiffOn ℝ (⊤ : ℕ∞) τ_end (outerSpatialEnd4 R_end) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ_end (outerSpatialEnd4 R_end) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ_inv U_end ∧
      MapsTo ψ_end (outerSpatialEnd4 R_end) U_end ∧
      MapsTo ψ_inv U_end (outerSpatialEnd4 R_end) ∧
      (∀ y ∈ outerSpatialEnd4 R_end, ψ_inv (ψ_end y) = y) ∧
      (∀ q ∈ U_end, ψ_end (ψ_inv q) = q) ∧
      (∃ K_core : Set Vec4, IsCompact K_core ∧ K_core ⊆ closure Q ∧
        Q ⊆ K_core ∪ U_end) ∧
      (let Φ_end : Vec5 → Vec5 := fun z =>
         embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z))
       let g_end : Sym2Field5 := pullbackSym2_5 Φ_end g
       ∀ y ∈ outerSpatialEnd4 R_end,
         let r := ‖y‖
         let z := embed4_5 0 y
         (|g_end z 0 0 - (-1 + μ / r ^ 2)| ≤ C_end / r ^ 3) ∧
         (∀ i : Fin 4,
           |pderiv5 i.succ (fun w => g_end w 0 0 - (-1 + μ / ‖proj4 w‖ ^ 2)) z| ≤ C_end / r ^ 4) ∧
         (∀ i : Fin 4, |g_end z 0 i.succ| ≤ C_end / r ^ 3 ∧
           ∀ j : Fin 4, |pderiv5 j.succ (fun w => g_end w 0 i.succ) z| ≤ C_end / r ^ 4) ∧
         (∀ μ_idx ν_idx : Fin 5,
           |g_end z μ_idx ν_idx - minkowskiMat5 μ_idx ν_idx| ≤ C_end / r ^ 2 ∧
           (∀ i : Fin 4,
             |pderiv5 i.succ (fun w => g_end w μ_idx ν_idx) z| ≤ C_end / r ^ 3) ∧
           (∀ i j : Fin 4,
             |pderiv5 i.succ (pderiv5 j.succ (fun w => g_end w μ_idx ν_idx)) z| ≤ C_end / r ^ 4)))

/-- Smooth (`C^∞`) 5D pure-vacuum (`Ric(g) = 0`) stationary asymptotically flat black-hole
exterior `D = ℝ_t × Q` with compact smooth `ℝ⁴`-embedded 3-dimensional null horizon boundary
section `horizonSection3 = frontier Q ∩ W_dom` (`H⁺ = ℝ_t × horizonSection3`, encompassing `S³`,
`S¹ × S²`, or multi-component compact embedded cross-sections in `ℝ⁴`), global temporal function
`ϑ` (`∂_t ϑ = 1`, `|∇ϑ|_g² < 0`), and positive 5D ADM mass parameter `μ > 0`. -/
structure FiveDimAsymptoticallyFlatStationaryExterior5 where
  W_dom : Set Vec4
  Q : Set Vec4
  horizonSection3 : Set Vec4
  r_H_def : Vec4 → ℝ
  g : Sym2Field5
  ϑ : Vec5 → ℝ
  μ : ℝ
  isOpen_W : IsOpen W_dom
  isOpen_Q : IsOpen Q
  isConnected_Q : IsConnected Q
  closure_Q_subset_W : closure Q ⊆ W_dom
  isCompact_horizon : IsCompact horizonSection3
  nonempty_horizon : horizonSection3.Nonempty
  horizon_subset_W : horizonSection3 ⊆ W_dom
  frontier_Q_eq : frontier Q ∩ W_dom = horizonSection3
  smooth_r_H : ContDiffOn ℝ (⊤ : ℕ∞) r_H_def W_dom
  Q_pos_r_H : ∀ q ∈ Q, 0 < r_H_def q
  horizon_zero_r_H : horizonSection3 = {q ∈ W_dom | r_H_def q = 0}
  horizon_reg_r_H : ∀ q ∈ horizonSection3, ∃ i : Fin 4, pderiv4 i r_H_def q ≠ 0
  horizon_null : ∀ x ∈ stationaryCylinder5 horizonSection3,
    gradNormSq5 g (fun z => r_H_def (proj4 z)) x = 0
  vacuum : SatisfiesEinsteinVacuum5 g (stationaryCylinder5 W_dom)
  killing_T : IsKillingField5 timeKillingGen5 g (stationaryCylinder5 W_dom)
  T_nonvanishing : ∀ x ∈ stationaryCylinder5 (Q ∪ horizonSection3),
    ∃ ν : Fin 5, g x 0 ν ≠ 0
  smooth_ϑ : ContDiffOn ℝ (⊤ : ℕ∞) ϑ (stationaryCylinder5 W_dom)
  temporal_ϑ : ∀ x ∈ stationaryCylinder5 (Q ∪ horizonSection3),
    pderiv5 0 ϑ x = 1 ∧ gradNormSq5 g ϑ x < 0
  asymptotically_flat : IsFiveDimAsymptoticallyFlatEnd5 g Q μ

/-- Vector field `Z` is tangent to the smooth horizon hypersurface `H⁺ = ℝ_t × horizonSection3`
cut out by `r_H_def ∘ proj4 = 0`. -/
def IsTangentToHorizon5 (r_H_def : Vec4 → ℝ) (horizonSection3 : Set Vec4) (Z : VecField5) : Prop :=
  ∀ x ∈ stationaryCylinder5 horizonSection3,
    ∑ i : Fin 4, Z x i.succ * pderiv4 i r_H_def (proj4 x) = 0

/-- `T`-conditional strict pseudoconvexity `(PC)` of `h : Vec5 → ℝ` on `Ω ⊆ ℝ⁵`:
at every `x ∈ Ω` and for every nonzero `T`-orthogonal (`g_x(T, V) = 0`, zero-energy) null vector
`V ∈ ℝ⁵` (`g_x(V, V) = 0`) tangent to the level set of `h` (`dh_x(V) = 0`),
`(∇²h)_x(V, V) < 0`. Outside the ergoregion (`{g(T, T) < 0}`), no nonzero `T`-orthogonal null
vector exists, so `(PC)` holds vacuously there. -/
def IsTConditionallyStrictlyPseudoconvexOn5
    (g : Sym2Field5) (h : Vec5 → ℝ) (Ω : Set Vec5) : Prop :=
  ∀ x ∈ Ω, ∀ V : Vec5,
    V ≠ 0 →
    quadForm5 (g x) V = 0 →
    bilinForm5 (g x) (timeKillingGen5 x) V = 0 →
    (∑ μ : Fin 5, V μ * pderiv5 μ h x = 0) →
      covHessian5 g h x V V < 0

/-- `A_axis ⊆ Q` is a closed embedded smooth submanifold of `Q ⊆ ℝ⁴` of codimension `≥ 2`
(locally cut out on an open neighborhood `U_q ⊆ Q` by two smooth defining functions
`f₁, f₂ : Vec4 → ℝ` with linearly independent gradients across `U_q`, or empty). -/
def IsCodimAtLeastTwoSubmanifoldSet4 (Q A_axis : Set Vec4) : Prop :=
  IsClosed (Subtype.val ⁻¹' A_axis : Set Q) ∧
  A_axis ⊆ Q ∧
  ∀ q ∈ A_axis, ∃ (U_q : Set Vec4) (f₁ f₂ : Vec4 → ℝ),
    IsOpen U_q ∧ q ∈ U_q ∧ U_q ⊆ Q ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f₁ U_q ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f₂ U_q ∧
    A_axis ∩ U_q = {w ∈ U_q | f₁ w = 0 ∧ f₂ w = 0} ∧
    (∀ w ∈ U_q, ∀ a₁ a₂ : ℝ,
      (∀ i : Fin 4, a₁ * pderiv4 i f₁ w + a₂ * pderiv4 i f₂ w = 0) → a₁ = 0 ∧ a₂ = 0)

/-- Non-degenerate spatial critical point of **Morse index `≥ 2`** of `h_spatial : Vec4 → ℝ` at
`q ∈ ℝ⁴`: `∇h_spatial(q) = 0`, the `4 × 4` Euclidean Hessian matrix `∂_i ∂_j h_spatial(q)` is
nonsingular (`det ≠ 0`), and `∂_i ∂_j h_spatial(q)` is strictly negative-definite on a
`2`-dimensional subspace `span{u₁, u₂} ⊂ ℝ⁴`. -/
def HasMorseIndexAtLeastTwoAt4 (h_spatial : Vec4 → ℝ) (q : Vec4) : Prop :=
  let HMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j => pderiv4 i (pderiv4 j h_spatial) q
  HMat.det ≠ 0 ∧
  ∃ u₁ u₂ : Vec4,
    (∀ c₁ c₂ : ℝ, c₁ • u₁ + c₂ • u₂ = 0 → c₁ = 0 ∧ c₂ = 0) ∧
    (∀ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      let w := c₁ • u₁ + c₂ • u₂
      ∑ i : Fin 4, ∑ j : Fin 4, HMat i j * w i * w j < 0)

/-- Morse `T`-conditionally strictly pseudoconvex exhaustion `h_spatial` on `D_ext.Q \ A_axis`
sweeping out `D_ext.Q \ A_axis` from inside the horizon collar `W_col` with compact sublevel sets
`D_ext.horizonSection3 ∪ {q ∈ D_ext.Q \ A_axis | h_spatial q ≤ c}`, non-degenerate critical
points of Morse index `≥ 2`, and `T`-conditional strict pseudoconvexity `(PC)` across
`{c₀ ≤ h_spatial}`. -/
structure IsMorseTConditionallyPseudoconvexExhaustion5
    (D_ext : FiveDimAsymptoticallyFlatStationaryExterior5)
    (W_col A_axis : Set Vec4) (h_spatial : Vec4 → ℝ) (c₀ : ℝ) : Prop where
  codim_two_axis : IsCodimAtLeastTwoSubmanifoldSet4 D_ext.Q A_axis
  smooth_h : ContDiffOn ℝ (⊤ : ℕ∞) h_spatial (D_ext.Q \ A_axis)
  collar_seed_nonempty : ({q ∈ D_ext.Q \ A_axis | h_spatial q < c₀}).Nonempty
  collar_seed_subset : {q ∈ D_ext.Q \ A_axis | h_spatial q < c₀} ⊆ W_col
  horizon_seed_nhds : ∃ U_seed : Set Vec4,
    IsOpen U_seed ∧ D_ext.horizonSection3 ⊆ U_seed ∧
    (U_seed ∩ (D_ext.Q \ A_axis)) ⊆ {q ∈ D_ext.Q \ A_axis | h_spatial q < c₀}
  compact_sublevels : ∀ c : ℝ, c₀ ≤ c →
    IsCompact (D_ext.horizonSection3 ∪ {q ∈ D_ext.Q \ A_axis | h_spatial q ≤ c})
  morse_index_ge_two : ∀ q ∈ D_ext.Q \ A_axis, c₀ ≤ h_spatial q →
    (∀ i : Fin 4, pderiv4 i h_spatial q = 0) →
      HasMorseIndexAtLeastTwoAt4 h_spatial q
  pseudoconvex_above_seed :
    IsTConditionallyStrictlyPseudoconvexOn5 D_ext.g
      (fun z => h_spatial (proj4 z))
      {z ∈ stationaryCylinder5 (D_ext.Q \ A_axis) | c₀ ≤ h_spatial (proj4 z)}

/-! ### 4. Smooth Ergosurface-Regularized 5D Myers–Perry, Emparan–Reall, & PS Vacuum Metrics -/

/-- Outer horizon radius `r_H(μ, a, b) = √(((μ - a² - b²) + √((μ - (a+b)²)(μ - (a-b)²))) / 2)`
of the 5D Myers–Perry black hole. -/
def myersPerryHorizonRadius5 (μ a b : ℝ) : ℝ :=
  Real.sqrt (((μ - a ^ 2 - b ^ 2) + Real.sqrt ((μ - (a + b) ^ 2) * (μ - (a - b) ^ 2))) / 2)

/-- Open exterior belt `{(t, φ, ψ, r, θ) ∈ ℝ⁵ | r_H(μ, a, b) < r ∧ 0 < θ < π / 2}` of the 5D
Myers–Perry spacetime. -/
def myersPerryExteriorBelt5 (μ a b : ℝ) : Set Vec5 :=
  {z : Vec5 | myersPerryHorizonRadius5 μ a b < z 3 ∧ z 4 ∈ Ioo (0 : ℝ) (Real.pi / 2)}

/-- Exact 5D Myers–Perry vacuum metric in Boyer–Lindquist coordinates `(t, φ, ψ, r, θ) =
(z 0, z 1, z 2, z 3, z 4)` (Myers–Perry, *Ann. Phys.* **172** (1986), 304–347). -/
def myersPerryMetric5 (μ a b : ℝ) (z : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let r := z 3
  let θ := z 4
  let s := Real.sin θ
  let c := Real.cos θ
  let rhoSq := r ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2
  let Δ := (r ^ 2 + a ^ 2) * (r ^ 2 + b ^ 2) - μ * r ^ 2
  let p := -μ * a * s ^ 2 / rhoSq
  let q := -μ * b * c ^ 2 / rhoSq
  let o := μ * a * b * s ^ 2 * c ^ 2 / rhoSq
  !![-1 + μ / rhoSq, p, q, 0, 0;
     p, (r ^ 2 + a ^ 2) * s ^ 2 + μ * a ^ 2 * s ^ 4 / rhoSq, o, 0, 0;
     q, o, (r ^ 2 + b ^ 2) * c ^ 2 + μ * b ^ 2 * c ^ 4 / rhoSq, 0, 0;
     0, 0, 0, r ^ 2 * rhoSq / Δ, 0;
     0, 0, 0, 0, rhoSq]

/-- Open exterior belt `{(t, φ, ψ, y, x) ∈ ℝ⁵ | -1 / ν < y < -1 ∧ -1 < x < 1}` of the balanced
singly-spinning Emparan–Reall 5D black ring (`0 < ν < 1`). -/
def emparanReallExteriorBelt5 (ν : ℝ) : Set Vec5 :=
  {z : Vec5 | z 3 ∈ Ioo (-1 / ν) (-1 : ℝ) ∧ z 4 ∈ Ioo (-1 : ℝ) 1}

/-- Exact `(1 + lam * y)`-cancelled azimuthal `g_{ψψ}` polynomial
`erPolyQ(ν, lam, x, y) = (lam * (lam - ν) * (1 + lam) * (1 + y)² * (x - y)² +
  (1 - lam) * (1 + lam * x)² * (1 - y²) * (1 + ν * y)) / (1 + lam * y)`,
manifestly smooth across the Emparan–Reall ergosurface `1 + lam * y = 0`. -/
def erPolyQ (ν lam x y : ℝ) : ℝ :=
  let a00 : ℝ := (1 +
    lam * (-1))
  let a01 : ℝ := lam * (2 +
    lam * (-2))
  let a02 : ℝ := lam * (-ν +
    lam * (2 - ν))
  let c0 : ℝ := a00 + x * (a01 + x * (a02))
  let a10 : ℝ := (ν +
    lam * (-ν - 1 +
    lam * (1)))
  let a11 : ℝ := lam * (4 * ν +
    lam * (-4))
  let a12 : ℝ := lam * (-2 * ν +
    lam * (2))
  let c1 : ℝ := a10 + x * (a11 + x * (a12))
  let a20 : ℝ := (-1 +
    lam * (1 - 2 * ν +
    lam * (2)))
  let a21 : ℝ := lam * (4 * ν - 2 +
    lam * (-2))
  let a22 : ℝ := lam * (-ν +
    lam * (ν))
  let c2 : ℝ := a20 + x * (a21 + x * (a22))
  let a30 : ℝ := (-ν +
    lam * (1 - ν +
    lam * (1)))
  let c3 : ℝ := a30
  c0 + y * (c1 + y * (c2 + y * (c3)))

/-- Exact balanced singly-spinning Emparan–Reall 5D black-ring vacuum metric (`λ = 2ν / (1 + ν²)`)
in ring coordinates `(t, φ, ψ, y, x) = (z 0, z 1, z 2, z 3, z 4)` (R. Emparan and H. S. Reall,
*Phys. Rev. Lett.* **88** (2002), 101101, `arXiv:hep-th/0110260`), written in algebraically
ergosurface-regularized form with `1 + λ y` cancelled out of `g_{22}`. -/
def emparanReallMetric5 (R ν : ℝ) (z : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let y := z 3
  let x := z 4
  let lam := 2 * ν / (1 + ν ^ 2)
  let C := Real.sqrt (lam * (lam - ν) * (1 + lam) / (1 - lam))
  let Fy := 1 + lam * y
  let Fx := 1 + lam * x
  let Gy := (1 - y ^ 2) * (1 + ν * y)
  let Gx := (1 - x ^ 2) * (1 + ν * x)
  let pref := R ^ 2 / (x - y) ^ 2
  let g02 := C * R * (1 + y) / Fx
  !![-Fy / Fx, 0, g02, 0, 0;
     0, pref * Gx, 0, 0, 0;
     g02, 0, -pref * erPolyQ ν lam x y / ((1 - lam) * Fx), 0, 0;
     0, 0, 0, -pref * Fx / Gy, 0;
     0, 0, 0, 0, pref * Fx / Gx]

/-- Outer event-horizon root `y_h(ν, λ) = (-λ + √(λ² - 4ν)) / (2ν)` of the balanced doubly-spinning
Pomeransky–Sen'kov 5D black ring (`0 < ν < 1`, `2 √ν ≤ λ < 1 + ν`). -/
def pomeranskySenkovHorizonY5 (ν lam : ℝ) : ℝ :=
  (-lam + Real.sqrt (lam ^ 2 - 4 * ν)) / (2 * ν)

/-- Open exterior belt `{(t, φ, ψ, y, x) ∈ ℝ⁵ | y_h(ν, λ) < y < -1 ∧ -1 < x < 1}` of the
balanced doubly-spinning Pomeransky–Sen'kov 5D black ring. -/
def pomeranskySenkovExteriorBelt5 (ν lam : ℝ) : Set Vec5 :=
  {z : Vec5 | z 3 ∈ Ioo (pomeranskySenkovHorizonY5 ν lam) (-1 : ℝ) ∧ z 4 ∈ Ioo (-1 : ℝ) 1}

/-- Structure polynomial `G(s) = (1 - s²)(1 + λ s + ν s²)` of the Pomeransky–Sen'kov black ring. -/
def psPolyG (ν lam s : ℝ) : ℝ :=
  (1 - s ^ 2) * (1 + lam * s + ν * s ^ 2)

/-- Structure polynomial `H(x, y)` of the Pomeransky–Sen'kov black ring
(A. A. Pomeransky and R. A. Sen'kov, `arXiv:hep-th/0612005`, eqs. (9)–(12)). -/
def psPolyH (ν lam x y : ℝ) : ℝ :=
  1 + lam ^ 2 - ν ^ 2 + 2 * lam * ν * (1 - x ^ 2) * y +
    2 * x * lam * (1 - y ^ 2 * ν ^ 2) + x ^ 2 * y ^ 2 * ν * (1 - lam ^ 2 - ν ^ 2)

/-- Shift numerator polynomial `S_PS(ν, λ, x, y)` of `g_{tψ}` in the Pomeransky–Sen'kov metric. -/
def psPolyS (ν lam x y : ℝ) : ℝ :=
  1 + lam - ν + x ^ 2 * y * ν * (1 - lam - ν) + 2 * ν * x * (1 - y)

/-- Ergosurface-regularized `H(y, x)`-cancelled `g_{φφ}` quotient polynomial `psPolyJ11`
(P. T. Chruściel, J. Cortier, and A. García-Parrado, `arXiv:0911.0802`, §3.2 eq. (3.4)). -/
def psPolyJ11 (ν lam x y : ℝ) : ℝ :=
  let a00 : ℝ := (ν ^ 3 - ν ^ 2 - ν + 1 +
    lam * lam * (1 - ν))
  let a01 : ℝ := lam * (ν ^ 3 - 2 * ν ^ 2 + ν +
    lam * lam * (-ν))
  let a02 : ℝ := (ν ^ 4 - ν ^ 3 - ν ^ 2 + ν +
    lam * lam * (-3 * ν ^ 2 + ν))
  let a03 : ℝ := lam * (-ν ^ 3 + 2 * ν ^ 2 - ν +
    lam * lam * (ν))
  let a04 : ℝ := lam * lam * (2 * ν ^ 3)
  let c0 : ℝ := a00 + y * (a01 + y * (a02 + y * (a03 + y * (a04))))
  let a10 : ℝ := lam * (-ν ^ 2 - 2 * ν + 3 +
    lam * lam * (1))
  let a11 : ℝ := 0
  let a12 : ℝ := lam * (2 * ν ^ 3 - 4 * ν ^ 2 + 2 * ν +
    lam * lam * (-2 * ν))
  let a13 : ℝ := 0
  let a14 : ℝ := lam * (3 * ν ^ 4 - 2 * ν ^ 3 - ν ^ 2 +
    lam * lam * (ν ^ 2))
  let c1 : ℝ := a10 + y * (a11 + y * (a12 + y * (a13 + y * (a14))))
  let a20 : ℝ := lam * lam * (2)
  let a21 : ℝ := lam * (-ν ^ 3 + 2 * ν ^ 2 - ν +
    lam * lam * (ν))
  let a22 : ℝ := (ν ^ 4 - ν ^ 3 - ν ^ 2 + ν +
    lam * lam * (ν ^ 2 - 3 * ν))
  let a23 : ℝ := lam * (ν ^ 3 - 2 * ν ^ 2 + ν +
    lam * lam * (-ν))
  let a24 : ℝ := (ν ^ 5 - ν ^ 4 - ν ^ 3 + ν ^ 2 +
    lam * lam * (ν ^ 3 - ν ^ 2))
  let c2 : ℝ := a20 + y * (a21 + y * (a22 + y * (a23 + y * (a24))))
  c0 + x * (c1 + x * (c2))

/-- Ergosurface-regularized `H(y, x)`-cancelled `g_{φψ}` quotient polynomial `psPolyJ12`
(`arXiv:0911.0802`, §3.2 eq. (3.4)). -/
def psPolyJ12 (ν lam x y : ℝ) : ℝ :=
  let a00 : ℝ := (1 - ν ^ 2 +
    lam * lam * (1))
  let a01 : ℝ := (ν ^ 2 - 1 +
    lam * (4 * ν - 2 +
    lam * (-1)))
  let a02 : ℝ := lam * (-2 * ν ^ 2)
  let c0 : ℝ := a00 + y * (a01 + y * (a02))
  let a10 : ℝ := lam * (2)
  let a11 : ℝ := (ν ^ 3 - ν +
    lam * (2 * ν ^ 2 - 4 * ν +
    lam * (ν)))
  let a12 : ℝ := (-ν ^ 3 + ν +
    lam * lam * (-ν))
  let c1 : ℝ := a10 + y * (a11 + y * (a12))
  c0 + x * (c1)

/-- Degree-`0` `y`-coefficient polynomial of `psPolyJ22`. -/
def psPolyJ22Row0 (ν lam x : ℝ) : ℝ :=
  let a0 : ℝ := (ν ^ 4 - 2 * ν ^ 2 + 1 +
    lam * (-ν ^ 3 + ν ^ 2 + ν - 1 +
    lam * (1 - ν ^ 2 +
    lam * (ν - 1))))
  let a1 : ℝ := lam * (ν ^ 4 + 3 * ν ^ 3 - 5 * ν ^ 2 - 3 * ν + 4 +
    lam * (-ν ^ 3 - 2 * ν ^ 2 + 7 * ν - 4 +
    lam * (-ν ^ 2 - ν +
    lam * (ν))))
  let a2 : ℝ := (ν ^ 5 - 2 * ν ^ 3 + ν +
    lam * (-ν ^ 4 + ν ^ 3 + ν ^ 2 - ν +
    lam * (-ν ^ 3 + 8 * ν ^ 2 - 17 * ν + 6 +
    lam * (ν ^ 2 - ν + 2))))
  let a3 : ℝ := lam * (3 * ν ^ 4 - 3 * ν ^ 3 - 3 * ν ^ 2 + 3 * ν +
    lam * (5 * ν ^ 3 - 10 * ν ^ 2 + 5 * ν +
    lam * (ν ^ 2 + ν +
    lam * (-ν))))
  let a4 : ℝ := lam * lam * (2 * ν ^ 2 + 2 * ν +
    lam * (-2 * ν))
  a0 + x * (a1 + x * (a2 + x * (a3 + x * a4)))

/-- Degree-`1` `y`-coefficient polynomial of `psPolyJ22`. -/
def psPolyJ22Row1 (ν lam x : ℝ) : ℝ :=
  let a0 : ℝ := (-ν ^ 4 + 2 * ν ^ 2 - 1 +
    lam * (-4 * ν ^ 3 + 4 * ν +
    lam * (6 * ν ^ 2 - 6 * ν +
    lam * (2 +
    lam * (-1)))))
  let a1 : ℝ := lam * (-ν ^ 4 - 3 * ν ^ 3 + 5 * ν ^ 2 + 3 * ν - 4 +
    lam * (ν ^ 3 - 22 * ν ^ 2 + 25 * ν - 4 +
    lam * (ν ^ 2 + 9 * ν - 8 +
    lam * (-ν))))
  let a2 : ℝ := (-ν ^ 5 + 2 * ν ^ 3 - ν +
    lam * (-5 * ν ^ 4 + 5 * ν ^ 3 + 5 * ν ^ 2 - 5 * ν +
    lam * (-13 * ν ^ 3 + 24 * ν ^ 2 - 5 * ν - 2 +
    lam * (ν ^ 2 - 9 * ν + 2 +
    lam * (2 * ν)))))
  let a3 : ℝ := lam * (-3 * ν ^ 4 + 3 * ν ^ 3 + 3 * ν ^ 2 - 3 * ν +
    lam * (3 * ν ^ 3 + 10 * ν ^ 2 - 13 * ν +
    lam * (-9 * ν ^ 2 + 7 * ν +
    lam * (ν))))
  let a4 : ℝ := lam * (-ν ^ 5 + 5 * ν ^ 4 + ν ^ 3 - 5 * ν ^ 2 +
    lam * (-3 * ν ^ 4 + 6 * ν ^ 3 - 9 * ν ^ 2 + 2 * ν +
    lam * (-3 * ν ^ 3 + 9 * ν ^ 2 - 2 * ν +
    lam * (-ν ^ 2))))
  a0 + x * (a1 + x * (a2 + x * (a3 + x * a4)))

/-- Degree-`2` `y`-coefficient polynomial of `psPolyJ22`. -/
def psPolyJ22Row2 (ν lam x : ℝ) : ℝ :=
  let a0 : ℝ := lam * (5 * ν ^ 3 - ν ^ 2 - 5 * ν + 1 +
    lam * (-2 * ν ^ 3 + 9 * ν ^ 2 - 6 * ν + 3 +
    lam * (2 * ν ^ 2 - 9 * ν + 3 +
    lam * (1))))
  let a1 : ℝ := lam * (3 * ν ^ 4 - 3 * ν ^ 3 - 3 * ν ^ 2 + 3 * ν +
    lam * (13 * ν ^ 3 - 10 * ν ^ 2 - 3 * ν +
    lam * (-7 * ν ^ 2 + 9 * ν +
    lam * (-ν))))
  let a2 : ℝ := (ν ^ 5 - 2 * ν ^ 3 + ν +
    lam * (5 * ν ^ 4 - 5 * ν ^ 3 - 5 * ν ^ 2 + 5 * ν +
    lam * (2 * ν ^ 4 + 5 * ν ^ 3 - 24 * ν ^ 2 + 13 * ν +
    lam * (-2 * ν ^ 3 + 9 * ν ^ 2 - ν +
    lam * (-2 * ν)))))
  let a3 : ℝ := lam * (4 * ν ^ 5 - 3 * ν ^ 4 - 5 * ν ^ 3 + 3 * ν ^ 2 + ν +
    lam * (4 * ν ^ 4 - 25 * ν ^ 3 + 22 * ν ^ 2 - ν +
    lam * (8 * ν ^ 3 - 9 * ν ^ 2 - ν +
    lam * (ν))))
  let a4 : ℝ := (ν ^ 6 - 2 * ν ^ 4 + ν ^ 2 +
    lam * (-4 * ν ^ 4 + 4 * ν ^ 2 +
    lam * (6 * ν ^ 3 - 6 * ν ^ 2 +
    lam * (-2 * ν ^ 3 +
    lam * (ν ^ 2)))))
  a0 + x * (a1 + x * (a2 + x * (a3 + x * a4)))

/-- Degree-`3` `y`-coefficient polynomial of `psPolyJ22`. -/
def psPolyJ22Row3 (ν lam x : ℝ) : ℝ :=
  let a0 : ℝ := lam * lam * (-2 * ν ^ 3 - 2 * ν ^ 2 +
    lam * (2 * ν ^ 2))
  let a1 : ℝ := lam * (-3 * ν ^ 4 + 3 * ν ^ 3 + 3 * ν ^ 2 - 3 * ν +
    lam * (-5 * ν ^ 3 + 10 * ν ^ 2 - 5 * ν +
    lam * (-ν ^ 2 - ν +
    lam * (ν))))
  let a2 : ℝ := (-ν ^ 5 + 2 * ν ^ 3 - ν +
    lam * (ν ^ 4 - ν ^ 3 - ν ^ 2 + ν +
    lam * (-6 * ν ^ 4 + 17 * ν ^ 3 - 8 * ν ^ 2 + ν +
    lam * (-2 * ν ^ 3 + ν ^ 2 - ν))))
  let a3 : ℝ := lam * (-4 * ν ^ 5 + 3 * ν ^ 4 + 5 * ν ^ 3 - 3 * ν ^ 2 - ν +
    lam * (4 * ν ^ 4 - 7 * ν ^ 3 + 2 * ν ^ 2 + ν +
    lam * (ν ^ 2 + ν +
    lam * (-ν))))
  let a4 : ℝ := (-ν ^ 6 + 2 * ν ^ 4 - ν ^ 2 +
    lam * (ν ^ 5 - ν ^ 4 - ν ^ 3 + ν ^ 2 +
    lam * (-ν ^ 4 + ν ^ 2 +
    lam * (ν ^ 3 - ν ^ 2))))
  a0 + x * (a1 + x * (a2 + x * (a3 + x * a4)))

/-- Ergosurface-regularized `H(y, x)`-cancelled `g_{ψψ}` quotient polynomial `psPolyJ22`
(`arXiv:0911.0802`, §3.2 eq. (3.4)). -/
def psPolyJ22 (ν lam x y : ℝ) : ℝ :=
  psPolyJ22Row0 ν lam x + y * (psPolyJ22Row1 ν lam x +
    y * (psPolyJ22Row2 ν lam x + y * psPolyJ22Row3 ν lam x))

/-- Exact balanced doubly-spinning Pomeransky–Sen'kov 5D black-ring vacuum metric in ring
coordinates `(t, φ, ψ, y, x) = (z 0, z 1, z 2, z 3, z 4)` (`arXiv:hep-th/0612005`, `2 k² = 1` /
M. Durkee `arXiv:0812.0235` `R = 1` normalization), written in the algebraically
ergosurface-regularized form of Chruściel–Cortier–García-Parrado (`arXiv:0911.0802`, §3.2
eq. (3.4)) with `H(y, x)` cancelled from all denominators so only strictly nonzero exterior
denominators `H(x, y) > 0`, `x - y > 0`, `1 - ν > 0`, `1 - λ + ν > 0`, `G(y) < 0`, and `G(x) > 0`
appear. -/
def pomeranskySenkovMetric5 (ν lam : ℝ) (z : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let y := z 3
  let x := z 4
  let C := lam * Real.sqrt (2 * ((1 + ν) ^ 2 - lam ^ 2))
  let Yv := psPolyH ν lam y x
  let Xv := psPolyH ν lam x y
  let w := Xv / ((x - y) ^ 2 * (1 - ν) ^ 2)
  let g00 := -Yv / Xv
  let g01 := C * Real.sqrt ν * (1 - x ^ 2) * y / Xv
  let g02 := C * (1 + y) * psPolyS ν lam x y / ((1 - lam + ν) * Xv)
  let g11 := (1 - x ^ 2) * psPolyJ11 ν lam x y / ((x - y) ^ 2 * (1 - ν) ^ 2 * Xv)
  let g12 := -lam * Real.sqrt ν * (1 - x ^ 2) * (1 + y) * psPolyJ12 ν lam x y /
    ((x - y) * (1 - ν) ^ 2 * Xv)
  let g22 := -(1 + y) * psPolyJ22 ν lam x y / ((x - y) ^ 2 * (1 - ν) ^ 2 * (1 - lam + ν) * Xv)
  !![g00, g01, g02, 0, 0;
     g01, g11, g12, 0, 0;
     g02, g12, g22, 0, 0;
     0, 0, 0, -w / psPolyG ν lam y, 0;
     0, 0, 0, 0, w / psPolyG ν lam x]

/-! ### 5. Certified Near-Horizon Degenerate Twist Ratios `B` & `B_T` and Trapped Photon Tori -/

/-- ADM squared lapse `N_adm(z) = -1 / (g(z)⁻¹)_{00}` for a stationary block metric `g`. -/
def admLapseSq5 (g : Sym2Field5) (z : Vec5) : ℝ :=
  -1 / ((g z)⁻¹ 0 0)

/-- Shift angular-velocity vector `ω_i(z) = -((g(z)⁻¹)_{0, i+1}) / ((g(z)⁻¹)_{00})`
(`i ∈ Fin 2`) along the azimuthal Killing directions `(∂_φ, ∂_ψ) = (e₁, e₂)`. -/
def admShiftVel5 (g : Sym2Field5) (z : Vec5) (i : Fin 2) : ℝ :=
  -((g z)⁻¹ 0 ⟨i.val + 1, by omega⟩) / ((g z)⁻¹ 0 0)

/-- Certified near-horizon degenerate twist pair `(B_val, BT_val)` along `z 3 = r → r₀⁺` at
`(0, 0, 0, r₀, x)`, requiring both right-neighborhood strict positivity `0 < α_r` and `0 < ΩΩ` of
the lapse curvature and angular-velocity norm squared (ruling out degenerate `0 / 0` division) and
convergence `(kk / α_r, (kk - kΩ² / ΩΩ) / α_r) → (B_val, BT_val)`. -/
def IsNearHorizonDegenerateTwistPair5
    (g : Sym2Field5) (r₀ x B_val BT_val : ℝ) : Prop :=
  (∀ᶠ r : ℝ in 𝓝[>] r₀,
    let z := mkVec5 0 0 0 r x
    let α_r := (1 / 2 : ℝ) * pderiv5 3 (pderiv5 3 (admLapseSq5 g)) z
    let Ω₀ := admShiftVel5 g z 0
    let Ω₁ := admShiftVel5 g z 1
    let ΩΩ := g z 1 1 * Ω₀ * Ω₀ + g z 1 2 * (2 * Ω₀ * Ω₁) + g z 2 2 * Ω₁ * Ω₁
    0 < α_r ∧ 0 < ΩΩ) ∧
  Tendsto
    (fun r : ℝ =>
      let z := mkVec5 0 0 0 r x
      let α_r := (1 / 2 : ℝ) * pderiv5 3 (pderiv5 3 (admLapseSq5 g)) z
      let k₀ := pderiv5 3 (fun w => admShiftVel5 g w 0) z
      let k₁ := pderiv5 3 (fun w => admShiftVel5 g w 1) z
      let Ω₀ := admShiftVel5 g z 0
      let Ω₁ := admShiftVel5 g z 1
      let ip := fun (u₀ u₁ v₀ v₁ : ℝ) =>
        g z 1 1 * u₀ * v₀ + g z 1 2 * (u₀ * v₁ + u₁ * v₀) + g z 2 2 * u₁ * v₁
      let kk := ip k₀ k₁ k₀ k₁
      let kΩ := ip k₀ k₁ Ω₀ Ω₁
      let ΩΩ := ip Ω₀ Ω₁ Ω₀ Ω₁
      (kk / α_r, (kk - kΩ ^ 2 / ΩΩ) / α_r))
    (𝓝[>] r₀)
    (𝓝 (B_val, BT_val))

/-- `h : Vec5 → ℝ` is stationary (`∂_t h = 0`) and `(2π, 2π)`-periodic in the two azimuthal
coordinates `(z 1, z 2) = (φ, ψ)` (holding for the pullback of every single-valued `T`-invariant
function on `ℝ_t × ℝ⁴`). -/
def IsStationaryAzimuthalPeriodic5 (h : Vec5 → ℝ) : Prop :=
  (∀ t φ ψ u v : ℝ, h (mkVec5 t φ ψ u v) = h (mkVec5 0 φ ψ u v)) ∧
  (∀ t φ ψ u v : ℝ,
    h (mkVec5 t (φ + 2 * Real.pi) ψ u v) = h (mkVec5 t φ ψ u v) ∧
    h (mkVec5 t φ (ψ + 2 * Real.pi) u v) = h (mkVec5 t φ ψ u v))

/-- Complete (`s ∈ ℝ`) affinely parametrized helical zero-energy (`g(T, γ̇) = 0`) null geodesic
`γ` of `(Ω, g)` confined to a single interior ergoregion meridian point `(y_*, x_*)`
(`g(T, T) > 0` on the invariant photon torus `ℝ_t × 𝕋² × {(y_*, x_*)} ⊆ Ω`). -/
def HasHelicalZeroEnergyNullPhotonTorusAt5
    (g : Sym2Field5) (Ω : Set Vec5) (y_star x_star : ℝ) : Prop :=
  (∀ t φ ψ : ℝ,
    mkVec5 t φ ψ y_star x_star ∈ Ω ∧
    0 < quadForm5 (g (mkVec5 t φ ψ y_star x_star))
      (timeKillingGen5 (mkVec5 t φ ψ y_star x_star))) ∧
  ∃ γ : ℝ → Vec5,
    ContDiff ℝ (⊤ : ℕ∞) γ ∧
    ∀ s : ℝ,
      γ s ∈ Ω ∧
      γ s 3 = y_star ∧
      γ s 4 = x_star ∧
      (deriv (fun u => γ u 1) s ≠ 0 ∨ deriv (fun u => γ u 2) s ≠ 0) ∧
      quadForm5 (g (γ s)) (deriv γ s) = 0 ∧
      bilinForm5 (g (γ s)) (timeKillingGen5 (γ s)) (deriv γ s) = 0 ∧
      (∀ σ : Fin 5,
        deriv (fun u => deriv γ u σ) s +
          ∑ μ : Fin 5, ∑ ν : Fin 5,
            christoffel5 g (γ s) σ μ ν * deriv γ s μ * deriv γ s ν = 0)

/-! ### 6. Headline Claims -/

/-- **Headline Claim 1 (Theorem D) — Unconditional Closed `2π`-Periodic `U(1)` Killing Extraction &
Automatic `ℝ × U(1)²` Biaxiality Dichotomy on Smooth 5D Asymptotically Flat Vacuum Exteriors**:
On every smooth (`C^∞`, non-analytic) 5D pure-vacuum (`Ric(g) = 0`, `Λ = 0`) stationary
asymptotically flat black-hole exterior `D_ext : FiveDimAsymptoticallyFlatStationaryExterior5`
(`μ > 0`), for **every** smooth Killing vector field `Z` on an open `T`-invariant neighborhood
`U_ext ⊆ stationaryCylinder5 D_ext.W_dom` of
`stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3)` that is tangent to
`H⁺ = stationaryCylinder5 D_ext.horizonSection3`, commutes with `T = timeKillingGen5`, and is not
a scalar multiple of `T` on `D = stationaryCylinder5 D_ext.Q`:
1. there exist an open `T`-invariant neighborhood `V_ext ⊆ U_ext` of
   `stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3)` and a smooth effective **`2π`-periodic
   closed-orbit `U(1)` Killing flow `(Z_rot, Φ_rot)`** on `V_ext` preserving `D` and `H⁺` and
   commuting with both `T` and `Z`; and
2. either `Z = c • T + ω₁ • Z_rot` on `D ∪ H⁺` (`ω₁ ≠ 0`), **or** there exists a second smooth
   effective `2π`-periodic `U(1)` Killing flow `(Z_rot₂, Φ_rot₂)` on `V_ext` preserving `D` and
   `H⁺`, commuting with `T`, `Z`, and `(Z_rot, Φ_rot)`, generating a faithful `T² = U(1) × U(1)`
   isometry action on `D` with `Z = c • T + ω₁ • Z_rot + ω₂ • Z_rot₂` on `D ∪ H⁺`. -/
def Claim.unconditional_closed_u1_extraction_five_dim : Prop :=
  ∀ (D_ext : FiveDimAsymptoticallyFlatStationaryExterior5)
    (U_ext : Set Vec5) (Z : VecField5),
    IsOpen U_ext →
    U_ext ⊆ stationaryCylinder5 D_ext.W_dom →
    stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3) ⊆ U_ext →
    (∀ s : ℝ, MapsTo (timeKillingFlow5 s) U_ext U_ext) →
    ContDiffOn ℝ (⊤ : ℕ∞) Z U_ext →
    IsKillingField5 Z D_ext.g U_ext →
    IsTangentToHorizon5 D_ext.r_H_def D_ext.horizonSection3 Z →
    (∀ x ∈ U_ext, lieBracket5 timeKillingGen5 Z x = 0) →
    (∀ c : ℝ, ∃ x ∈ stationaryCylinder5 D_ext.Q, Z x ≠ c • timeKillingGen5 x) →
    ∃ (V_ext : Set Vec5) (Z_rot : VecField5) (Φ_rot : ℝ → Vec5 → Vec5),
      V_ext ⊆ U_ext ∧
      stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3) ⊆ V_ext ∧
      IsEffectiveExteriorPeriodicKillingFlow5 D_ext.g Z_rot Φ_rot
        V_ext (stationaryCylinder5 D_ext.Q) (stationaryCylinder5 D_ext.horizonSection3) ∧
      (∀ x ∈ V_ext, lieBracket5 Z Z_rot x = 0) ∧
      ((∃ (c ω₁ : ℝ), ω₁ ≠ 0 ∧
          ∀ x ∈ stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3),
            Z x = c • timeKillingGen5 x + ω₁ • Z_rot x) ∨
       (∃ (Z_rot₂ : VecField5) (Φ_rot₂ : ℝ → Vec5 → Vec5) (c ω₁ ω₂ : ℝ),
          ω₁ ≠ 0 ∧ ω₂ ≠ 0 ∧
          IsEffectiveExteriorPeriodicKillingFlow5 D_ext.g Z_rot₂ Φ_rot₂
            V_ext (stationaryCylinder5 D_ext.Q) (stationaryCylinder5 D_ext.horizonSection3) ∧
          (∀ x ∈ V_ext, lieBracket5 Z Z_rot₂ x = 0 ∧ lieBracket5 Z_rot Z_rot₂ x = 0) ∧
          (∀ θ₁ θ₂ : ℝ, ∀ x ∈ V_ext, Φ_rot θ₁ (Φ_rot₂ θ₂ x) = Φ_rot₂ θ₂ (Φ_rot θ₁ x)) ∧
          (∀ θ₁ ∈ Ico (0 : ℝ) (2 * Real.pi), ∀ θ₂ ∈ Ico (0 : ℝ) (2 * Real.pi),
            (θ₁ ≠ 0 ∨ θ₂ ≠ 0) →
              ∃ x ∈ stationaryCylinder5 D_ext.Q, Φ_rot θ₁ (Φ_rot₂ θ₂ x) ≠ x) ∧
          (∀ x ∈ stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3),
            Z x = c • timeKillingGen5 x + ω₁ • Z_rot x + ω₂ • Z_rot₂ x)))

/-- **Headline Claim 2 (Theorems B + D) — Global 5D Smooth Hawking Rigidity Across Ergoregions,
Morse Index-`≥ 2` Topology Transitions, & Codimension-`≥ 2` Axes Under `(PC)`**:
For every smooth (`C^∞`, non-analytic) 5D pure-vacuum (`Ric(g) = 0`) stationary asymptotically
flat black-hole exterior `D_ext : FiveDimAsymptoticallyFlatStationaryExterior5`, every local
horizon-collar Killing field `Z_col ∉ ℝ T` (`[T, Z_col] = 0`, tangent to `H⁺`) on an open spatial
collar `W_col` around `horizonSection3`, and every Morse `T`-conditionally strictly pseudoconvex
exhaustion `IsMorseTConditionallyPseudoconvexExhaustion5 D_ext W_col A_axis h_spatial c₀`:
1. `Z_col` extends **uniquely** to a smooth Killing vector field `Z` on an open `T`-invariant
   neighborhood `V_ext ⊆ stationaryCylinder5 D_ext.W_dom` of
   `stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3)` tangent to `H⁺` and commuting with `T`;
   and
2. `(V_ext, D_ext.g)` admits an unconditionally extracted smooth effective **`2π`-periodic `U(1)`
   rotational Killing flow `(Z_rot, Φ_rot)`** preserving `D` and `H⁺` and commuting with `T` and
   `Z`, together with the explicit `Z = c • T + ω₁ • Z_rot` versus `ℝ × U(1)²` full biaxiality
   dichotomy on `D ∪ H⁺`. -/
def Claim.global_morse_pseudoconvex_hawking_extension_five_dim : Prop :=
  ∀ (D_ext : FiveDimAsymptoticallyFlatStationaryExterior5)
    (W_col A_axis : Set Vec4) (Z_col : VecField5) (h_spatial : Vec4 → ℝ) (c₀ : ℝ),
    IsOpen W_col →
    W_col ⊆ D_ext.W_dom →
    D_ext.horizonSection3 ⊆ W_col →
    IsConnected (W_col ∩ D_ext.Q) →
    ContDiffOn ℝ (⊤ : ℕ∞) Z_col (stationaryCylinder5 W_col) →
    IsKillingField5 Z_col D_ext.g (stationaryCylinder5 W_col) →
    IsTangentToHorizon5 D_ext.r_H_def D_ext.horizonSection3 Z_col →
    (∀ x ∈ stationaryCylinder5 W_col, lieBracket5 timeKillingGen5 Z_col x = 0) →
    (∀ c : ℝ, ∃ x ∈ stationaryCylinder5 (W_col ∩ D_ext.Q), Z_col x ≠ c • timeKillingGen5 x) →
    IsMorseTConditionallyPseudoconvexExhaustion5 D_ext W_col A_axis h_spatial c₀ →
    ∃ (V_ext : Set Vec5) (Z Z_rot : VecField5) (Φ_rot : ℝ → Vec5 → Vec5),
      IsOpen V_ext ∧
      V_ext ⊆ stationaryCylinder5 D_ext.W_dom ∧
      stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3) ⊆ V_ext ∧
      (∀ s : ℝ, MapsTo (timeKillingFlow5 s) V_ext V_ext) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z V_ext ∧
      IsKillingField5 Z D_ext.g V_ext ∧
      IsTangentToHorizon5 D_ext.r_H_def D_ext.horizonSection3 Z ∧
      (∀ x ∈ V_ext, lieBracket5 timeKillingGen5 Z x = 0) ∧
      (∀ x ∈ V_ext ∩ stationaryCylinder5 W_col, Z x = Z_col x) ∧
      (∀ (V_alt : Set Vec5) (Z_alt : VecField5),
        IsOpen V_alt →
        stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3) ⊆ V_alt →
        ContDiffOn ℝ (⊤ : ℕ∞) Z_alt V_alt →
        IsKillingField5 Z_alt D_ext.g V_alt →
        (∀ x ∈ V_alt ∩ stationaryCylinder5 (W_col ∩ D_ext.Q), Z_alt x = Z_col x) →
        ∀ x ∈ stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3), Z_alt x = Z x) ∧
      IsEffectiveExteriorPeriodicKillingFlow5 D_ext.g Z_rot Φ_rot
        V_ext (stationaryCylinder5 D_ext.Q) (stationaryCylinder5 D_ext.horizonSection3) ∧
      (∀ x ∈ V_ext, lieBracket5 Z Z_rot x = 0) ∧
      ((∃ (c ω₁ : ℝ), ω₁ ≠ 0 ∧
          ∀ x ∈ stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3),
            Z x = c • timeKillingGen5 x + ω₁ • Z_rot x) ∨
       (∃ (Z_rot₂ : VecField5) (Φ_rot₂ : ℝ → Vec5 → Vec5) (c ω₁ ω₂ : ℝ),
          ω₁ ≠ 0 ∧ ω₂ ≠ 0 ∧
          IsEffectiveExteriorPeriodicKillingFlow5 D_ext.g Z_rot₂ Φ_rot₂
            V_ext (stationaryCylinder5 D_ext.Q) (stationaryCylinder5 D_ext.horizonSection3) ∧
          (∀ x ∈ V_ext, lieBracket5 Z Z_rot₂ x = 0 ∧ lieBracket5 Z_rot Z_rot₂ x = 0) ∧
          (∀ θ₁ θ₂ : ℝ, ∀ x ∈ V_ext, Φ_rot θ₁ (Φ_rot₂ θ₂ x) = Φ_rot₂ θ₂ (Φ_rot θ₁ x)) ∧
          (∀ θ₁ ∈ Ico (0 : ℝ) (2 * Real.pi), ∀ θ₂ ∈ Ico (0 : ℝ) (2 * Real.pi),
            (θ₁ ≠ 0 ∨ θ₂ ≠ 0) →
              ∃ x ∈ stationaryCylinder5 D_ext.Q, Φ_rot θ₁ (Φ_rot₂ θ₂ x) ≠ x) ∧
          (∀ x ∈ stationaryCylinder5 (D_ext.Q ∪ D_ext.horizonSection3),
            Z x = c • timeKillingGen5 x + ω₁ • Z_rot x + ω₂ • Z_rot₂ x)))

/-- Predicate packaging the full global Cartesian `ℝ⁴` hypothesis bundle of `Claim 2` on a tuple
`(D_ext, W_col, A_axis, Z_col, h_spatial, c₀)`. -/
def SatisfiesGlobalMorseHawkingHypotheses5
    (D_ext : FiveDimAsymptoticallyFlatStationaryExterior5)
    (W_col A_axis : Set Vec4) (Z_col : VecField5) (h_spatial : Vec4 → ℝ) (c₀ : ℝ) : Prop :=
  IsOpen W_col ∧
  W_col ⊆ D_ext.W_dom ∧
  D_ext.horizonSection3 ⊆ W_col ∧
  IsConnected (W_col ∩ D_ext.Q) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) Z_col (stationaryCylinder5 W_col) ∧
  IsKillingField5 Z_col D_ext.g (stationaryCylinder5 W_col) ∧
  IsTangentToHorizon5 D_ext.r_H_def D_ext.horizonSection3 Z_col ∧
  (∀ x ∈ stationaryCylinder5 W_col, lieBracket5 timeKillingGen5 Z_col x = 0) ∧
  (∀ c : ℝ, ∃ x ∈ stationaryCylinder5 (W_col ∩ D_ext.Q), Z_col x ≠ c • timeKillingGen5 x) ∧
  IsMorseTConditionallyPseudoconvexExhaustion5 D_ext W_col A_axis h_spatial c₀

/-- **Headline Claim 3 — Unconditional Global `T`-Conditional Strict Pseudoconvexity `(PC)` Across
All 5D Myers–Perry Black Holes, All Balanced Emparan–Reall Black Rings, Super-Threshold Unpinched
Doubly-Spinning Pomeransky–Sen'kov Black Rings, & Cartesian `S³` / `S¹ × S²` Joint Realizations**:
1. **All 5D Myers–Perry Black Holes (`h = r`)**: for every `(μ, a, b)` with `0 < μ`, `|b| ≤ a`,
   and either subextremal `(a + |b|)² < μ` or extremal `(a + b)² = μ ∧ 0 < b`,
   `myersPerryMetric5 μ a b` satisfies `SatisfiesEinsteinVacuum5` and `h(z) = z 3` (`r`) satisfies
   global `(PC)` on `myersPerryExteriorBelt5 μ a b`.
2. **All Balanced Singly-Spinning Emparan–Reall Black Rings (`h = y`)**: for every `0 < R` and
   `ν ∈ (0, 1)`, ergosurface-regularized `emparanReallMetric5 R ν` satisfies
   `SatisfiesEinsteinVacuum5` and `h(z) = z 3` (`y`) satisfies global `(PC)` on
   `emparanReallExteriorBelt5 ν`.
3. **Super-Threshold Unpinched Doubly-Spinning Pomeransky–Sen'kov Black Rings (`h = y`)**: there
   exist smooth subextremal unpinched bifurcate (`2 √ν < λ < 1 - ν`) balanced doubly-spinning
   Pomeransky–Sen'kov parameters `(ν, λ)` on which ergosurface-regularized
   `pomeranskySenkovMetric5 ν λ` satisfies `SatisfiesEinsteinVacuum5` and `h(z) = z 3` (`y`)
   satisfies global `(PC)` across `pomeranskySenkovExteriorBelt5 ν λ`.
4. **Formal Cartesian `ℝ⁴` Joint Realizations of `Claim 2` (`S³` & `S¹ × S²` Horizons)**:
   - there exists a global Cartesian `S³`-horizon realization
     `SatisfiesGlobalMorseHawkingHypotheses5 D_ext W_col ∅ Z_col h_spatial c₀` with
     `D_ext.horizonSection3 = {X : Vec4 | ‖X‖ = r₀}` (`0 < r₀`); and
   - there exists a global Cartesian `S¹ × S²` black-ring realization
     `SatisfiesGlobalMorseHawkingHypotheses5 D_ext W_col A_axis Z_col h_spatial c₀` with quartic
     embedded `S¹ × S²` horizon tube
     `D_ext.horizonSection3 = {X : Vec4 | (‖X‖ ^ 2 + 1) ^ 2 - 4 * R₀ ^ 2 * (X 0 ^ 2 + X 1 ^ 2) = 0}`
     (`1 < R₀`) and nonempty embedded codimension-`2` axis
     `A_axis = {X ∈ D_ext.Q | X 0 = 0 ∧ X 1 = 0}`. -/
def Claim.unconditional_pseudoconvexity_myers_perry_and_emparan_reall_five_dim : Prop :=
  (∀ (μ a b : ℝ),
    0 < μ →
    |b| ≤ a →
    ((a + |b|) ^ 2 < μ ∨ ((a + b) ^ 2 = μ ∧ 0 < b)) →
      SatisfiesEinsteinVacuum5 (myersPerryMetric5 μ a b) (myersPerryExteriorBelt5 μ a b) ∧
      IsTConditionallyStrictlyPseudoconvexOn5 (myersPerryMetric5 μ a b)
        (fun z => z 3) (myersPerryExteriorBelt5 μ a b)) ∧
  (∀ (R ν : ℝ),
    0 < R →
    ν ∈ Ioo (0 : ℝ) 1 →
      SatisfiesEinsteinVacuum5 (emparanReallMetric5 R ν) (emparanReallExteriorBelt5 ν) ∧
      IsTConditionallyStrictlyPseudoconvexOn5 (emparanReallMetric5 R ν)
        (fun z => z 3) (emparanReallExteriorBelt5 ν)) ∧
  (∃ ν ∈ Ioo (0 : ℝ) 1, ∃ lam ∈ Ioo (2 * Real.sqrt ν) (1 - ν),
      SatisfiesEinsteinVacuum5 (pomeranskySenkovMetric5 ν lam)
        (pomeranskySenkovExteriorBelt5 ν lam) ∧
      IsTConditionallyStrictlyPseudoconvexOn5 (pomeranskySenkovMetric5 ν lam)
        (fun z => z 3) (pomeranskySenkovExteriorBelt5 ν lam)) ∧
  ((∃ (D_ext : FiveDimAsymptoticallyFlatStationaryExterior5)
      (W_col : Set Vec4) (Z_col : VecField5) (h_spatial : Vec4 → ℝ) (c₀ r₀ : ℝ),
      0 < r₀ ∧
      D_ext.horizonSection3 = {X : Vec4 | ‖X‖ = r₀} ∧
      SatisfiesGlobalMorseHawkingHypotheses5 D_ext W_col ∅ Z_col h_spatial c₀) ∧
   (∃ (D_ext : FiveDimAsymptoticallyFlatStationaryExterior5)
      (W_col A_axis : Set Vec4) (Z_col : VecField5) (h_spatial : Vec4 → ℝ) (c₀ R₀ : ℝ),
      1 < R₀ ∧
      D_ext.horizonSection3 =
        {X : Vec4 | (‖X‖ ^ 2 + 1) ^ 2 - 4 * R₀ ^ 2 * (X 0 ^ 2 + X 1 ^ 2) = 0} ∧
      A_axis = {X ∈ D_ext.Q | X 0 = 0 ∧ X 1 = 0} ∧
      A_axis.Nonempty ∧
      SatisfiesGlobalMorseHawkingHypotheses5 D_ext W_col A_axis Z_col h_spatial c₀))

/-- **Headline Claim 4 (Proposition C & Theorem F) — Closed-Form Near-Horizon `B` & `B_T`
Myers–Perry vs Pomeransky–Sen'kov Dichotomy and Helical Zero-Energy Trapped-Photon `(PC)`
Obstruction on Near-Extremal Unpinched Doubly-Spinning Pomeransky–Sen'kov Black Rings**:
1. **Closed-Form `B` & `B_T` Dichotomy (Theorem F)**:
   - for **every** extremal 5D Myers–Perry black hole (`0 < b ≤ a`, `μ = (a + b)²`, `r_H = √(a b)`),
     at every `θ ∈ (0, π / 2)` (with `σ = a cos²θ + b sin²θ`, `σ' = a sin²θ + b cos²θ`), the
     certified near-horizon degenerate twist pair `(B_θ, BT_θ)` satisfies
     `B_θ = 1 + a b / σ² > 1` and
     `BT_θ = 1 - a b / (σ σ') ≤ ((a - b) / (a + b))² < 1` (with equality at `θ = π / 4`);
   - for **every** extremal balanced doubly-spinning Pomeransky–Sen'kov black ring (`0 < ν < 1`,
     `λ = 2 √ν`, `y_h = -1 / √ν`), at **every** `x ∈ (-1, 1)` (with `A = (1 - ν)(1 - x²)` and
     `E = (x + √ν)²`), the certified near-horizon degenerate twist pair `(B_x, BT_x)` satisfies
     `B_x = 4 A (A + E) / (A + 2 E)²` and
     `BT_x = 4 A (A + E) / ((A + 2 E)(3 A + 2 E)) ≤ 4 / 3`, attaining `B(-√ν) = 4` and
     `B_T(-√ν) = 4 / 3 > 1` at `x = -√ν`.
2. **Near-Extremal Unpinched PS Helical Trapped-Photon Torus & Above-Seed `(PC)` Obstruction
   (Proposition C)**:
   there exist smooth subextremal non-degenerate bifurcate (`κ > 0`) unpinched balanced
   Pomeransky–Sen'kov parameters `ν ∈ (0, 1)` and `λ ∈ (2 √ν, 1 - ν)` and an interior ergoregion
   meridian point `(y_*, x_*) ∈ (y_h(ν, λ), -1) × (-1, 1)` such that:
   - `(pomeranskySenkovExteriorBelt5 ν λ, pomeranskySenkovMetric5 ν λ)` satisfies
     `SatisfiesEinsteinVacuum5` (`Ric(g) = 0`) and carries an affine-linear helical zero-energy
     trapped null geodesic torus `HasHelicalZeroEnergyNullPhotonTorusAt5`; and
   - for **every** collar threshold `y_col ∈ (y_h(ν, λ), y_*)`, **every** `(t, φ, ψ)`-invariant
     excluded subset `A_sub` leaving `belt \ A_sub` open and disjoint from the helical torus
     `{z | z 3 = y_* ∧ z 4 = x_*}`, **every** seed level `c₀ : ℝ`, and **every** smooth
     `(t, φ, ψ)`-periodic function `h` on `belt \ A_sub` whose sublevel `{h < c₀}` lies inside
     `{z | z 3 < y_col}`, `h` **cannot** satisfy `IsTConditionallyStrictlyPseudoconvexOn5` on the
     above-seed exterior `{z ∈ belt \ A_sub | c₀ ≤ h z}`. -/
def Claim.degenerate_bt_dichotomy_and_pomeransky_senkov_trapping_obstruction_five_dim : Prop :=
  ((∀ (a b θ : ℝ),
      0 < b → b ≤ a → θ ∈ Ioo (0 : ℝ) (Real.pi / 2) →
      let σ := a * (Real.cos θ) ^ 2 + b * (Real.sin θ) ^ 2
      let σ' := a * (Real.sin θ) ^ 2 + b * (Real.cos θ) ^ 2
      ∃ B_θ BT_θ : ℝ,
        IsNearHorizonDegenerateTwistPair5
          (myersPerryMetric5 ((a + b) ^ 2) a b) (Real.sqrt (a * b)) θ B_θ BT_θ ∧
        B_θ = 1 + a * b / σ ^ 2 ∧
        BT_θ = 1 - a * b / (σ * σ') ∧
        1 < B_θ ∧
        BT_θ ≤ ((a - b) / (a + b)) ^ 2 ∧
        ((a - b) / (a + b)) ^ 2 < 1 ∧
        (θ = Real.pi / 4 → BT_θ = ((a - b) / (a + b)) ^ 2)) ∧
   (∀ (ν x : ℝ),
      ν ∈ Ioo (0 : ℝ) 1 → x ∈ Ioo (-1 : ℝ) 1 →
      let A := (1 - ν) * (1 - x ^ 2)
      let E := (x + Real.sqrt ν) ^ 2
      ∃ B_x BT_x : ℝ,
        IsNearHorizonDegenerateTwistPair5
          (pomeranskySenkovMetric5 ν (2 * Real.sqrt ν))
          (-1 / Real.sqrt ν) x B_x BT_x ∧
        B_x = 4 * A * (A + E) / (A + 2 * E) ^ 2 ∧
        BT_x = 4 * A * (A + E) / ((A + 2 * E) * (3 * A + 2 * E)) ∧
        BT_x ≤ 4 / 3 ∧
        (x = -Real.sqrt ν → B_x = 4 ∧ BT_x = 4 / 3))) ∧
  (∃ ν ∈ Ioo (0 : ℝ) 1, ∃ lam ∈ Ioo (2 * Real.sqrt ν) (1 - ν),
    ∃ y_star ∈ Ioo (pomeranskySenkovHorizonY5 ν lam) (-1 : ℝ),
    ∃ x_star ∈ Ioo (-1 : ℝ) 1,
      let belt := pomeranskySenkovExteriorBelt5 ν lam
      let g_ps := pomeranskySenkovMetric5 ν lam
      SatisfiesEinsteinVacuum5 g_ps belt ∧
      HasHelicalZeroEnergyNullPhotonTorusAt5 g_ps belt y_star x_star ∧
      ∀ (y_col c₀ : ℝ) (A_sub : Set Vec5),
        y_col ∈ Ioo (pomeranskySenkovHorizonY5 ν lam) y_star →
        IsOpen (belt \ A_sub) →
        (∀ t φ ψ u v : ℝ, mkVec5 t φ ψ u v ∈ A_sub ↔ mkVec5 0 0 0 u v ∈ A_sub) →
        (∀ t φ ψ : ℝ, mkVec5 t φ ψ y_star x_star ∉ A_sub) →
        ¬ ∃ h : Vec5 → ℝ,
            ContDiffOn ℝ (⊤ : ℕ∞) h (belt \ A_sub) ∧
            IsStationaryAzimuthalPeriodic5 h ∧
            ({z ∈ belt \ A_sub | h z < c₀} ⊆ {z : Vec5 | z 3 < y_col}) ∧
            IsTConditionallyStrictlyPseudoconvexOn5 g_ps h
              {z ∈ belt \ A_sub | c₀ ≤ h z})

end TruthMines.Results.FiveDimGlobalHawkingRigidity

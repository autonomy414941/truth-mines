/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import TruthMines.Core.Geometry.Lorentzian.CoordinatePullback

/-!
# Global Smooth (`C^∞`) Extension of a Rotating Collar Killing Field in 5D Vacuum

Formal specification on `ℝ⁵` (`Vec5 := EuclideanSpace ℝ (Fin 5)`) of global smooth (`C^∞`,
non-analytic) continuation of a rotating horizon-collar Killing field and closed `2π`-periodic
`U(1)` / `ℝ × U(1)²` rotational symmetry extraction on five-dimensional pure-vacuum
(`Ric(g) = 0`, `Λ = 0`) stationary asymptotically flat (`μ > 0`) exteriors
`(D = ℝ_t × Q, g, T = ∂_t)` with simply connected `ℝ⁴`-embedded spatial exterior `Q ⊆ ℝ⁴` and
compact smooth 3-dimensional null horizon cross-section `horizonSection3 = frontier Q`
(`H⁺ = ℝ_t × horizonSection3`, encompassing spherical `S³` and black-ring `S¹ × S²` topologies):

* **External Problem, Scope, and Exact Mathematical Delta**:
  - **S. Hollands, A. Ishibashi, and R. M. Wald** (*Commun. Math. Phys.* **271** (2007), 699–722,
    `arXiv:gr-qc/0605106`, Theorem 2) and **S. Hollands and A. Ishibashi** (*Commun. Math. Phys.*
    **291** (2009), 403–441, `arXiv:0809.2659`, Theorem 2) proved higher-dimensional (`D ≥ 4`)
    rotational Hawking rigidity under **real analyticity (`C^ω`)** (constructing `K_hor` smoothly
    inside the interior characteristic wedge for `κ > 0`, while using `C^ω` to reach the exterior).
    In `4D` smooth (`C^∞`) vacuum, **S. Alexakis, A. D. Ionescu, and S. Klainerman** (*Geom. Funct.
    Anal.* **20** (2010), 845–869, `arXiv:0902.1173`) construct `K_hor` on a two-sided bifurcate
    collar, and in arbitrary dimension `D ≥ 4` and compact cross-section topology (`S³`, `S¹ × S²`,
    `L(p, q)`), **O. L. Petersen** (*Adv. Math.* **391** (2021), Paper No. 107953,
    `arXiv:1903.09135`, Theorem 1.23 & Remark 1.24; cf. O. L. Petersen and I. Rácz,
    `arXiv:1809.02580`) constructs a smooth (`C^∞`) two-sided Killing horizon collar
    `(W_col, K_hor)` commuting with `T` for any stationary vacuum event horizon of non-zero
    constant surface gravity `κ ≠ 0` without real analyticity or a bifurcation surface. In `D = 5`,
    however, even once such a rotating horizon-collar Killing field `(W_col, K_hor)` (covering both
    `κ ≠ 0` and `κ = 0`) is available, its orbits on `H⁺` need not close when two horizon angular
    velocities are `ℚ`-independent, and extending `K_hor` across the exterior remains open.
  - **A. D. Ionescu and S. Klainerman** (*J. Amer. Math. Soc.* **26** (2013), 563–593,
    `arXiv:1108.3575`, Theorem 1.2; *Surv. Differ. Geom.* **20** (2015), 123–156,
    `arXiv:1501.01587`, *"Rigidity Results in General Relativity: a Review"*, Theorem 2.4) prove
    local smooth Killing continuation in dimension `d` across **regular** (`dh ≠ 0`) boundary points
    under full or `T`-conditional strict pseudoconvexity. Regular level sets cannot sweep a `5D`
    `S¹ × S²` black-ring exterior out to an `S³` asymptotically flat end (`χ(S¹ × S²) = 0 ≠ 2`),
    while recent `4D` non-analytic methods—**A. F. Radu** (`arXiv:2609.23872v3`, Dec 2026),
    **Y. Huang, J. Li, J. Li, and X.-P. Zhu** (`arXiv:2611.16853v1`, Nov 2026), and **S. Alexakis**
    (`arXiv:2612.32747v1`, Dec 2026)—rely on `3 + 1`-dimensional `1`-form Ernst twist, `2D`
    Gauss–Bonnet MOTS area-charge bounds, or single-`U(1)` codimension-`2` Papapetrou circularity
    (`Y. Zhou`, `arXiv:2611.11495v2`, requires `Λ > 0`).
  - Taking the rotating Killing horizon collar `(W_col, K_hor)` (with `[T, K_hor] = 0`, without
    pre-assuming closed collar orbits) and an ergoregion Morse `T`-conditionally pseudoconvex
    exhaustion `IsErgoregionMorsePseudoconvexExhaustion5` (requiring `T`-conditional strict
    pseudoconvexity **only** on `{g(T, T) ≥ 0}`, allowing nondegenerate critical points `dh = 0`
    of Morse index `≥ 2` and codimension-`≥ 2` removable submanifolds `A_axis`, cf.
    **T. Kirschner**, `arXiv:1407.1727`, Theorem 5.9, and `4D` asymptotic Killing analysis of
    **R. Beig and P. T. Chruściel**, *Commun. Math. Phys.* **188** (1997), 585–597,
    `arXiv:gr-qc/9610034`) as explicit inputs, the single headline claim
    `Claim.global_ergoregion_morse_collar_killing_extension_five_dim` establishes:
    1. automatic non-collinearity `K_hor ∉ ℝ T` from horizon rotation, unique global smooth
       extension `K_ext` across **Morse index-`≥ 2` critical levels (`dh = 0`)**, all (possibly
       disconnected) components of `{g(T, T) < 0}`, and codimension-`≥ 2` submanifolds `A_axis`,
       plus `5D` positive-mass (`μ > 0`) `SO(4)` extraction of an effective **`2π`-periodic `U(1)`
       rotational Killing flow `(Z_rot, Φ_rot)`** and the `K_ext = c • T + ω₁ • Z_rot` versus
       `ℝ × U(1)²` biaxiality dichotomy;
    2. **unconditional `C¹`-open non-analytic, non-`T²`-symmetric stability**: for any `A_axis = ∅`
       reference sweep whose ergoregion `{g_ref(T, T) ≥ 0} \ W_col` lies in a compact shell
       `K_shell = {c_seed ≤ h_ref ≤ c_erg}`, there exists `δ₀ > 0` such that **every** smooth
       (`C^∞`, non-analytic, non-`T²`-symmetric) `5D` stationary vacuum exterior `E` on `Q` with a
       rotating collar covering `{h_ref < c_seed}`, `‖E.g - E_ref.g‖_{C¹(K_shell)} < δ₀`, and
       `E.g(T, T) < 0` on `{h_ref > c_erg}` unconditionally extends its collar Killing field and
       extracts `(Z_rot, Φ_rot)` without any symmetry, analyticity, or separate exhaustion input;
    3. joint non-vacuity realizations on **genuinely rotating** `S³` (**5D Kerr–Schild
       Myers–Perry**, `μ = 2, a = 1, b = 0`, *Ann. Physics* **172** (1986), 304–347) and `S¹ × S²`
       (**5D horizon-penetrating Cartesian balanced Emparan–Reall black ring**, `R = 1, ν = 1/2`,
       *Phys. Rev. Lett.* **88** (2002), 101101, `arXiv:hep-th/0110260`) exteriors satisfying both
       (1) and (2) with **`A_axis = ∅`** (all rotation axes included), non-empty ergoregions
       extending strictly outside `W_col`, an explicit interior **Morse index-`2` critical point
       `0 ∈ Q_ring \ W_col_ring`** on the `S¹ × S²` black ring, and exact metric pullback identities
       to `myersPerryMetric5 2 1 0` and `emparanReallMetric5 1 (1 / 2)`.
  - Note on geometry: `FiveDimAsymptoticallyFlatStationaryExterior5` embeds `Q ⊆ ℝ⁴` with
    `frontier Q = horizonSection3` (a topological restriction satisfied by `S³` and `S¹ × S²`
    exteriors) and does not restrict `H⁺` to the outer event horizon if an inner Killing horizon
    bounds a qualifying exterior domain `Q`.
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

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of `g`. -/
def riemann5 (g : Sym2Field5) (x : Vec5) (σ ρ μ ν : Fin 5) : ℝ :=
  Coordinate.riemann pderiv5 (christoffel5 g) x σ ρ μ ν

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of `g`. -/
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

/-- Smooth effective `2π`-periodic `U(1)` Killing flow `(ΦZ, Z)` whose generator `Z` is smooth and
Killing on an open `T`-invariant neighborhood `V_Z ⊆ ℝ⁵` and whose complete `2π`-periodic flow `ΦZ`
acts smoothly on a `T`-invariant subset `S_flow ⊆ V_Z` with nonempty open interior `E_open ⊆ S_flow`
(`E_open` open in `ℝ⁵`), commuting with `(timeKillingFlow5, timeKillingGen5)` and acting effectively
with minimal period `2π` on `E_open`. -/
structure IsEffectivePeriodicKillingFlowOn5
    (g : Sym2Field5) (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5)
    (V_Z S_flow E_open : Set Vec5) : Prop where
  isOpen_V : IsOpen V_Z
  isOpen_E : IsOpen E_open
  open_subset_flow : E_open ⊆ S_flow
  flow_subset_V : S_flow ⊆ V_Z
  time_invariant_V : ∀ s : ℝ, MapsTo (timeKillingFlow5 s) V_Z V_Z
  time_invariant_S : ∀ s : ℝ, MapsTo (timeKillingFlow5 s) S_flow S_flow
  time_invariant_E : ∀ s : ℝ, MapsTo (timeKillingFlow5 s) E_open E_open
  smooth_Z : ContDiffOn ℝ (⊤ : ℕ∞) Z V_Z
  killing_Z : IsKillingField5 Z g V_Z
  commutes_with_T : ∀ x ∈ V_Z, lieBracket5 timeKillingGen5 Z x = 0
  smooth_flow_Z : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ S_flow)
  flow_mapsTo_S : ∀ θ : ℝ, MapsTo (ΦZ θ) S_flow S_flow
  flow_mapsTo_E : ∀ θ : ℝ, MapsTo (ΦZ θ) E_open E_open
  flow_zero : ∀ x ∈ S_flow, ΦZ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ S_flow, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x)
  flow_period_two_pi : ∀ x ∈ S_flow, ΦZ (2 * Real.pi) x = x
  flow_effective_on_open :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ E_open, ΦZ θ x ≠ x
  flow_isometry_on_open : ∀ θ : ℝ, ∀ x ∈ E_open, pullbackSym2_5 (ΦZ θ) g x = g x
  flow_generator : ∀ x ∈ S_flow, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0
  flows_commute_with_T : ∀ s θ : ℝ, ∀ x ∈ S_flow,
    timeKillingFlow5 s (ΦZ θ x) = ΦZ θ (timeKillingFlow5 s x)

/-! ### 3. 5D asymptotically flat exteriors, rotating collars, and Morse ergoregion sweeps -/

/-- Intrinsic curve-velocity tangency `v ∈ T_x S` to a subset `S ⊆ ℝ⁵` at `x ∈ S`. -/
def IsTangentToSet5 (S : Set Vec5) (x v : Vec5) : Prop :=
  ∃ γ : ℝ → Vec5, (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ S) ∧ γ 0 = x ∧ HasDerivAt γ v 0

/-- Directional derivative `u(f)(x) = ∑_μ u^μ ∂_μ f(x)` on `ℝ⁵`. -/
def dirDeriv5 (f : Vec5 → ℝ) (x u : Vec5) : ℝ :=
  ∑ μ : Fin 5, u μ * pderiv5 μ f x

/-- Standard `5D` positive-mass (`μ_mass > 0`) `C²` asymptotically flat end `(ψ_end, τ_end)` with
`1 / ‖Y‖²` Newtonian fall-off (`g_{00} = -1 + μ_mass / ‖Y‖² + O(‖Y‖⁻³)`), `O(‖Y‖⁻³)` shift, and
`O(‖Y‖⁻²)` spatial decay (cf. R. Beig and P. T. Chruściel, *Commun. Math. Phys.* **188** (1997),
585–597, `arXiv:gr-qc/9610034`, adapted to `D = 5` `1 / r^(D - 3) = 1 / r²` fall-off). -/
structure HasFiveDimAsymptoticallyFlatEnd5 (g : Sym2Field5) (Q : Set Vec4) where
  μ_mass : ℝ
  μ_pos : 0 < μ_mass
  R_end : ℝ
  R_end_pos : 0 < R_end
  C_end : ℝ
  C_end_pos : 0 < C_end
  ψ_end : Vec4 → Vec4
  τ_end : Vec4 → ℝ
  smooth_ψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ_end {Y : Vec4 | R_end < ‖Y‖}
  smooth_τ : ContDiffOn ℝ (⊤ : ℕ∞) τ_end {Y : Vec4 | R_end < ‖Y‖}
  mapsTo_Q : MapsTo ψ_end {Y : Vec4 | R_end < ‖Y‖} Q
  injOn_ψ : InjOn ψ_end {Y : Vec4 | R_end < ‖Y‖}
  det_jacobian_ne_zero :
    ∀ Y : Vec4, R_end < ‖Y‖ →
      (jacobianMat5 (fun z => embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z)))
        (embed4_5 0 Y)).det ≠ 0
  proper_at_infinity :
    ∀ r : ℝ, 0 < r → ∃ M : ℝ, R_end < M ∧ ∀ Y : Vec4, M < ‖Y‖ → r < ‖ψ_end Y‖
  covers_infinity_of_Q :
    ∃ R_Q : ℝ, 0 < R_Q ∧ {q ∈ Q | R_Q < ‖q‖} ⊆ ψ_end '' {Y : Vec4 | R_end < ‖Y‖}
  lapse_decay :
    ∀ Y : Vec4, R_end < ‖Y‖ →
      |pullbackSym2_5 (fun z => embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z)))
          g (embed4_5 0 Y) 0 0 - (-1 + μ_mass / ‖Y‖ ^ 2)| ≤ C_end / ‖Y‖ ^ 3
  lapse_grad_decay :
    ∀ Y : Vec4, R_end < ‖Y‖ → ∀ k : Fin 4,
      |pderiv5 k.succ
        (fun w =>
          pullbackSym2_5 (fun z => embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z)))
            g w 0 0 - (-1 + μ_mass / ‖proj4 w‖ ^ 2))
        (embed4_5 0 Y)| ≤ C_end / ‖Y‖ ^ 4
  shift_decay :
    ∀ Y : Vec4, R_end < ‖Y‖ → ∀ i : Fin 4,
      |pullbackSym2_5 (fun z => embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z)))
          g (embed4_5 0 Y) 0 i.succ| ≤ C_end / ‖Y‖ ^ 3
  spatial_decay :
    ∀ Y : Vec4, R_end < ‖Y‖ → ∀ i j : Fin 4,
      |pullbackSym2_5 (fun z => embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z)))
          g (embed4_5 0 Y) i.succ j.succ - minkowskiMat5 i.succ j.succ| ≤ C_end / ‖Y‖ ^ 2
  first_deriv_decay :
    ∀ Y : Vec4, R_end < ‖Y‖ → ∀ μ ν : Fin 5, ∀ k : Fin 4,
      |pderiv5 k.succ
        (fun w =>
          pullbackSym2_5 (fun z => embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z)))
            g w μ ν)
        (embed4_5 0 Y)| ≤ C_end / ‖Y‖ ^ 3
  second_deriv_decay :
    ∀ Y : Vec4, R_end < ‖Y‖ → ∀ μ ν : Fin 5, ∀ k l : Fin 4,
      |pderiv5 k.succ
        (pderiv5 l.succ
          (fun w =>
            pullbackSym2_5 (fun z => embed4_5 (z 0 + τ_end (proj4 z)) (ψ_end (proj4 z)))
              g w μ ν))
        (embed4_5 0 Y)| ≤ C_end / ‖Y‖ ^ 4

/-- Smooth (`C^∞`) `5D` pure-vacuum (`Ric(g) = 0`, `Λ = 0`) stationary asymptotically flat exterior
`(D = ℝ_t × Q, g, T = ∂_t)` bounded by a compact smooth `3D` null horizon cross-section
`horizonSection3 = frontier Q` (`H⁺ = ℝ_t × horizonSection3`), with simply connected `Q ⊆ ℝ⁴`
(a topological condition satisfied by `S³` and `S¹ × S²` exteriors; `H⁺` need not be restricted to
the outer event horizon if an inner Killing horizon bounds a qualifying exterior `Q`). -/
structure FiveDimAsymptoticallyFlatStationaryExterior5 where
  g : Sym2Field5
  W_dom : Set Vec4
  isOpen_W : IsOpen W_dom
  Q : Set Vec4
  isOpen_Q : IsOpen Q
  nonempty_Q : Q.Nonempty
  connected_Q : IsConnected Q
  simplyConnected_Q : SimplyConnectedSpace Q
  Q_subset_W : Q ⊆ W_dom
  horizonSection3 : Set Vec4
  nonempty_horizon : horizonSection3.Nonempty
  compact_horizon : IsCompact horizonSection3
  horizon_subset_W : horizonSection3 ⊆ W_dom
  disjoint_Q_horizon : Disjoint Q horizonSection3
  frontier_Q_eq_horizon : frontier Q = horizonSection3
  horizon_smooth_null_hypersurface :
    ∀ q ∈ horizonSection3, ∃ (U_q : Set Vec4) (r_H : Vec4 → ℝ),
      IsOpen U_q ∧ q ∈ U_q ∧ U_q ⊆ W_dom ∧
      ContDiffOn ℝ (⊤ : ℕ∞) r_H U_q ∧
      (∃ i : Fin 4, pderiv4 i r_H q ≠ 0) ∧
      U_q ∩ horizonSection3 = {y ∈ U_q | r_H y = 0} ∧
      U_q ∩ Q = {y ∈ U_q | 0 < r_H y} ∧
      ∀ x ∈ stationaryCylinder5 (U_q ∩ horizonSection3),
        gradNormSq5 g (fun z => r_H (proj4 z)) x = 0
  vacuum_on_W : SatisfiesEinsteinVacuum5 g (stationaryCylinder5 W_dom)
  stationary_T : IsKillingField5 timeKillingGen5 g (stationaryCylinder5 W_dom)
  time_indep_g : ∀ s : ℝ, ∀ x ∈ stationaryCylinder5 W_dom, g (timeKillingFlow5 s x) = g x
  temporal_function_exists :
    ∃ ϑ : Vec5 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ϑ (stationaryCylinder5 W_dom) ∧
      ∀ x ∈ stationaryCylinder5 (Q ∪ horizonSection3), gradNormSq5 g ϑ x < 0
  asymptotic_end : HasFiveDimAsymptoticallyFlatEnd5 g Q

/-- Rotating Killing horizon collar `(W_col, K_hor)` on a connected open neighborhood `W_col` of
`horizonSection3` (`[T, K_hor] = 0`, `K_hor` nonzero null normal to `H⁺`, while `T` is not
everywhere normal to `H⁺`; closedness or periodicity of `K_hor` orbits on `W_col` is **not**
assumed). -/
structure RotatingKillingHorizonCollar5
    (E : FiveDimAsymptoticallyFlatStationaryExterior5) where
  W_col : Set Vec4
  isOpen_collar : IsOpen W_col
  connected_collar : IsConnected W_col
  collar_subset_W : W_col ⊆ E.W_dom
  horizon_subset_collar : E.horizonSection3 ⊆ W_col
  K_hor : VecField5
  smooth_K : ContDiffOn ℝ (⊤ : ℕ∞) K_hor (stationaryCylinder5 W_col)
  killing_K : IsKillingField5 K_hor E.g (stationaryCylinder5 W_col)
  commutes_with_T :
    ∀ x ∈ stationaryCylinder5 W_col, lieBracket5 timeKillingGen5 K_hor x = 0
  K_nonvanishing_on_horizon :
    ∀ x ∈ stationaryCylinder5 E.horizonSection3, K_hor x ≠ 0
  K_null_on_horizon :
    ∀ x ∈ stationaryCylinder5 E.horizonSection3, quadForm5 (E.g x) (K_hor x) = 0
  K_normal_to_horizon :
    ∀ x ∈ stationaryCylinder5 E.horizonSection3, ∀ v : Vec5,
      IsTangentToSet5 (stationaryCylinder5 E.horizonSection3) x v →
        bilinForm5 (E.g x) (K_hor x) v = 0
  horizon_is_rotating :
    ∃ x ∈ stationaryCylinder5 E.horizonSection3, ∃ v : Vec5,
      IsTangentToSet5 (stationaryCylinder5 E.horizonSection3) x v ∧
        bilinForm5 (E.g x) (timeKillingGen5 x) v ≠ 0

/-- Smooth relatively closed submanifold `A_axis ⊆ Q` of codimension at least `2` (`2 ≤ k ≤ 4`,
including `A_axis = ∅`). -/
def IsClosedCodimAtLeastTwoSubmanifold4 (Q A_axis : Set Vec4) : Prop :=
  A_axis ⊆ Q ∧
  IsClosed {q : Q | (q : Vec4) ∈ A_axis} ∧
  ∀ q ∈ A_axis, ∃ (k : ℕ) (U_q : Set Vec4) (F : Fin k → Vec4 → ℝ),
    2 ≤ k ∧ IsOpen U_q ∧ q ∈ U_q ∧ U_q ⊆ Q ∧
    (∀ a : Fin k, ContDiffOn ℝ (⊤ : ℕ∞) (F a) U_q) ∧
    LinearIndependent ℝ (fun a : Fin k => fderiv ℝ (F a) q) ∧
    U_q ∩ A_axis = {y ∈ U_q | ∀ a : Fin k, F a y = 0}

/-- Pointwise `T`-conditional strict pseudoconvexity (`T`-null concavity, A. D. Ionescu and
S. Klainerman, *Surv. Differ. Geom.* **20** (2015), Theorem 2.4, `arXiv:1501.01587`, without
building `dH(x) ≠ 0` into the pointwise predicate so that critical points `dH(x) = 0` inherit full
`T`-orthogonal null concavity). -/
def IsTConditionallyPseudoconvexAt5 (g : Sym2Field5) (H : Vec5 → ℝ) (x : Vec5) : Prop :=
  pderiv5 0 H x = 0 ∧
  ∀ u : Vec5, u ≠ 0 →
    dirDeriv5 H x u = 0 →
    quadForm5 (g x) u = 0 →
    bilinForm5 (g x) (timeKillingGen5 x) u = 0 →
      covHessian5 g H x u u < 0

/-- Spatial critical point `dh(q) = 0` on `ℝ⁴`. -/
def IsSpatialCriticalPoint4 (h : Vec4 → ℝ) (q : Vec4) : Prop :=
  ∀ i : Fin 4, pderiv4 i h q = 0

/-- `4 × 4` Euclidean spatial Hessian matrix `(∂_i ∂_j h)(q)` on `ℝ⁴`. -/
def spatialHessianMat4 (h : Vec4 → ℝ) (q : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => pderiv4 i (pderiv4 j h) q

/-- Nondegenerate spatial critical point of Morse index at least `2` (`det(Hess h(q)) ≠ 0` and
`Hess h(q)` is negative definite on a `2`-dimensional subspace of `ℝ⁴`). -/
def IsNondegenerateMorseIndexGeTwo4 (h : Vec4 → ℝ) (q : Vec4) : Prop :=
  (spatialHessianMat4 h q).det ≠ 0 ∧
  ∃ u₁ u₂ : Vec4,
    LinearIndependent ℝ ![u₁, u₂] ∧
    ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ∑ i : Fin 4, ∑ j : Fin 4,
        spatialHessianMat4 h q i j * (a • u₁ + b • u₂) i * (a • u₁ + b • u₂) j < 0

/-- Ergoregion Morse `T`-conditionally pseudoconvex exhaustion `h_erg` on `E.Q \ A_axis`:
`T`-conditional strict pseudoconvexity is required **only** at causal/spacelike stationary points
`{g(T, T) ≥ 0}` (holding vacuously in `{g(T, T) < 0}`), while critical points `dh_erg(q) = 0` above
`c_seed` are allowed provided they are nondegenerate of Morse index `≥ 2`. -/
structure IsErgoregionMorsePseudoconvexExhaustion5
    (E : FiveDimAsymptoticallyFlatStationaryExterior5)
    (C : RotatingKillingHorizonCollar5 E)
    (A_axis : Set Vec4) (h_erg : Vec4 → ℝ) (c_seed : ℝ) : Prop where
  axis_submanifold : IsClosedCodimAtLeastTwoSubmanifold4 E.Q A_axis
  axis_disjoint_collar_closure : Disjoint (closure C.W_col ∩ E.Q) A_axis
  smooth_h : ContDiffOn ℝ (⊤ : ℕ∞) h_erg (E.Q \ A_axis)
  seed_in_collar : {q ∈ E.Q \ A_axis | h_erg q < c_seed} ⊆ C.W_col
  seed_nonempty : ({q ∈ E.Q \ A_axis | h_erg q < c_seed}).Nonempty
  sublevel_compact :
    ∀ c : ℝ, c_seed ≤ c → IsCompact {q ∈ E.Q \ A_axis | c_seed ≤ h_erg q ∧ h_erg q ≤ c}
  critical_morse_index_ge_two :
    ∀ q ∈ E.Q \ A_axis, c_seed ≤ h_erg q →
      IsSpatialCriticalPoint4 h_erg q → IsNondegenerateMorseIndexGeTwo4 h_erg q
  ergoregion_pseudoconvex :
    ∀ q ∈ E.Q \ A_axis, c_seed ≤ h_erg q →
      0 ≤ quadForm5 (E.g (embed4_5 0 q)) (timeKillingGen5 (embed4_5 0 q)) →
        IsTConditionallyPseudoconvexAt5 E.g (fun x => h_erg (proj4 x)) (embed4_5 0 q)

/-- Open timelike stationary exterior `D_timelike = {x ∈ ℝ_t × E.Q | g_x(T, T) < 0}`. -/
def timelikeExterior5 (E : FiveDimAsymptoticallyFlatStationaryExterior5) : Set Vec5 :=
  {x ∈ stationaryCylinder5 E.Q | quadForm5 (E.g x) (timeKillingGen5 x) < 0}

/-- Global smooth collar-Killing continuation, complete exterior-and-horizon isometry flow, and
`5D` positive-mass (`μ > 0`) `SO(4)` `2π`-periodic `U(1)` / `ℝ × U(1)²` rotational symmetry
extraction for `(E, C)`. -/
def HasGlobalCollarKillingExtension5
    (E : FiveDimAsymptoticallyFlatStationaryExterior5)
    (C : RotatingKillingHorizonCollar5 E) : Prop :=
  (∀ c : ℝ, ∃ x ∈ stationaryCylinder5 (C.W_col ∩ E.Q),
    C.K_hor x ≠ c • timeKillingGen5 x) ∧
  ∃ (V_ext : Set Vec5) (K_ext : VecField5) (Φ_K : ℝ → Vec5 → Vec5) (c₀ : ℝ),
    IsOpen V_ext ∧
    stationaryCylinder5 (E.Q ∪ E.horizonSection3) ⊆ V_ext ∧
    V_ext ⊆ stationaryCylinder5 E.W_dom ∧
    (∀ s : ℝ, MapsTo (timeKillingFlow5 s) V_ext V_ext) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) K_ext V_ext ∧
    IsKillingField5 K_ext E.g V_ext ∧
    (∀ x ∈ V_ext, lieBracket5 timeKillingGen5 K_ext x = 0) ∧
    (∀ x ∈ V_ext ∩ stationaryCylinder5 C.W_col, K_ext x = C.K_hor x) ∧
    (∀ K' : VecField5,
      ContDiffOn ℝ (⊤ : ℕ∞) K' (stationaryCylinder5 E.Q) →
      IsKillingField5 K' E.g (stationaryCylinder5 E.Q) →
      (∀ x ∈ stationaryCylinder5 (C.W_col ∩ E.Q), K' x = C.K_hor x) →
        ∀ x ∈ stationaryCylinder5 E.Q, K' x = K_ext x) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_K)
      (Set.univ ×ˢ stationaryCylinder5 (E.Q ∪ E.horizonSection3)) ∧
    (∀ s : ℝ, MapsTo (Φ_K s) (stationaryCylinder5 E.Q) (stationaryCylinder5 E.Q)) ∧
    (∀ s : ℝ, MapsTo (Φ_K s)
      (stationaryCylinder5 E.horizonSection3) (stationaryCylinder5 E.horizonSection3)) ∧
    (∀ x ∈ stationaryCylinder5 (E.Q ∪ E.horizonSection3), Φ_K 0 x = x) ∧
    (∀ s₁ s₂ : ℝ, ∀ x ∈ stationaryCylinder5 (E.Q ∪ E.horizonSection3),
      Φ_K (s₁ + s₂) x = Φ_K s₁ (Φ_K s₂ x)) ∧
    (∀ s : ℝ, ∀ x ∈ stationaryCylinder5 E.Q, pullbackSym2_5 (Φ_K s) E.g x = E.g x) ∧
    (∀ x ∈ stationaryCylinder5 (E.Q ∪ E.horizonSection3), ∀ σ : Fin 5,
      HasDerivAt (fun s => Φ_K s x σ) (K_ext x σ) 0) ∧
    ((∃ (Z_rot : VecField5) (Φ_rot : ℝ → Vec5 → Vec5) (ω₁ : ℝ),
        ω₁ ≠ 0 ∧
        IsEffectivePeriodicKillingFlowOn5 E.g Z_rot Φ_rot V_ext
          (stationaryCylinder5 (E.Q ∪ E.horizonSection3)) (stationaryCylinder5 E.Q) ∧
        (∀ θ : ℝ, MapsTo (Φ_rot θ)
          (stationaryCylinder5 E.horizonSection3) (stationaryCylinder5 E.horizonSection3)) ∧
        (∀ c : ℝ, ∃ x ∈ stationaryCylinder5 E.Q, Z_rot x ≠ c • timeKillingGen5 x) ∧
        ∀ x ∈ V_ext, K_ext x = c₀ • timeKillingGen5 x + ω₁ • Z_rot x) ∨
     (∃ (D_torus : Set Vec5) (R_torus : ℝ)
        (Z₁ Z₂ : VecField5) (Φ₁ Φ₂ : ℝ → Vec5 → Vec5) (ω₁ ω₂ : ℝ),
        E.asymptotic_end.R_end ≤ R_torus ∧
        IsOpen D_torus ∧ IsConnected D_torus ∧
        D_torus ⊆ timelikeExterior5 E ∧
        IsClosed {x : timelikeExterior5 E | (x : Vec5) ∈ D_torus} ∧
        stationaryCylinder5
          (E.asymptotic_end.ψ_end '' {Y : Vec4 | R_torus < ‖Y‖}) ⊆ D_torus ∧
        ω₁ ≠ 0 ∧ ω₂ ≠ 0 ∧ (∀ q : ℚ, ω₂ ≠ (q : ℝ) * ω₁) ∧
        IsEffectivePeriodicKillingFlowOn5 E.g Z₁ Φ₁ D_torus D_torus D_torus ∧
        IsEffectivePeriodicKillingFlowOn5 E.g Z₂ Φ₂ D_torus D_torus D_torus ∧
        (∀ x ∈ D_torus, lieBracket5 Z₁ Z₂ x = 0) ∧
        (∀ θ₁ θ₂ : ℝ, ∀ x ∈ D_torus,
          Φ₁ θ₁ (Φ₂ θ₂ x) = Φ₂ θ₂ (Φ₁ θ₁ x)) ∧
        (∀ a₀ a₁ a₂ : ℝ,
          (∀ x ∈ D_torus,
            a₀ • timeKillingGen5 x + a₁ • Z₁ x + a₂ • Z₂ x = 0) →
            a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0) ∧
        ∀ x ∈ D_torus,
          K_ext x = c₀ • timeKillingGen5 x + ω₁ • Z₁ x + ω₂ • Z₂ x))

/-! ### 4. Reference 5D Myers–Perry and Emparan–Reall coordinate metrics and `C¹`-shell proximity -/

/-- `C¹`-proximity of two `5D` Lorentzian metrics on the time-zero slice over a spatial shell
`K_shell ⊆ ℝ⁴`. -/
def IsC1CloseOnShell5
    (g₁ g₂ : Sym2Field5) (K_shell : Set Vec4) (δ : ℝ) : Prop :=
  ∀ q ∈ K_shell, ∀ μ ν : Fin 5,
    |g₁ (embed4_5 0 q) μ ν - g₂ (embed4_5 0 q) μ ν| < δ ∧
    ∀ α : Fin 5,
      |pderiv5 α (fun z => g₁ z μ ν) (embed4_5 0 q) -
       pderiv5 α (fun z => g₂ z μ ν) (embed4_5 0 q)| < δ

/-- Standard `5D` Boyer–Lindquist Myers–Perry vacuum black-hole metric
(R. C. Myers and M. J. Perry, *Ann. Physics* **172** (1986), 304–347, eq. (3.15)) in coordinates
`z = (t, φ, ψ, r, θ)`. -/
def myersPerryMetric5 (μ a b : ℝ) : Sym2Field5 :=
  fun z =>
    let r := z 3
    let θ := z 4
    let s2 := Real.sin θ ^ 2
    let c2 := Real.cos θ ^ 2
    let ρ2 := r ^ 2 + a ^ 2 * c2 + b ^ 2 * s2
    let Δ := (r ^ 2 + a ^ 2) * (r ^ 2 + b ^ 2) - μ * r ^ 2
    Matrix.of fun i j =>
      match i, j with
      | 0, 0 => -1 + μ / ρ2
      | 0, 1 => -μ * a * s2 / ρ2
      | 1, 0 => -μ * a * s2 / ρ2
      | 0, 2 => -μ * b * c2 / ρ2
      | 2, 0 => -μ * b * c2 / ρ2
      | 1, 1 => (r ^ 2 + a ^ 2) * s2 + μ * a ^ 2 * s2 ^ 2 / ρ2
      | 1, 2 => μ * a * b * s2 * c2 / ρ2
      | 2, 1 => μ * a * b * s2 * c2 / ρ2
      | 2, 2 => (r ^ 2 + b ^ 2) * c2 + μ * b ^ 2 * c2 ^ 2 / ρ2
      | 3, 3 => r ^ 2 * ρ2 / Δ
      | 4, 4 => ρ2
      | _, _ => 0

/-- Exact factored `g_{ψψ}` numerator polynomial for the `5D` Emparan–Reall black ring after
cancelling `(1 + λ y)` across the ergosurface `1 + λ y = 0`. -/
def emparanReallPsiPoly (ν lam x y : ℝ) : ℝ :=
  (1 + y) *
    ((1 - lam) * (1 - y) * (1 + ν * y) * (1 + lam * y + 2 * lam * (x - y)) +
     lam * (x - y) ^ 2 * (2 * lam - ν * (1 + lam) - ν * (1 - lam) * y))

/-- Standard `5D` balanced Emparan–Reall rotating vacuum black-ring metric
(R. Emparan and H. S. Reall, *Phys. Rev. Lett.* **88** (2002), 101101, `arXiv:hep-th/0110260`,
eqs. (3)–(7), at balance `λ = 2 ν / (1 + ν²)` where conical-regularity periods are
`Δφ = Δψ = 2π √(1 - λ) / (1 - ν)`) in ring coordinates `z = (t, φ, ψ, y, x)`. -/
def emparanReallMetric5 (R ν : ℝ) : Sym2Field5 :=
  fun z =>
    let lam := 2 * ν / (1 + ν ^ 2)
    let C := Real.sqrt (lam * (lam - ν) * (1 + lam) / (1 - lam))
    let y := z 3
    let x := z 4
    let Fy := 1 + lam * y
    let Fx := 1 + lam * x
    let Gy := (1 - y ^ 2) * (1 + ν * y)
    let Gx := (1 - x ^ 2) * (1 + ν * x)
    let pref := R ^ 2 / (x - y) ^ 2
    Matrix.of fun i j =>
      match i, j with
      | 0, 0 => -Fy / Fx
      | 0, 2 => C * R * (1 + y) / Fx
      | 2, 0 => C * R * (1 + y) / Fx
      | 1, 1 => pref * Gx
      | 2, 2 => -pref * emparanReallPsiPoly ν lam x y / ((1 - lam) * Fx)
      | 3, 3 => -pref * Fx / Gy
      | 4, 4 => pref * Fx / Gx
      | _, _ => 0

/-! ### 5. Single headline theorem -/

namespace Claim

/-- **Global Smooth (`C^∞`) Extension of a Rotating Collar Killing Field, `2π`-Periodic `U(1)`
Extraction, and `C¹`-Open Non-Analytic Stability Under an Ergoregion Morse `T`-Conditionally
Pseudoconvex Exhaustion in 5D Vacuum** (advancing S. Hollands, A. Ishibashi, and R. M. Wald,
*Commun. Math. Phys.* **271** (2007), 699–722, `arXiv:gr-qc/0605106`, Theorem 2; S. Hollands and
A. Ishibashi, *Commun. Math. Phys.* **291** (2009), 403–441, `arXiv:0809.2659`, Theorem 2; and
A. D. Ionescu and S. Klainerman, *Surv. Differ. Geom.* **20** (2015), 123–156, `arXiv:1501.01587`,
Theorem 2.4):

1. **Global Smooth Continuation Across Morse Index-`≥ 2` Critical Levels, Disconnected Timelike
   Exteriors, and Codimension-`≥ 2` Axes, Plus `U(1)` / `ℝ × U(1)²` Extraction**: For every smooth
   (`C^∞`) `5D` pure-vacuum (`Ric(g) = 0`) stationary asymptotically flat (`μ > 0`) exterior `E`
   with rotating Killing horizon collar `C` and ergoregion Morse `T`-conditionally pseudoconvex
   exhaustion `(A_axis, h_erg, c_seed)`, `C.K_hor` is automatically non-collinear with `T`, extends
   uniquely to a global smooth Killing field `K_ext` generating a complete isometry flow across
   `D ∪ H⁺`, and yields an effective `2π`-periodic `U(1)` rotational Killing flow (`K_ext = c₀ • T +
   ω₁ • Z_rot` on `D ∪ H⁺`, or two commuting `2π`-periodic `U(1)` flows on the connected asymptotic
   component `D_torus` of `D_timelike`, which equals `D_timelike` whenever `D_timelike` is
   connected).
2. **Unconditional `C¹`-Open Non-Analytic, Non-`T²`-Symmetric Stability**: For every `A_axis = ∅`
   reference sweep `(E_ref, C_ref, h_ref, c_seed)` whose ergoregion lies in a compact shell
   `K_shell = {c_seed ≤ h_ref ≤ c_erg}`, there exists `δ₀ > 0` such that **every** smooth
   (`C^∞`, non-analytic, non-`T²`-symmetric) `5D` stationary vacuum exterior `E` on `E_ref.Q` with
   rotating collar `C` covering `{h_ref < c_seed}`, `IsC1CloseOnShell5 E.g E_ref.g K_shell δ₀`, and
   `E.g(T, T) < 0` on `{h_ref > c_erg}` unconditionally satisfies
   `HasGlobalCollarKillingExtension5 E C`.
3. **Joint Rotating `S³` (5D Kerr–Schild Myers–Perry) and `S¹ × S²` (5D Cartesian Balanced
   Emparan–Reall Black Ring) Realizations**: Explicit witnesses satisfying both (1) and (2) with
   `A_axis = ∅` (all rotation axes included), non-empty ergoregions extending strictly outside
   `W_col`, an explicit interior Morse index-`2` critical point `0 ∈ Q_ring \ W_col_ring` on the
   `S¹ × S²` black ring, and exact metric pullback identities to `myersPerryMetric5 2 1 0` and
   `emparanReallMetric5 1 (1 / 2)`. -/
def global_ergoregion_morse_collar_killing_extension_five_dim : Prop :=
    (∀ (E : FiveDimAsymptoticallyFlatStationaryExterior5)
       (C : RotatingKillingHorizonCollar5 E)
       (A_axis : Set Vec4) (h_erg : Vec4 → ℝ) (c_seed : ℝ),
        IsErgoregionMorsePseudoconvexExhaustion5 E C A_axis h_erg c_seed →
          HasGlobalCollarKillingExtension5 E C) ∧
    (∀ (E_ref : FiveDimAsymptoticallyFlatStationaryExterior5)
       (C_ref : RotatingKillingHorizonCollar5 E_ref)
       (h_ref : Vec4 → ℝ) (c_seed c_erg : ℝ),
        IsErgoregionMorsePseudoconvexExhaustion5 E_ref C_ref ∅ h_ref c_seed →
        c_seed ≤ c_erg →
        (∀ q ∈ E_ref.Q, c_erg < h_ref q →
          quadForm5 (E_ref.g (embed4_5 0 q)) (timeKillingGen5 (embed4_5 0 q)) < 0) →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ (E : FiveDimAsymptoticallyFlatStationaryExterior5)
            (C : RotatingKillingHorizonCollar5 E),
            E.Q = E_ref.Q →
            {q ∈ E.Q | h_ref q < c_seed} ⊆ C.W_col →
            IsC1CloseOnShell5 E.g E_ref.g
              {q ∈ E_ref.Q | c_seed ≤ h_ref q ∧ h_ref q ≤ c_erg} δ₀ →
            (∀ q ∈ E.Q, c_erg < h_ref q →
              quadForm5 (E.g (embed4_5 0 q)) (timeKillingGen5 (embed4_5 0 q)) < 0) →
              HasGlobalCollarKillingExtension5 E C) ∧
    (∃ (E_S3 : FiveDimAsymptoticallyFlatStationaryExterior5)
       (C_S3 : RotatingKillingHorizonCollar5 E_S3)
       (h_S3 : Vec4 → ℝ) (c_seed_S3 c_erg_S3 : ℝ) (Φ_MP : Vec5 → Vec5),
        E_S3.horizonSection3 =
          {q : Vec4 | (q 0 ^ 2 + q 1 ^ 2) / 2 + q 2 ^ 2 + q 3 ^ 2 = 1} ∧
        E_S3.Q =
          {q : Vec4 | 1 < (q 0 ^ 2 + q 1 ^ 2) / 2 + q 2 ^ 2 + q 3 ^ 2} ∧
        IsErgoregionMorsePseudoconvexExhaustion5 E_S3 C_S3 ∅ h_S3 c_seed_S3 ∧
        c_seed_S3 ≤ c_erg_S3 ∧
        (∃ q_erg ∈ E_S3.Q \ C_S3.W_col,
          0 < quadForm5 (E_S3.g (embed4_5 0 q_erg)) (timeKillingGen5 (embed4_5 0 q_erg))) ∧
        (∀ q ∈ E_S3.Q, c_erg_S3 < h_S3 q →
          quadForm5 (E_S3.g (embed4_5 0 q)) (timeKillingGen5 (embed4_5 0 q)) < 0) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ_MP
          {z : Vec5 | 1 < z 3 ∧ z 4 ∈ Ioo (0 : ℝ) (Real.pi / 2)} ∧
        (∀ z : Vec5, 1 < z 3 → z 4 ∈ Ioo (0 : ℝ) (Real.pi / 2) →
          Φ_MP z ∈ stationaryCylinder5 E_S3.Q ∧
          (jacobianMat5 Φ_MP z).det ≠ 0 ∧
          pullbackSym2_5 Φ_MP E_S3.g z = myersPerryMetric5 2 1 0 z)) ∧
    (∃ (E_ring : FiveDimAsymptoticallyFlatStationaryExterior5)
       (C_ring : RotatingKillingHorizonCollar5 E_ring)
       (h_ring : Vec4 → ℝ) (c_seed_ring c_erg_ring : ℝ) (Φ_ER : Vec5 → Vec5),
        E_ring.horizonSection3 =
          {q : Vec4 | (1 + ‖q‖ ^ 2) ^ 2 - (16 / 3 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) = 0} ∧
        E_ring.Q =
          {q : Vec4 | 0 < (1 + ‖q‖ ^ 2) ^ 2 - (16 / 3 : ℝ) * (q 0 ^ 2 + q 1 ^ 2)} ∧
        IsErgoregionMorsePseudoconvexExhaustion5 E_ring C_ring ∅ h_ring c_seed_ring ∧
        c_seed_ring ≤ c_erg_ring ∧
        (∃ q_erg ∈ E_ring.Q \ C_ring.W_col,
          0 < quadForm5 (E_ring.g (embed4_5 0 q_erg)) (timeKillingGen5 (embed4_5 0 q_erg))) ∧
        ((0 : Vec4) ∈ E_ring.Q \ C_ring.W_col ∧
          c_seed_ring < h_ring 0 ∧ h_ring 0 < c_erg_ring ∧
          IsSpatialCriticalPoint4 h_ring 0 ∧
          IsNondegenerateMorseIndexGeTwo4 h_ring 0) ∧
        (∀ q ∈ E_ring.Q, c_erg_ring < h_ring q →
          quadForm5 (E_ring.g (embed4_5 0 q)) (timeKillingGen5 (embed4_5 0 q)) < 0) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ_ER
          {z : Vec5 | z 3 ∈ Ioo (-2 : ℝ) (-1) ∧ z 4 ∈ Ioo (-1 : ℝ) 1} ∧
        (∀ z : Vec5, z 3 ∈ Ioo (-2 : ℝ) (-1) → z 4 ∈ Ioo (-1 : ℝ) 1 →
          Φ_ER z ∈ stationaryCylinder5 E_ring.Q ∧
          (jacobianMat5 Φ_ER z).det ≠ 0 ∧
          pullbackSym2_5 Φ_ER E_ring.g z = emparanReallMetric5 1 (1 / 2) z))

end Claim

end TruthMines.Results.FiveDimGlobalHawkingRigidity

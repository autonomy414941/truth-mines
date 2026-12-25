module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# `C²` Characteristic Gluing to Subextremal Rotating Kerr Event Horizons (`0 ≤ |a_f| < M_f`)

Self-contained four-dimensional differential-geometric specification on `ℝ⁴`
(`Vec4 := EuclideanSpace ℝ (Fin 4)`) for non-perturbative, non-axisymmetric **`C²` characteristic
gluing** (realized by a `C^k` (`k ≥ 4`) ambient 4D Lorentzian double-null metric satisfying
`Ric(g) = 0` and `∇Ric(g) = 0` along the outgoing null hypersurface `ℋ ≅ [v₁, v₃] × S²`, with full
4D spacetime metric two-jet matching `j ∈ {0, 1, 2}` at both ends) from any exterior
Boyer–Lindquist coordinate sphere `S₁ = {t = t₁, r = r₁}` of a Kerr, Schwarzschild, or flat
Minkowski spacetime (`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`) to an event-horizon sphere
`S₃ = {v_K = v₃, r = r_+(M_f, a_f)}` of a subextremal rotating Kerr black hole of prescribed
dimensionless spin `χ_f = a_f / M_f ∈ (-1, 1)` (`0 ≤ |a_f| < M_f`) and sufficiently large final
mass `M_f ≥ M₀(k, M₁, a₁, r₁, χ_f)`:

* **External problem (verbatim quote and exact covered subcase)**: Christoph Kehle and Ryan Unger,
  *Event horizon gluing and black hole formation in vacuum: the very slowly rotating case*,
  *Adv. Math.* **452** (2024), Paper No. 109816 (`arXiv:2304.08455`, **Conjecture 1**, p. 7):
  > *"Conjecture 1. The Schwarzschild symmetry sphere of mass `M_i` and radius `R_i` can be
  > characteristically glued to any non-antitrapped Kerr coordinate sphere with radius
  > `R_f ≫ R_i` in a Kerr solution with mass `M_f ≫ M_i` and specific angular momentum
  > `0 ≤ |a_f| ≤ M_f`."*
  `Claim.subextremal_kerr_event_horizon_characteristic_gluing` addresses **only the subextremal
  event-horizon target subcase `R_f = r_+(M_f, a_f)`, `0 ≤ |a_f| < M_f`** (`a_f = χ_f M_f`,
  `|χ_f| < 1`, for all `M_f ≥ M₀(k, M₁, a₁, r₁, χ_f)`), generalized at the initial end from
  Schwarzschild symmetry spheres to arbitrary exterior Kerr, Schwarzschild, or flat Minkowski
  Boyer–Lindquist spheres (`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`, including `M₁ = a₁ = 0`).
  Non-horizon interior or exterior target radii `R_f ≠ r_+(M_f, a_f)` are not treated here;
  degenerate extremal horizon targets `|a_f| = M_f` were resolved separately by Stefan Czimek
  (`arXiv:2610.35836`, Oct 2026, Theorem A & Theorem 1.1, p. 4: *"Target spheres in sub-extremal
  Kerr, `|a_f| < M_f`, are not treated here"*; in Kehle–Unger's perturbative slow-rotation regime
  `0 ≤ |a_f| / M_f ≤ a₀ ≪ 1`, Remark 1.3 notes that closeness to an exact symmetry sphere at the
  initial end is `"limited by the size of a/M"`).
* **Global two-chart `S²` stereographic atlas and certified 4D Kerr model fidelity**: Both the
  ambient double-null neighborhoods `U true, U false ⊆ ℝ_u × ℝ_v × ℝ²_{X, Y}` covering
  `ℋ_± = {u = 0, v ∈ [v₁, v₃], X² + Y² < 4}` (which cover `S²` completely with wide equatorial
  overlap `{1/4 < X² + Y² < 4}`) and the general 4D ingoing Kerr metric family
  `kerrIngoingPolarMetric4 isNorth M a` (`0 ≤ M`, `|a| ≤ M`, reducing at `M = a = 0` to flat 4D
  Minkowski `-dv² + 2 dv dr + 4 r² / (1 + X² + Y²)² (dX² + dY²)` and at `a = 0` to ingoing
  Eddington–Finkelstein Schwarzschild) are division-free and smooth across both the North
  (`isNorth = true`) and South (`isNorth = false`) poles `(X, Y) = (0, 0)` of `S²`. Rather than
  treating `kerrSurfaceGravity` as an untied algebraic formula, the target predicate
  `IsSubextremalKerrTargetHorizon4 M_f a_f` directly certifies in 4D coordinate geometry that
  `kerrIngoingPolarMetric4` is `C^∞`, Lorentzian of signature `(-, +, +, +)`, transition-compatible
  across `S²`, and Ricci-flat (`ricci4 = 0`) on `{r > 0}`, and that `horizonKillingPolarVec4 M_f a_f`
  (`ξ_ℋ = ∂_v + Ω_ℋ ∂_φ`) is a 4D Killing vector field on `{r > 0}` which along `{r = r_+(M_f, a_f)}`
  is everywhere null and satisfies the true 4D Levi-Civita geometric surface-gravity equation
  `∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ` with `κ_ℋ = kerrSurfaceGravity M_f a_f > 0`.
* **Regularity framing and external off-hypersurface slab evolution**: Along `ℋ = {u = 0}`, all 10
  components of `ricci4` and all 40 components of `covDerivRicci4` vanish identically, while near
  `v₁` and `v₃` all spacetime Fréchet derivatives `iteratedFDeriv ℝ j` up to order `j ≤ 2` match
  orientation-preserving `C^k` diffeomorphism pullbacks of `kerrIngoingPolarMetric4 b M₁ a₁` and
  `kerrIngoingPolarMetric4 b M_f a_f`. This formulates **`C²` characteristic gluing** with `C^k`
  tangential regularity (comparable to the `C²_u C^k_v` sphere-data regularity class of Kehle–Unger
  Theorem B), realized by a `C^k` ambient 4D double-null metric along `{u = 0}`. Off `{u = 0}`, `g`
  is an ambient `C^k` double-null metric realizing the solved hypersurface 3-jet rather than an
  off-hypersurface vacuum spacetime; local 4D Einstein vacuum slab evolution from matched
  characteristic initial data is governed externally by Jonathan Luk (*Int. Math. Res. Not. IMRN*
  (2012), no. 20, 4625–4678, `arXiv:1107.0898`, Theorem 1) with zero external axioms in Lean.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real Set
open scoped ContDiff

namespace TruthMines.Results.SubextremalKerrHorizonGluing

/-! ### 1. Four-dimensional Lorentzian Einstein vacuum geometry and Levi-Civita connections -/

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Explicit constructor `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x₀, x₁, x₂, x₃]

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁴`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Covariant `(0, 2)` tensor field on `ℝ⁴` represented by its `4 × 4` matrix components. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Vector field on `ℝ⁴`. -/
abbrev VecField4 : Type := Vec4 → Vec4

/-- Bilinear form `u^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def bilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * v ν

/-- Quadratic form `v^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : ℝ :=
  bilinForm4 M v v

/-- Exact 4D Lorentzian metric condition of signature `(-, +, +, +) = (1, 3)`: `M` is symmetric
with `det M < 0`, admits a timelike vector `t`, and is strictly positive-definite on a 3D
spacelike subspace `span{e₁, e₂, e₃}` (ruling out signatures `(3, 1)` and `(2, 2)` by
Sylvester's law of inertia). -/
structure IsLorentzianMatrix4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isSymm : M.IsSymm
  det_neg : M.det < 0
  timelike_exists : ∃ t : Vec4, quadForm4 M t < 0
  spacelike3_exists : ∃ e₁ e₂ e₃ : Vec4,
    ∀ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) →
      0 < quadForm4 M (c₁ • e₁ + c₂ • e₂ + c₃ • e₃)

/-- Pointwise 4D Lorentzian metric of signature `(-, +, +, +)` on `Ω ⊆ ℝ⁴`. -/
def IsLorentzianMetric4 (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, IsLorentzianMatrix4 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of a 4D metric `g`. -/
def christoffel4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
    (pderiv4 μ (fun z => g z ν ρ) x +
     pderiv4 ν (fun z => g z μ ρ) x -
     pderiv4 ρ (fun z => g z μ ν) x)

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of a 4D metric `g`. -/
def riemann4 (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => christoffel4 g z σ ν ρ) x -
  pderiv4 ν (fun z => christoffel4 g z σ μ ρ) x +
  ∑ lam : Fin 4,
    (christoffel4 g x σ μ lam * christoffel4 g x lam ν ρ -
     christoffel4 g x σ ν lam * christoffel4 g x lam μ ρ)

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of a 4D metric `g`. -/
def ricci4 (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, riemann4 g x σ μ σ ν

/-- Levi-Civita covariant derivative `(∇_α Ric)_{μν}(x)` of the 4D Ricci tensor `ricci4 g`.
Along an outgoing null hypersurface `{u = 0}` in double-null gauge, vanishing of `ricci4 g` and
`covDerivRicci4 g` encodes both the 10-component tangential/transversal 4D Einstein vacuum null
structure equations and the incoming null Bianchi transport hierarchy (including `D̂(Ω⁻² α_bar)`). -/
def covDerivRicci4 (g : Sym2Field4) (x : Vec4) (α μ ν : Fin 4) : ℝ :=
  pderiv4 α (fun z => ricci4 g z μ ν) x -
    (∑ lam : Fin 4, christoffel4 g x lam α μ * ricci4 g x lam ν) -
    (∑ lam : Fin 4, christoffel4 g x lam α ν * ricci4 g x μ lam)

/-- Levi-Civita covariant directional derivative `(∇_X Y)^σ(x) = X^μ ∂_μ Y^σ + Γ^σ_{μν}(x) X^μ Y^ν`
of a 4D vector field `Y` along `X` with respect to `g`. -/
def covDerivVec4 (g : Sym2Field4) (X Y : Vec4 → Vec4) (x : Vec4) : Vec4 :=
  WithLp.toLp 2 fun σ : Fin 4 =>
    (∑ μ : Fin 4, X x μ * pderiv4 μ (fun w => Y w σ) x) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ μ ν * X x μ * Y x ν)

/-- `4 × 4` Jacobian matrix `J_{m, a}(x) = ∂_a Φ^m(x)` of a map `Φ : ℝ⁴ → ℝ⁴`. -/
def jacobianMat4 (Φ : Vec4 → Vec4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m a => pderiv4 a (fun z => Φ z m) x

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J(x)ᵀ T(Φ(x)) J(x)`. -/
def pullbackSym2_4 (Φ : Vec4 → Vec4) (T : Sym2Field4) : Sym2Field4 :=
  fun x => (jacobianMat4 Φ x).transpose * T (Φ x) * jacobianMat4 Φ x

/-- Exact `C^∞` 4D pure-vacuum (`Λ = 0`) Einstein equations `Ric(g) = 0` on an open domain
`Ω ⊆ ℝ⁴`. -/
structure SatisfiesEinsteinVacuum4 (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  isOpen_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric4 g Ω
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 4, ricci4 g x μ ν = 0

/-- Lie derivative `(ℒ_K g)_{μν}(x) = K^σ ∂_σ g_{μν} + g_{σν} ∂_μ K^σ + g_{μσ} ∂_ν K^σ`. -/
def lieDerivMetric4 (K : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (∑ σ : Fin 4, K x σ * pderiv4 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => K z σ) x) +
  (∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => K z σ) x)

/-- `K` is a Killing vector field of `g` on `Ω` (`ℒ_K g = 0`). -/
def IsKillingField4 (K : VecField4) (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, ∀ μ ν : Fin 4, lieDerivMetric4 K g x μ ν = 0

/-! ### 2. Global two-chart `S²` stereographic Kerr geometry and certified Killing horizon data -/

/-- North (`+1`) or South (`-1`) stereographic chart sign on `S²`. -/
def poleSign (isNorth : Bool) : ℝ :=
  if isNorth then 1 else -1

/-- Stereographic cosine-colatitude `y_±(X, Y) = ±(1 - (X² + Y²)) / (1 + X² + Y²)`. -/
def stereoY (isNorth : Bool) (X Y : ℝ) : ℝ :=
  poleSign isNorth * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))

/-- 4D stereographic transition diffeomorphism
`Θ(x₀, x₁, X, Y) = (x₀, x₁, X / (X² + Y²), Y / (X² + Y²))` between North and South charts on
`{z ∈ ℝ⁴ | (z 2)² + (z 3)² ≠ 0}` (covering `S²` completely via `{X² + Y² < 4}` in both charts with
equatorial overlap `{1/4 < X² + Y² < 4}`). -/
def stereoTransition4 (z : Vec4) : Vec4 :=
  let ρ2 := (z 2) ^ 2 + (z 3) ^ 2
  mkVec4 (z 0) (z 1) (z 2 / ρ2) (z 3 / ρ2)

/-- Half-turn rotation `R_π : (x₀, x₁, X, Y) ↦ (x₀, x₁, -X, -Y)` (`φ ↦ φ + π`) about the symmetry
axis in North and South stereographic charts. -/
def halfTurnPolar4 (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (-z 2) (-z 3)

/-- Kerr outer event-horizon radius `r_+(M, a) = M + √(M² - a²)`. -/
def kerrOuterHorizonRadius (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Kerr event-horizon angular velocity `Ω_ℋ(M, a) = a / (2 M r_+(M, a))`. -/
def kerrHorizonAngularVelocity (M a : ℝ) : ℝ :=
  a / (2 * M * kerrOuterHorizonRadius M a)

/-- Kerr event-horizon surface gravity `κ_ℋ(M, a) = √(M² - a²) / (2 M r_+(M, a))`. -/
def kerrSurfaceGravity (M a : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * kerrOuterHorizonRadius M a)

/-- Kerr polynomial `Σ(a, r, y) = r² + a² y²`. -/
def kerrSigma (a r y : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * y ^ 2

/-- Kerr horizon function `Δ(M, a, r) = r² - 2 M r + a²`. -/
def kerrDelta (M a r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2

/-- Global division-free North (`isNorth = true`) and South (`isNorth = false`) 4D stereographic
polar ingoing Kerr metric in `(v_K, r, X, Y)` coordinates across both poles `(X, Y) = (0, 0)` of
`S²` (`0 ≤ M`, `|a| ≤ M`, reducing at `M = a = 0` to flat 4D Minkowski
`-dv² + 2 dv dr + 4 r² / (1 + X² + Y²)² (dX² + dY²)` and at `a = 0` to ingoing Eddington–Finkelstein
Schwarzschild). -/
def kerrIngoingPolarMetric4 (isNorth : Bool) (M a : ℝ) (z : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := z 1
  let X := z 2
  let Y := z 3
  let ρ2 := X ^ 2 + Y ^ 2
  let p := 1 + ρ2
  let ε := poleSign isNorth
  let y := stereoY isNorth X Y
  let sig := kerrSigma a r y
  let F00 := -(1 - 2 * M * r / sig)
  let F01 := (1 : ℝ)
  let F11 := (0 : ℝ)
  let F02 := (0 : ℝ)
  let H03 := -2 * M * a * r / sig
  let H13 := -a
  let H23 := (0 : ℝ)
  let H33 := ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) / sig
  let Qpos := -((1 + y) * a ^ 2 * (sig + 2 * M * r)) / sig
  let Qneg := -((1 - y) * a ^ 2 * (sig + 2 * M * r)) / sig
  let Q := if isNorth then Qpos else Qneg
  let g02 := (-4 * ε * X * F02 - 4 * Y * H03) / p ^ 2
  let g03 := (-4 * ε * Y * F02 + 4 * X * H03) / p ^ 2
  let g12 := -4 * Y * H13 / p ^ 2
  let g13 := 4 * X * H13 / p ^ 2
  let g22 := (4 / p ^ 2) * (H33 + (2 * X ^ 2 / p) * Q) +
    (32 * ε * X * Y / p ^ 4) * H23
  let g23 := (8 * X * Y / p ^ 3) * Q -
    (16 * ε * (X ^ 2 - Y ^ 2) / p ^ 4) * H23
  let g33 := (4 / p ^ 2) * (H33 + (2 * Y ^ 2 / p) * Q) -
    (32 * ε * X * Y / p ^ 4) * H23
  !![F00, F01, g02, g03;
     F01, F11, g12, g13;
     g02, g12, g22, g23;
     g03, g13, g23, g33]

/-- Exterior/horizon open coordinate domain `{z = (v_K, r, X, Y) ∈ ℝ⁴ | r > 0}` on which
`Σ = r² + a² y_±² > 0` across both stereographic charts for all `(M, a)`. -/
def kerrPositiveRadiusDomain4 : Set Vec4 :=
  {z : Vec4 | 0 < z 1}

/-- Horizon Killing generator `ξ_ℋ = ∂_{v_K} + Ω_ℋ(M, a) ∂_φ` in stereographic polar coordinates
(`∂_φ = -Y ∂_X + X ∂_Y`). -/
def horizonKillingPolarVec4 (M a : ℝ) : VecField4 :=
  fun z => mkVec4 1 0 (-kerrHorizonAngularVelocity M a * z 3)
    (kerrHorizonAngularVelocity M a * z 2)

/-- Four-dimensional differential-geometric model-fidelity certification for a subextremal Kerr
target event horizon `{r = r_+(M, a)}` on `kerrPositiveRadiusDomain4 = {r > 0}`:
* `kerrIngoingPolarMetric4 b M a` satisfies the exact `C^∞` 4D Lorentzian Einstein vacuum equations
  `SatisfiesEinsteinVacuum4` in both stereographic charts and glues smoothly across `{X² + Y² ≠ 0}`
  via `stereoTransition4`;
* `horizonKillingPolarVec4 M a` (`ξ_ℋ = ∂_{v_K} + Ω_ℋ ∂_φ`) is a 4D Killing vector field on `{r > 0}`
  in both charts;
* along `{r = r_+(M, a)}` across all of `S²` (including both poles `(X, Y) = (0, 0)`), `ξ_ℋ` is
  everywhere null and satisfies the true 4D Levi-Civita geometric surface-gravity equation
  `∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ` with strictly positive surface gravity `0 < kerrSurfaceGravity M a`. -/
structure IsSubextremalKerrTargetHorizon4 (M a : ℝ) : Prop where
  vacuum :
    ∀ b : Bool, SatisfiesEinsteinVacuum4 (kerrIngoingPolarMetric4 b M a) kerrPositiveRadiusDomain4
  transition_compat :
    ∀ z ∈ kerrPositiveRadiusDomain4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
      pullbackSym2_4 stereoTransition4 (kerrIngoingPolarMetric4 false M a) z =
        kerrIngoingPolarMetric4 true M a z
  killing_generator :
    ∀ b : Bool, IsKillingField4 (horizonKillingPolarVec4 M a)
      (kerrIngoingPolarMetric4 b M a) kerrPositiveRadiusDomain4
  positive_surface_gravity :
    0 < kerrSurfaceGravity M a
  horizon_null_generator :
    ∀ (b : Bool) (v X Y : ℝ),
      let z := mkVec4 v (kerrOuterHorizonRadius M a) X Y
      quadForm4 (kerrIngoingPolarMetric4 b M a z) (horizonKillingPolarVec4 M a z) = 0
  geometric_surface_gravity :
    ∀ (b : Bool) (v X Y : ℝ),
      let z := mkVec4 v (kerrOuterHorizonRadius M a) X Y
      covDerivVec4 (kerrIngoingPolarMetric4 b M a)
        (horizonKillingPolarVec4 M a) (horizonKillingPolarVec4 M a) z =
        kerrSurfaceGravity M a • horizonKillingPolarVec4 M a z

/-! ### 3. Two-chart 4D double-null characteristic vacuum bridge and spacetime metric two-jet matching -/

/-- Outgoing characteristic null chart
`ℋ_[v₁, v₃] = {z = (u, v, X, Y) ∈ ℝ⁴ | u = 0 ∧ v ∈ [v₁, v₃] ∧ X² + Y² < 4}` in either stereographic
disk chart on `S²` (covering all of `[v₁, v₃] × S²` across North and South charts with wide
equatorial overlap `{1/4 < X² + Y² < 4}`). -/
def outgoingNullChart4 (v₁ v₃ : ℝ) : Set Vec4 :=
  {z : Vec4 | z 0 = 0 ∧ z 1 ∈ Icc v₁ v₃ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4}

/-- A global two-chart `C^k` 4D Lorentzian double-null characteristic vacuum bridge along
`ℋ ≅ [v₁, v₃] × S²`:
* defined on open neighborhoods `U true, U false ⊆ ℝ⁴_{u, v, X, Y}` containing
  `outgoingNullChart4 v₁ v₃`,
* `C^k` smooth and genuinely 4D Lorentzian (`IsLorentzianMetric4`, signature `(-, +, +, +)`),
* in true double-null gauge (`g_{uu} = g_{uX} = g_{uY} = 0`, `g_{uv} < 0`, and optical incoming
  foliation `(g⁻¹)^{uu} = 0` throughout `U_±`, with vanishing shift `g_{vv} = g_{vX} = g_{vY} = 0`
  on `{u = 0}`),
* smoothly compatible between North and South stereographic charts via `stereoTransition4` across
  `{z ∈ U true | X² + Y² ≠ 0 ∧ stereoTransition4 z ∈ U false}` and invariant under the half-turn
  `R_π` (`halfTurnPolar4`),
* satisfying both `ricci4 (g b) z = 0` (all 10 components of the 4D Einstein vacuum equations) and
  `covDerivRicci4 (g b) z = 0` (all 40 components of `∇Ric = 0`, encoding the incoming null
  Bianchi hierarchy including `D̂(Ω⁻² α_bar)`) everywhere along `outgoingNullChart4 v₁ v₃`. -/
structure CharacteristicVacuumBridge4
    (k : ℕ) (v₁ v₃ : ℝ) (g : Bool → Sym2Field4) (U : Bool → Set Vec4) : Prop where
  lt_ends : v₁ < v₃
  isOpen_domain : ∀ b : Bool, IsOpen (U b)
  contains_chart : ∀ b : Bool, outgoingNullChart4 v₁ v₃ ⊆ U b
  contDiff : ∀ (b : Bool) (μ ν : Fin 4),
    ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) (fun z => g b z μ ν) (U b)
  lorentzian : ∀ b : Bool, IsLorentzianMetric4 (g b) (U b)
  double_null_u : ∀ (b : Bool), ∀ z ∈ U b,
    g b z 0 0 = 0 ∧ g b z 0 2 = 0 ∧ g b z 0 3 = 0 ∧ g b z 0 1 < 0 ∧ (g b z)⁻¹ 0 0 = 0
  double_null_on_H : ∀ (b : Bool), ∀ z ∈ U b, z 0 = 0 →
    g b z 1 1 = 0 ∧ g b z 1 2 = 0 ∧ g b z 1 3 = 0
  transition_compat : ∀ z ∈ U true, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
    stereoTransition4 z ∈ U false →
    pullbackSym2_4 stereoTransition4 (g false) z = g true z
  halfTurn_invariant : ∀ (b : Bool), ∀ z ∈ U b,
    halfTurnPolar4 z ∈ U b ∧
    pullbackSym2_4 halfTurnPolar4 (g b) z = g b z
  ricci_zero_on_H : ∀ (b : Bool), ∀ z ∈ outgoingNullChart4 v₁ v₃,
    ∀ μ ν : Fin 4, ricci4 (g b) z μ ν = 0
  covDerivRicci_zero_on_H : ∀ (b : Bool), ∀ z ∈ outgoingNullChart4 v₁ v₃,
    ∀ α μ ν : Fin 4, covDerivRicci4 (g b) z α μ ν = 0

/-- Full 4D spacetime metric two-jet matching (`j ∈ {0, 1, 2}` Fréchet derivatives in all four
spacetime directions `(u, v, X, Y)`) along an open collar `{u = 0, |v - v₀| < δ, X² + Y² < 4}` of
`ℋ` against a target 4D spacetime metric family `g_target` via orientation-preserving `C^k` local
chart diffeomorphisms `Φ : Bool → Vec4 → Vec4`. -/
structure MatchesMetricTwoJetAlong4
    (k : ℕ) (v₀ δ : ℝ)
    (g g_target : Bool → Sym2Field4)
    (U U_target : Bool → Set Vec4)
    (Φ : Bool → Vec4 → Vec4) : Prop where
  delta_pos : 0 < δ
  collar_subset : ∀ (b : Bool),
    {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ U b
  open_nbhd_diffeo : ∀ (b : Bool), ∃ W : Set Vec4,
    IsOpen W ∧
    {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ W ∧
    W ⊆ U b ∧
    ContDiffOn ℝ ((k : ℕ∞) : WithTop ℕ∞) (Φ b) W ∧
    MapsTo (Φ b) W (U_target b) ∧
    (∀ z ∈ W, 0 < (jacobianMat4 (Φ b) z).det)
  transition_intertwine : ∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ →
    (1 / 4 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2 → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
    Φ false (stereoTransition4 z) = stereoTransition4 (Φ true z)
  twoJet_eq : ∀ (b : Bool), ∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ →
    (z 2) ^ 2 + (z 3) ^ 2 < 4 →
    ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
      iteratedFDeriv ℝ j (fun w => g b w μ ν) z =
        iteratedFDeriv ℝ j (fun w => pullbackSym2_4 (Φ b) (g_target b) w μ ν) z

/-- Target sphere embedding at `v = v₁` onto an exact exterior Boyer–Lindquist coordinate sphere
`{t_BL = t₁, r = r₁}` (`r₁ > r_+(M₁, a₁)`) of `(M₁, a₁)`-Kerr (including Schwarzschild `a₁ = 0` and
flat Minkowski `M₁ = a₁ = 0`) in ingoing Kerr coordinates `(v_K, r, X, Y)` with strictly outgoing
radial generator `∂_v r > 0`. -/
def MapsStartToBoyerLindquistSphere4
    (v₁ vK₁ r₁ : ℝ) (Φ : Bool → Vec4 → Vec4) : Prop :=
  ∀ (b : Bool) (X Y : ℝ), X ^ 2 + Y ^ 2 < 4 →
    let z := mkVec4 0 v₁ X Y
    Φ b z = mkVec4 vK₁ r₁ X Y ∧
    0 < jacobianMat4 (Φ b) z 1 1

/-- Target horizon collar embedding near `v = v₃` onto the future event horizon
`ℋ_f^+ = {r = r_+(M_f, a_f)}` of subextremal `(M_f, a_f)`-Kerr (`0 ≤ |a_f| < M_f`), sending every
cut `{u = 0, v = const}` near `v₃` to `{v_K = v, r = r_+(M_f, a_f)}` with generator pushforward
`(D Φ_±)(∂_v) = ξ_ℋ = horizonKillingPolarVec4 M_f a_f`. -/
def MapsEndToSubextremalKerrHorizon4
    (v₃ δ M_f a_f : ℝ) (Φ : Bool → Vec4 → Vec4) : Prop :=
  let rPlus := kerrOuterHorizonRadius M_f a_f
  ∀ (b : Bool) (v X Y : ℝ), |v - v₃| < δ → X ^ 2 + Y ^ 2 < 4 →
    let z := mkVec4 0 v X Y
    (Φ b z) 0 = v ∧
    (Φ b z) 1 = rPlus ∧
    (v = v₃ → Φ b z = mkVec4 v₃ rPlus X Y) ∧
    (∀ μ : Fin 4, jacobianMat4 (Φ b) z μ 1 = horizonKillingPolarVec4 M_f a_f (Φ b z) μ)

/-- **Headline Claim — `C²` Characteristic Gluing to Subextremal Rotating Kerr Event Horizons
(`R_f = r_+(M_f, a_f)`, `0 ≤ |a_f| < M_f`)**:
For every integer regularity `k ≥ 4`, every initial exterior Kerr, Schwarzschild, or flat
Minkowski Boyer–Lindquist coordinate sphere `(M₁, a₁, vK₁, r₁)` (`0 ≤ M₁`, `|a₁| ≤ M₁`,
`r₁ > r_+(M₁, a₁)`), and every prescribed subextremal final dimensionless spin
`χ_f ∈ (-1, 1)`, there exists a mass threshold `M₀ > 0` such that for every final mass
`M_f ≥ M₀` (`a_f := χ_f * M_f`, `0 ≤ |a_f| < M_f`):
1. both the initial spacetime `kerrIngoingPolarMetric4 b M₁ a₁` and the final subextremal Kerr
   target horizon `(M_f, a_f)` are certified 4D `C^∞` Lorentzian Einstein vacuum metrics on
   `{r > 0}`, with `horizonKillingPolarVec4 M_f a_f` a null Killing generator on `{r = r_+(M_f, a_f)}`
   satisfying the true 4D Levi-Civita geometric surface-gravity law `∇_{ξ_ℋ} ξ_ℋ = κ_ℋ ξ_ℋ` for
   `κ_ℋ = kerrSurfaceGravity M_f a_f > 0` (`IsSubextremalKerrTargetHorizon4 M_f a_f`), and
2. there exist `v₁ < v₃`, `δ > 0`, a global two-chart `C^k` 4D Lorentzian double-null metric bridge
   `(g, U)` satisfying `Ric(g) = 0` and `∇Ric(g) = 0` along `ℋ = outgoingNullChart4 v₁ v₃`
   (`CharacteristicVacuumBridge4 k v₁ v₃ g U`), and orientation-preserving `C^k` local chart
   diffeomorphisms `Φ₁, Φ₃` matching the full 4D spacetime metric two-jets (`j ≤ 2`) of `(M₁, a₁)`
   at `S₁ = {v_K = vK₁, r = r₁}` (`∂_v r > 0`) and of `(M_f, a_f)` along the event horizon
   `{r = r_+(M_f, a_f)}` near `v₃`.

**Scope and external slab evolution note**: This settles the subextremal event-horizon target
subcase (`R_f = r_+(M_f, a_f)`, `0 ≤ |a_f| < M_f`) of Kehle–Unger (*Adv. Math.* **452** (2024),
Conjecture 1, p. 7) at the level of `C²` characteristic initial data (`C^k` tangentially along
`ℋ`, comparable to `C²_u C^k_v` in Kehle–Unger Theorem B); non-horizon target radii `R_f ≠ r_+`
are not treated here, and local off-hypersurface 4D Einstein vacuum slab evolution from matched
characteristic data is governed externally by Luk (*IMRN* 2012, Theorem 1). -/
def Claim.subextremal_kerr_event_horizon_characteristic_gluing : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
  ∀ (M₁ a₁ vK₁ r₁ χ_f : ℝ),
    0 ≤ M₁ → |a₁| ≤ M₁ → kerrOuterHorizonRadius M₁ a₁ < r₁ → |χ_f| < 1 →
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (M_f : ℝ), M₀ ≤ M_f →
        let a_f := χ_f * M_f
        (∀ b : Bool,
          SatisfiesEinsteinVacuum4 (kerrIngoingPolarMetric4 b M₁ a₁) kerrPositiveRadiusDomain4) ∧
        (∀ z ∈ kerrPositiveRadiusDomain4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
          pullbackSym2_4 stereoTransition4 (kerrIngoingPolarMetric4 false M₁ a₁) z =
            kerrIngoingPolarMetric4 true M₁ a₁ z) ∧
        IsSubextremalKerrTargetHorizon4 M_f a_f ∧
        ∃ (v₁ v₃ δ : ℝ)
          (g : Bool → Sym2Field4)
          (U : Bool → Set Vec4)
          (Φ₁ Φ₃ : Bool → Vec4 → Vec4),
          CharacteristicVacuumBridge4 k v₁ v₃ g U ∧
          MatchesMetricTwoJetAlong4 k v₁ δ g
            (fun b => kerrIngoingPolarMetric4 b M₁ a₁) U
            (fun _ => kerrPositiveRadiusDomain4) Φ₁ ∧
          MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁ ∧
          MatchesMetricTwoJetAlong4 k v₃ δ g
            (fun b => kerrIngoingPolarMetric4 b M_f a_f) U
            (fun _ => kerrPositiveRadiusDomain4) Φ₃ ∧
          MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f Φ₃

end TruthMines.Results.SubextremalKerrHorizonGluing

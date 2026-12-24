module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import TruthMines.BlackHoleUniqueness.DifferentialBianchi4

/-!
# Complex Self-Dual Mars–Simon Geometry and Stationary Vacuum Exterior Domains

Core definitions for global smooth (`C^∞`, non-analytic) 4D stationary pure-vacuum (`Ric(g) = 0`,
`Λ = 0`) Mars–Simon Kerr exterior isometric rigidity across the full closed rotating parameter
range `0 < |a| ≤ M` (including extremal Kerr `|a| = M > 0`), building directly on
`TruthMines.BlackHoleUniqueness` (`Defs`, `Calculus4`, `DifferentialBianchi4`):

* Exact 4D Lorentzian volume form `volumeForm4`, Killing 2-form `F_{αβ} = D_α T_β`, complex
  self-dual Killing 2-form `ℱ_{αβ} = F_{αβ} + i (*F)_{αβ}` (`*ℱ = -i ℱ`) and scalar invariant
  `ℱ² = ℱ_{αβ} ℱ^{αβ}`, complex self-dual Riemann/Weyl curvature `ℛ_{αβμν} = R_{αβμν} + i (*R)_{αβμν}`,
  self-dual metric projector `ℐ_{αβμν}`, and the Mars–Simon tensor
  `𝒮_{αβμν} = ℛ_{αβμν} + 6 (1 - σ)⁻¹ (ℱ_{αβ} ℱ_{μν} - (1/3) ℱ² ℐ_{αβμν})`.
* Global Cartesian Kerr–Schild Kerr exterior domains `kerrExteriorDomain4 M a` (`r_KS > r_+`) and
  metrics `kerrSchildKerrMetric4 M a` uniformly covering subextremal (`0 < |a| < M`) and extremal
  (`|a| = M > 0`) rotating black holes without horizon-pole, ergosurface, or axis coordinate
  singularities.
* `StationaryVacuumMarsSimonExterior4` and `GlobalKerrExteriorIsometry4`, imposing zero real
  analyticity, zero bifurcate-sphere (`S₀`), and zero prior axisymmetry hypotheses.
-/

@[expose] public section

noncomputable section

open Complex Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.ExtremalMarsSimonRigidity

open TruthMines.BlackHoleUniqueness

/-! ### 1. Spatial product projections, Lie brackets, and stationary/axial vector fields -/

/-- Three-dimensional spatial coordinate space `ℝ³`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Explicit constructor `(q₀, q₁, q₂) ∈ ℝ³`. -/
def mkVec3 (q₀ q₁ q₂ : ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![q₀, q₁, q₂]

/-- Spatial projection `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃) ∈ ℝ³`. -/
def spatialProj4 (x : Vec4) : Vec3 :=
  mkVec3 (x 1) (x 2) (x 3)

/-- Spacetime point `(t, q₀, q₁, q₂) ∈ ℝ⁴` from time `t ∈ ℝ` and spatial point `q ∈ ℝ³`. -/
def spacetimePoint4 (t : ℝ) (q : Vec3) : Vec4 :=
  mkVec4 t (q 0) (q 1) (q 2)

/-- Stationary product cylinder `ℝ × W ⊆ ℝ⁴` over `W ⊆ ℝ³`. -/
def stationaryCylinder4 (W : Set Vec3) : Set Vec4 :=
  {x : Vec4 | spatialProj4 x ∈ W}

/-- Canonical stationary vector field `T = ∂₀ = e₀` on `ℝ⁴`. -/
def stationaryVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Canonical Cartesian rotational Killing generator `Z_KS = -x₂ ∂₁ + x₁ ∂₂` on `ℝ⁴`. -/
def kerrAxialVec4 : VecField4 :=
  fun x => mkVec4 0 (-x 2) (x 1) 0

/-- Lie bracket `[X, Y]^μ(x) = ∑_ν (X^ν ∂_ν Y^μ - Y^ν ∂_ν X^μ)` of two vector fields on `ℝ⁴`. -/
def lieBracket4 (X Y : VecField4) (x : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    ∑ ν : Fin 4,
      (X x ν * pderiv4 ν (fun z => Y z μ) x -
       Y x ν * pderiv4 ν (fun z => X z μ) x)

/-! ### 2. Complex self-dual Killing 2-form, self-dual Weyl curvature, and Mars–Simon tensor -/

/-- Alternating 4D Levi-Civita permutation symbol `[α β γ δ] ∈ {-1, 0, +1}` with `[0 1 2 3] = +1`. -/
def leviCivita4 (α β γ δ : Fin 4) : ℝ :=
  (((β.1 : ℝ) - α.1) * ((γ.1 : ℝ) - α.1) * ((δ.1 : ℝ) - α.1) *
   ((γ.1 : ℝ) - β.1) * ((δ.1 : ℝ) - β.1) * ((δ.1 : ℝ) - γ.1)) / 12

/-- Metric 4D volume form `ε_{αβγδ}(x) = √(-det g(x)) [α β γ δ]`. -/
def volumeForm4 (g : Sym2Field4) (x : Vec4) (α β γ δ : Fin 4) : ℝ :=
  Real.sqrt (-(g x).det) * leviCivita4 α β γ δ

/-- Metric-lowered 1-form `(X^♭)_β(x) = ∑_σ g_{βσ}(x) X^σ(x)` of a vector field `X`. -/
def covectorLower4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (β : Fin 4) : ℝ :=
  ∑ σ : Fin 4, g x β σ * X x σ

/-- Covariant derivative `D_α X_β(x) = ∂_α X_β(x) - ∑_ρ Γ^ρ_{αβ}(x) X_ρ(x)` of `X^♭`
(the Killing 2-form `F_{αβ}` when `X` is a Killing vector field). -/
def covDerivCovec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α β : Fin 4) : ℝ :=
  pderiv4 α (fun z => covectorLower4 g X z β) x -
    ∑ ρ : Fin 4, christoffel4 g x ρ α β * covectorLower4 g X x ρ

/-- Hodge dual `(*F)_{αβ}(x) = (1/2) ∑_{γ,δ,μ,ν} ε_{αβγδ}(x) g^{γμ}(x) g^{δν}(x) F_{μν}(x)`
of a covariant 2-form `F`. -/
def hodgeDualTwoForm4 (g : Sym2Field4) (F : Vec4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    volumeForm4 g x α β γ δ * (g x)⁻¹ γ μ * (g x)⁻¹ δ ν * F x μ ν

/-- Complex self-dual Killing 2-form `ℱ_{αβ}(x) = F_{αβ}(x) + i (*F)_{αβ}(x)` (`*ℱ = -i ℱ`),
where `F_{αβ} = D_α X_β` (cf. Mars 1999, §2; Ionescu–Klainerman 2009, eq. `(4.15)`). -/
def selfDualKillingForm4 (g : Sym2Field4) (X : VecField4)
    (x : Vec4) (α β : Fin 4) : ℂ :=
  (covDerivCovec4 g X x α β : ℂ) +
    Complex.I * (hodgeDualTwoForm4 g (covDerivCovec4 g X) x α β : ℂ)

/-- Complex self-dual Killing scalar `ℱ²(x) = ∑_{α,β,μ,ν} g^{αμ}(x) g^{βν}(x) ℱ_{αβ}(x) ℱ_{μν}(x)`. -/
def selfDualKillingSq4 (g : Sym2Field4) (X : VecField4) (x : Vec4) : ℂ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    ((g x)⁻¹ α μ : ℂ) * ((g x)⁻¹ β ν : ℂ) *
      selfDualKillingForm4 g X x α β * selfDualKillingForm4 g X x μ ν

/-- Fully lowered `(0, 4)` Riemann tensor `R_{αβμν}(x) = ∑_σ g_{ασ}(x) R^σ_{βμν}(x)`. -/
def riemannLow4 (g : Sym2Field4) (x : Vec4) (α β μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, g x α σ * riemann4 g x σ β μ ν

/-- Right Hodge dual `(*R)_{αβμν}(x) = (1/2) ∑_{γ,δ,ρ,σ} ε_{μνγδ}(x) g^{γρ}(x) g^{δσ}(x) R_{αβρσ}(x)`. -/
def hodgeDualRiemannLow4 (g : Sym2Field4) (x : Vec4) (α β μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    volumeForm4 g x μ ν γ δ * (g x)⁻¹ γ ρ * (g x)⁻¹ δ σ * riemannLow4 g x α β ρ σ

/-- Complex self-dual Riemann (Weyl, in pure vacuum) tensor `ℛ_{αβμν}(x) = R_{αβμν} + i (*R)_{αβμν}`
(Ionescu–Klainerman 2009, eq. `(4.20)`). -/
def selfDualRiemann4 (g : Sym2Field4) (x : Vec4) (α β μ ν : Fin 4) : ℂ :=
  (riemannLow4 g x α β μ ν : ℂ) + Complex.I * (hodgeDualRiemannLow4 g x α β μ ν : ℂ)

/-- Complex self-dual metric projector
`ℐ_{αβμν}(x) = (1/4) (g_{αμ} g_{βν} - g_{αν} g_{βμ} + i ε_{αβμν})`
(Ionescu–Klainerman 2009, eq. `(4.21)`). -/
def selfDualProjector4 (g : Sym2Field4) (x : Vec4) (α β μ ν : Fin 4) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) *
    (((g x α μ * g x β ν - g x α ν * g x β μ : ℝ) : ℂ) +
      Complex.I * (volumeForm4 g x α β μ ν : ℂ))

/-- Auxiliary algebraic self-dual Weyl field
`𝒬_{αβμν}(x) = (1 - σ(x))⁻¹ (ℱ_{αβ}(x) ℱ_{μν}(x) - (1/3) ℱ²(x) ℐ_{αβμν}(x))`
associated to `(g, T, σ)` (Mars 1999; Ionescu–Klainerman 2009, eq. `(4.27)`). -/
def marsSimonQ4 (g : Sym2Field4) (σ : Vec4 → ℂ) (x : Vec4) (α β μ ν : Fin 4) : ℂ :=
  (1 - σ x)⁻¹ *
    (selfDualKillingForm4 g stationaryVec4 x α β *
       selfDualKillingForm4 g stationaryVec4 x μ ν -
     ((1 / 3 : ℝ) : ℂ) * selfDualKillingSq4 g stationaryVec4 x *
       selfDualProjector4 g x α β μ ν)

/-- **The Mars–Simon self-dual Weyl tensor**
`𝒮_{αβμν}(x) = ℛ_{αβμν}(x) + 6 𝒬_{αβμν}(x)` (Mars 1999, eq. `(15)`;
Ionescu–Klainerman 2009, Definition 4.3, eq. `(4.29)`). -/
def marsSimonTensor4 (g : Sym2Field4) (σ : Vec4 → ℂ) (x : Vec4) (α β μ ν : Fin 4) : ℂ :=
  selfDualRiemann4 g x α β μ ν + (6 : ℂ) * marsSimonQ4 g σ x α β μ ν

/-! ### 3. Global Cartesian Kerr–Schild Kerr exterior domains across `0 < |a| ≤ M` -/

/-- Standard 4D Minkowski metric `diag(-1, 1, 1, 1)`. -/
def minkowskiMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Confocal oblate spheroidal squared radius `r_KS(a, x)²` in Cartesian coordinates. -/
def kerrSchildRadiusSq4 (a : ℝ) (x : Vec4) : ℝ :=
  let ρ2 := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  (ρ2 + Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2)) / 2

/-- Confocal oblate spheroidal radius `r_KS(a, x) = √(r_KS(a, x)²)`. -/
def kerrSchildRadius4 (a : ℝ) (x : Vec4) : ℝ :=
  Real.sqrt (kerrSchildRadiusSq4 a x)

/-- Principal null covector `ℓ_μ(a, x)` of the 4D Cartesian Kerr–Schild metric. -/
def kerrSchildNullCov4 (a : ℝ) (x : Vec4) : Vec4 :=
  let r := kerrSchildRadius4 a x
  mkVec4 1
    ((r * x 1 - a * x 2) / (r ^ 2 + a ^ 2))
    ((r * x 2 + a * x 1) / (r ^ 2 + a ^ 2))
    (x 3 / r)

/-- Kerr–Schild scalar profile `H(M, a, x) = 2 M r³ / (r⁴ + a² x₃²)`. -/
def kerrSchildProfile4 (M a : ℝ) (x : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  (2 * M * r ^ 3) / (r ^ 4 + a ^ 2 * (x 3) ^ 2)

/-- Global Cartesian Kerr–Schild Kerr metric `g_{μν}(M, a, x) = η_{μν} + H(M, a, x) ℓ_μ ℓ_ν`
covering all rotating Kerr spacetimes (`0 < |a| ≤ M`, including extremal Kerr `|a| = M > 0`)
globally across the rotation axis, ergosurface, and ergoregion without coordinate singularities. -/
def kerrSchildKerrMetric4 (M a : ℝ) : Sym2Field4 :=
  fun x =>
    let H := kerrSchildProfile4 M a x
    let l := kerrSchildNullCov4 a x
    Matrix.of fun μ ν => minkowskiMat4 μ ν + H * l μ * l ν

/-- Outer event-horizon radius `r_+(M, a) = M + √(M² - a²)` (`r_+ = M` at extremality `|a| = M`). -/
def kerrHorizonRadius (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Dimensionless outer horizon Ernst level `y_+(M, a) = r_+(M, a) / (2 M) = (1 + √(1 - a²/M²)) / 2`
(`y_+ = 1/2` at extremality `|a| = M`, and `1/2 < y_+ < 1` for `0 < |a| < M`). -/
def kerrMarsYPlus (M a : ℝ) : ℝ :=
  kerrHorizonRadius M a / (2 * M)

/-- Spatial exterior domain of outer communication `Q_Kerr(M, a) = {q ∈ ℝ³ | r_KS > r_+(M, a)}`,
given explicitly as the exterior of the confocal horizon ellipsoid
`{q ∈ ℝ³ | (q₀² + q₁²) / (r_+² + a²) + q₂² / r_+² > 1}`. -/
def kerrExterior3 (M a : ℝ) : Set Vec3 :=
  let rPlus := kerrHorizonRadius M a
  {q : Vec3 | (1 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (rPlus ^ 2 + a ^ 2) + (q 2) ^ 2 / rPlus ^ 2}

/-- Spacetime exterior domain of outer communication `E_Kerr(M, a) = ℝ × Q_Kerr(M, a) ⊆ ℝ⁴`. -/
def kerrExteriorDomain4 (M a : ℝ) : Set Vec4 :=
  stationaryCylinder4 (kerrExterior3 M a)

/-! ### 4. Smooth stationary vacuum Mars–Simon exteriors and global Kerr exterior isometry -/

/-- A smooth (`C^∞`, non-analytic) four-dimensional stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`)
exterior spacetime `E = ℝ × Q` with mass parameter `M > 0`, nonzero spin parameter `0 < |a| ≤ M`
(uniformly covering both subextremal `0 < |a| < M` and extremal `|a| = M`), and Ernst potential
`σ : Vec4 → ℂ`, assuming **no real analyticity**, **no bifurcate sphere `S₀`**, and **no prior
axisymmetry**:
1. `Q ⊆ ℝ³` is a nonempty, open, connected, simply connected spatial exterior domain (reflecting
   topological censorship of the domain of outer communication), and `g` is a `t`-independent
   smooth Lorentzian pure-vacuum (`Ric(g) = 0`) metric on `E = ℝ × Q`.
2. `σ` is a smooth `t`-independent complex Ernst potential on `E` satisfying `Re(σ) = -g(T, T)` and
   `D_μ σ = 2 T^α ℱ_{αμ}` (`= 2 ℱ_{0μ}`).
3. `y = Re((1 - σ)⁻¹)` satisfies outer positive-mass asymptotic growth (`y(0, q) → +∞` with
   `1 - σ(0, q) ≠ 0` as `‖q‖ → +∞` in `Q`) and inner horizon boundary convergence
   (`y(0, q) → y_+(M, a)⁺` with `1 - σ(0, q) ≠ 0` as `q → ∂Q` in `Q`).
4. On an open connected inner exterior collar `U_col ∩ Q` around `∂Q`, the Mars–Simon tensor
   vanishes (`𝒮 = 0`) and satisfies the algebraic Kerr normalization `-4 M² ℱ² = (1 - σ)⁴`. -/
structure StationaryVacuumMarsSimonExterior4 where
  M : ℝ
  a : ℝ
  mass_pos : 0 < M
  spin_ne_zero : a ≠ 0
  spin_le_mass : |a| ≤ M
  Q : Set Vec3
  isOpen_Q : IsOpen Q
  nonempty_Q : Q.Nonempty
  isConnected_Q : IsConnected Q
  simplyConnected_Q : SimplyConnectedSpace ↥Q
  g : Sym2Field4
  vacuum : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 Q)
  stationary_time_indep :
    ∀ t : ℝ, ∀ q ∈ Q, g (spacetimePoint4 t q) = g (spacetimePoint4 0 q)
  σ : Vec4 → ℂ
  sigma_smooth : ContDiffOn ℝ (⊤ : ℕ∞) σ (stationaryCylinder4 Q)
  sigma_time_indep :
    ∀ t : ℝ, ∀ q ∈ Q, σ (spacetimePoint4 t q) = σ (spacetimePoint4 0 q)
  sigma_re :
    ∀ x ∈ stationaryCylinder4 Q, (σ x).re = -killingNorm4 stationaryVec4 g x
  sigma_ernst_deriv :
    ∀ x ∈ stationaryCylinder4 Q, ∀ μ : Fin 4,
      fderiv ℝ σ x (basisVec4 μ) = 2 * selfDualKillingForm4 g stationaryVec4 x 0 μ
  asymptotic_y_tendsto_top :
    ∀ R : ℝ, ∃ L > 0, ∀ q ∈ Q, L < ‖q‖ →
      1 - σ (spacetimePoint4 0 q) ≠ 0 ∧
      R < ((1 - σ (spacetimePoint4 0 q))⁻¹).re
  inner_boundary_y_limit :
    ∀ ε > 0, ∃ U_ε : Set Vec3,
      IsOpen U_ε ∧ frontier Q ⊆ U_ε ∧
      ∀ q ∈ U_ε ∩ Q,
        1 - σ (spacetimePoint4 0 q) ≠ 0 ∧
        kerrMarsYPlus M a < ((1 - σ (spacetimePoint4 0 q))⁻¹).re ∧
        ((1 - σ (spacetimePoint4 0 q))⁻¹).re < kerrMarsYPlus M a + ε
  collar_mars_simon_zero :
    ∃ U_col : Set Vec3,
      IsOpen U_col ∧ frontier Q ⊆ U_col ∧
      (U_col ∩ Q).Nonempty ∧ IsConnected (U_col ∩ Q) ∧
      ∀ x ∈ stationaryCylinder4 (U_col ∩ Q),
        1 - σ x ≠ 0 ∧
        (∀ α β μ ν : Fin 4, marsSimonTensor4 g σ x α β μ ν = 0) ∧
        -(4 : ℂ) * (M : ℂ) ^ 2 * selfDualKillingSq4 g stationaryVec4 x = (1 - σ x) ^ 4

/-- Global smooth (`C^∞`) Mars–Simon vanishing, emergent rotational Killing symmetry `Z`, and
bijective orientation-preserving diffeomorphism-isometry onto the Cartesian Kerr–Schild Kerr
exterior `(E_Kerr(M, a), g_KS(M, a))`. -/
structure GlobalKerrExteriorIsometry4 (S : StationaryVacuumMarsSimonExterior4) where
  Z : VecField4
  Φ : Vec4 → Vec4
  Φ_inv : Vec4 → Vec4
  global_one_sub_sigma_ne_zero :
    ∀ x ∈ stationaryCylinder4 S.Q, 1 - S.σ x ≠ 0
  global_y_gt_yPlus :
    ∀ x ∈ stationaryCylinder4 S.Q, kerrMarsYPlus S.M S.a < ((1 - S.σ x)⁻¹).re
  global_mars_simon_zero :
    ∀ x ∈ stationaryCylinder4 S.Q, ∀ α β μ ν : Fin 4,
      marsSimonTensor4 S.g S.σ x α β μ ν = 0
  global_ernst_killing_identity :
    ∀ x ∈ stationaryCylinder4 S.Q,
      -(4 : ℂ) * (S.M : ℂ) ^ 2 * selfDualKillingSq4 S.g stationaryVec4 x = (1 - S.σ x) ^ 4
  axial_smooth :
    ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z x μ) (stationaryCylinder4 S.Q)
  axial_killing :
    IsKillingField4 Z S.g (stationaryCylinder4 S.Q)
  axial_commutes_stationary :
    ∀ x ∈ stationaryCylinder4 S.Q, lieBracket4 stationaryVec4 Z x = 0
  diffeo_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) Φ (stationaryCylinder4 S.Q)
  diffeo_inv_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (kerrExteriorDomain4 S.M S.a)
  diffeo_mapsTo :
    MapsTo Φ (stationaryCylinder4 S.Q) (kerrExteriorDomain4 S.M S.a)
  diffeo_inv_mapsTo :
    MapsTo Φ_inv (kerrExteriorDomain4 S.M S.a) (stationaryCylinder4 S.Q)
  diffeo_left_inv :
    ∀ x ∈ stationaryCylinder4 S.Q, Φ_inv (Φ x) = x
  diffeo_right_inv :
    ∀ y ∈ kerrExteriorDomain4 S.M S.a, Φ (Φ_inv y) = y
  diffeo_jacobian_det_pos :
    ∀ x ∈ stationaryCylinder4 S.Q, 0 < (jacobianMat4 Φ x).det
  pullback_kerr_metric :
    ∀ x ∈ stationaryCylinder4 S.Q,
      pullbackSym2_4 Φ (kerrSchildKerrMetric4 S.M S.a) x = S.g x
  pushforward_stationary :
    ∀ x ∈ stationaryCylinder4 S.Q,
      fderiv ℝ Φ x (stationaryVec4 x) = stationaryVec4 (Φ x)
  pushforward_axial :
    ∀ x ∈ stationaryCylinder4 S.Q,
      fderiv ℝ Φ x (Z x) = kerrAxialVec4 (Φ x)

end TruthMines.ExtremalMarsSimonRigidity

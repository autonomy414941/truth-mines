module

public import TruthMines.StrongCosmicCensorship.UnpolarizedTidalPropagation
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TruthMines.StrongCosmicCensorship.BoundaryChart
public import TruthMines.StrongCosmicCensorship.DoubleNullCurvatureObstruction
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# One-Sided Unpolarized Cauchy-Horizon Curvature-Driven `C⁰ ∩ W^{1,s}_{loc}` (`1 < s ≤ ∞`) Inextendibility

Primary geometric theorem for four-dimensional unpolarized one-sided Cauchy-horizon inextendibility
in `C⁰ ∩ W^{1,s}_{loc}` across every exponent `1 < s < ∞` (in particular `s = 2`,
`C⁰ ∩ W^{1,2}_{loc}`) from exponentially redshifted polynomial-tail tidal curvature blow-up,
without `L²` reference connection bounds, without polarization or spherical symmetry, and without
a two-sided bifurcate singular corner:

1. **Unpolarized One-Sided Double-Null Cauchy-Horizon Collar (`OneSidedCauchyHorizonCollar4`)**:
   On any smooth four-dimensional time-oriented Hausdorff Lorentzian manifold `(M, g, T)`, an open
   double-null collar chart `c_ch : OpenPartialHomeomorph M Vec4` with target
   `I_u × (-V_0, 0) × W_ang` (`I_u ⊆ ℝ` open, `V_0 > 0`, `W_ang ⊆ ℝ²` open) in which `g` takes the
   standard unpolarized double-null form
   `g = -4 Ω_ch(u, V, θ)² du dV + γ_{AB}(u, V, θ) (dθ^A - b_shift^A(u, V, θ) du)(dθ^B - b_shift^B(u, V, θ) du)`,
   with uniform `C⁰` nondegeneracy and tangential `(u, θ)` regularity on compact strips
   `K_u × K_ang ⊆ I_u × W_ang`, integrable transverse envelope `M_V ∈ L¹(-V_0, 0)` satisfying the
   first-moment bound `∫_{-V_0}^0 (-V) M_V(V)² dV < ∞` (**no `M_V ∈ L²(-V_0, 0)` hypothesis**),
   and longitudinal cross-transport control `|(∂_u + b_shift · ∂_θ)(∂_V γ)| ≤ C_K (1 + |∂_V γ|)`.
2. **Main Theorem 1A — Local One-Sided Cauchy-Horizon Collar Curvature Obstruction
   (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`)**:
   If `(M, g, T)` has compact smooth causal diamonds (`HasCompactCausalDiamonds4 g T`) and along
   every `u₀ ∈ H.I_u` and Lebesgue-almost every generator `θ ∈ H.W_ang` the Eddington–Finkelstein
   renormalized complex trace-free tidal curvature
   `f_LS(u₀, u̲, θ) = Ω_ch² e^{-4 κ_- u̲} Ψ_α^{tf}(e₄_aff)` (`V(u̲) = -(2 κ_-)⁻¹ e^{-2 κ_- u̲}`,
   `κ_- > 0`) is bounded with bounded `u̲`-derivative and satisfies
   `∫_{u̲₀}^∞ u̲^q ‖f_LS(u₀, u̲, θ)‖² du̲ = ∞` (`q ≥ 0`), then for every `s > 1` (specifically
   `s = 2`, `C⁰ ∩ W^{1,2}_{loc}`) and every proper `C⁰ ∩ W^{1,s}_{loc}` Lorentzian extension
   `ι : (M, g) ↪ (M_ext, g_ext)`, no future timelike boundary point `p_ext ∈ futureBoundary4 g T g_ext ι`
   can approach the open Cauchy-horizon face `H.I_u × {0} × H.W_ang`
   (`cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅`).
3. **Main Theorem 1B — Global One-Sided Future `C⁰ ∩ W^{1,s}_{loc}` Inextendibility
   (`not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`)**:
   When `H` covers `M` globally (`H.c_ch.source = Set.univ`, `H.I_u = Set.Ioi u_min`,
   `H.W_ang = Set.univ`) with an outgoing optical scale `U_aff : ℝ → ℝ` controlling outgoing ray
   acceleration in `L¹`, `(M, g, T)` admits **no** future `C⁰ ∩ W^{1,s}_{loc}` Lorentzian extension
   (`¬ IsFutureC0W1pLocExtendible4 g T s`) for any `s > 1` (in particular `s = 2`).
   The one-face optical screen-current / angular-cone transfer mechanism for `1 < p ≤ 2` adapts
   Y. Li (`hexagon:2612.01346v1`, Theorem 4.2 & Corollary 4.4), combined here with the unpolarized
   null tidal Riccati curvature-to-shear `L^p_V` transfer (`UnpolarizedTidalPropagation.lean`) and
   first-exit boundary-chart localization (`BoundaryChart.lean`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature

local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Coordinate `4 × 4` symmetric matrix of the standard unpolarized double-null metric
`g = -4 Ω² du dV + ∑_{A,B=0}^1 γ_{AB} (dθ^A - s^A du)(dθ^B - s^B du)` in `(u, V, θ¹, θ²)`
coordinates (`0 ↦ u`, `1 ↦ V`, `2 ↦ θ¹`, `3 ↦ θ²`). -/
def oneSidedDoubleNullMetricMat4
    (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let du : Fin 4 → ℝ := ![1, 0, 0, 0]
  let dV : Fin 4 → ℝ := ![0, 1, 0, 0]
  let θ_cov0 : Fin 4 → ℝ := ![-s 0, 0, 1, 0]
  let θ_cov1 : Fin 4 → ℝ := ![-s 1, 0, 0, 1]
  let θ_cov : Fin 2 → Fin 4 → ℝ := fun A => if A = 0 then θ_cov0 else θ_cov1
  Matrix.of (fun i j =>
    -2 * Ω ^ 2 * (du i * dV j + dV i * du j) +
      ∑ A : Fin 2, ∑ B : Fin 2, γ A B * θ_cov A i * θ_cov B j)

/-- Euclidean Frobenius-style `L¹` norm of a `2 × 2` screen matrix `A`:
`∑_{a,b : Fin 2} |A a b|`. -/
def screenMatAbsSum2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, |A a b|

/-- Componentwise coordinate partial derivative `∂_μ A` of a `2 × 2` matrix field on `Vec4`. -/
def pderivScreenMat4 (μ : Fin 4) (A : Vec4 → Matrix (Fin 2) (Fin 2) ℝ) (z : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun a b => pderiv4 μ (fun w => A w a b) z)

/-- Intrinsic one-sided unpolarized double-null Cauchy-horizon collar on a smooth four-dimensional
time-oriented Lorentzian manifold `(M, g, T)`. No symmetry, polarization, field equation, or `L²`
transverse connection bound is assumed. -/
structure OneSidedCauchyHorizonCollar4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) where
  c_ch : OpenPartialHomeomorph M Vec4
  hc_ch_atlas : c_ch ∈ IsManifold.maximalAtlas I₄ ∞ M
  I_u : Set ℝ
  V_0 : ℝ
  W_ang : Set (ℝ × ℝ)
  hI_u_open : IsOpen I_u
  hV_0_pos : 0 < V_0
  hW_ang_open : IsOpen W_ang
  htarget_eq : c_ch.target =
    {z : Vec4 | z 0 ∈ I_u ∧ z 1 ∈ Set.Ioo (-V_0) 0 ∧ (z 2, z 3) ∈ W_ang}
  Ω_ch : Vec4 → ℝ
  γ_ch : Vec4 → Matrix (Fin 2) (Fin 2) ℝ
  b_shift : Vec4 → Fin 2 → ℝ
  hΩ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ω_ch c_ch.target
  hγ_smooth : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => γ_ch z a b) c_ch.target
  hb_smooth : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b_shift z a) c_ch.target
  hγ_symm : ∀ z ∈ c_ch.target, (γ_ch z).IsSymm
  hmetric_eq : ∀ z ∈ c_ch.target, ∀ i j : Fin 4,
    metricInChart4 g.toPseudoRiemannianMetric c_ch z i j =
      oneSidedDoubleNullMetricMat4 (Ω_ch z) (γ_ch z) (b_shift z) i j
  hfuture_null : ∀ x ∈ c_ch.source, ∀ v : TangentSpace I₄ x,
    g.form x v v < 0 → g.form x (T.vec x) v < 0 →
      0 < (mvfderiv I₄ c_ch x v) 0 ∧ 0 < (mvfderiv I₄ c_ch x v) 1
  hhorizon_closed :
    ∀ (K_u : Set ℝ) (K_ang : Set (ℝ × ℝ)) (V_1 : ℝ),
      IsCompact K_u → K_u ⊆ I_u → IsCompact K_ang → K_ang ⊆ W_ang →
      V_1 ∈ Set.Ioo (0 : ℝ) V_0 →
      IsClosed (c_ch.symm '' {z ∈ c_ch.target |
        z 0 ∈ K_u ∧ -V_1 ≤ z 1 ∧ (z 2, z 3) ∈ K_ang})
  M_V : ℝ → ℝ
  hM_V_cont : ContinuousOn M_V (Set.Ioo (-V_0) 0)
  hM_V_ge_one : ∀ V ∈ Set.Ioo (-V_0) 0, 1 ≤ M_V V
  hM_V_l1 : IntegrableOn M_V (Set.Ioo (-V_0) 0)
  hM_V_moment : IntegrableOn (fun V : ℝ => (-V) * (M_V V) ^ 2) (Set.Ioo (-V_0) 0)
  hM_V_sup : ∃ C_sup : ℝ, ∀ V ∈ Set.Ioo (-V_0) 0, (-V) * M_V V ≤ C_sup
  hstrip_bounds :
    ∀ (K_u : Set ℝ) (K_ang : Set (ℝ × ℝ)),
      IsCompact K_u → K_u ⊆ I_u → IsCompact K_ang → K_ang ⊆ W_ang →
      ∃ Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ,
        0 < Ω_lo ∧ Ω_lo ≤ Ω_hi ∧ 0 < γ_lo ∧ γ_lo ≤ γ_hi ∧ 0 ≤ C_K ∧
        ∀ z : Vec4, z 0 ∈ K_u → z 1 ∈ Set.Ioo (-V_0) 0 → (z 2, z 3) ∈ K_ang →
          Ω_lo ≤ Ω_ch z ∧ Ω_ch z ≤ Ω_hi ∧
          (∀ v : Fin 2 → ℝ,
            γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, γ_ch z a b * v a * v b ∧
            ∑ a : Fin 2, ∑ b : Fin 2, γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
          (|b_shift z 0| + |b_shift z 1| ≤ C_K) ∧
          (|pderiv4 0 Ω_ch z| + |pderiv4 2 Ω_ch z| + |pderiv4 3 Ω_ch z| ≤ C_K) ∧
          (screenMatAbsSum2 (pderivScreenMat4 0 γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 2 γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 3 γ_ch z) ≤ C_K) ∧
          ((∑ a : Fin 2, (|pderiv4 1 (fun w => b_shift w a) z| +
              |pderiv4 2 (fun w => b_shift w a) z| +
              |pderiv4 3 (fun w => b_shift w a) z|)) ≤ C_K) ∧
          (|pderiv4 1 Ω_ch z| +
            screenMatAbsSum2 (pderivScreenMat4 1 γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 γ_ch) z) +
            screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 γ_ch) z) ≤
              C_K * M_V (z 1)) ∧
          (screenMatAbsSum2
              (pderivScreenMat4 0 (pderivScreenMat4 1 γ_ch) z +
                b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 γ_ch) z +
                b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 γ_ch) z) ≤
              C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 γ_ch z)))
  E₁ : PseudoRiemannianMetric.TangentField I₄ M
  E₂ : PseudoRiemannianMetric.TangentField I₄ M
  hE₁_smooth : SmoothTangentFieldOn4 c_ch.source E₁
  hE₂_smooth : SmoothTangentFieldOn4 c_ch.source E₂
  hE_in_screen : ∀ x ∈ c_ch.source,
    (mvfderiv I₄ c_ch x (E₁ x)) 0 = 0 ∧ (mvfderiv I₄ c_ch x (E₁ x)) 1 = 0 ∧
    (mvfderiv I₄ c_ch x (E₂ x)) 0 = 0 ∧ (mvfderiv I₄ c_ch x (E₂ x)) 1 = 0
  hE_orthonormal : ∀ x ∈ c_ch.source,
    g.form x (E₁ x) (E₁ x) = 1 ∧ g.form x (E₂ x) (E₂ x) = 1 ∧ g.form x (E₁ x) (E₂ x) = 0

/-- Canonical affine incoming null geodesic vector field `e₄_aff = Ω_ch⁻² ∂_V` on `H.c_ch.source`
crossing the one-sided Cauchy horizon `{V = 0}`. -/
def OneSidedCauchyHorizonCollar4.e₄_aff
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) : PseudoRiemannianMetric.TangentField I₄ M :=
  fun x => (H.Ω_ch (H.c_ch x))⁻¹ ^ 2 • AtlasChart.field H.c_ch (basisVec4 1) x

/-- Exponential redshift map `V(u̲) = -(2 κ_-)⁻¹ exp(-2 κ_- u̲)` relating Eddington–Finkelstein
coordinate `u̲ ∈ [u̲₀, ∞)` to the regular horizon-crossing coordinate `V ∈ (-V_0, 0)`. -/
def redshiftCoordV (κ_minus u_bar : ℝ) : ℝ :=
  -(2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar)

/-- Eddington–Finkelstein renormalized complex trace-free tidal curvature
`f_LS(u₀, u̲, θ) = Ω_ch(z)² e^{-4 κ_- u̲} Ψ_α^{tf}(e₄_aff)(c_ch⁻¹ z)` along the incoming
Cauchy-horizon generator `(u₀, θ)` at `z = (u₀, V(u̲), θ.1, θ.2)`. -/
def OneSidedCauchyHorizonCollar4.fLS
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (κ_minus u₀ u_bar : ℝ) (θ : ℝ × ℝ) : ℂ :=
  let z := mkVec4 u₀ (redshiftCoordV κ_minus u_bar) θ.1 θ.2
  (((H.Ω_ch z) ^ 2 * Real.exp (-4 * κ_minus * u_bar) : ℝ) : ℂ) *
    psiAlphaTf4 g D hs ht H.e₄_aff H.E₁ H.E₂ (H.c_ch.symm z)

/-- Future timelike boundary points `p_ext ∈ futureBoundary4 g T g_ext ι` of a `C⁰` extension that
admit an open ambient neighborhood `U_ext` whose pullback `ι ⁻¹' U_ext` lies in a compact interior
`(u, θ)` sub-strip `K_u × (-V_0, 0) × K_ang` of the one-sided Cauchy-horizon collar `H`. -/
def cauchyHorizonFutureBoundary4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g)
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∈ futureBoundary4 g T g_ext ι ∧
    ∃ (U_ext : Set M_ext) (K_u : Set ℝ) (K_ang : Set (ℝ × ℝ)),
      IsOpen U_ext ∧ p_ext ∈ U_ext ∧
      IsCompact K_u ∧ K_u ⊆ H.I_u ∧
      IsCompact K_ang ∧ K_ang ⊆ H.W_ang ∧
      ∀ x : M, ι x ∈ U_ext →
        x ∈ H.c_ch.source ∧ (H.c_ch x) 0 ∈ K_u ∧ ((H.c_ch x) 2, (H.c_ch x) 3) ∈ K_ang}

/-- Exponentially redshifted polynomial-tail tidal curvature blow-up along the incoming generators
of `H : OneSidedCauchyHorizonCollar4 g T`: at surface gravity `κ_minus > 0` and threshold
`u_bar0 ≥ 1` (`-redshiftCoordV κ_minus u_bar0 < H.V_0`), for every `u₀ ∈ H.I_u` and
Lebesgue-almost every `θ ∈ H.W_ang`, `f_LS(u₀, ·, θ)` is `C¹`-bounded on `[u_bar0, ∞)` with
bounded Eddington–Finkelstein spin rotation `ω_spin` and satisfies
`∫_{u_bar0}^∞ u̲^q ‖f_LS(u₀, u̲, θ)‖² du̲ = ∞`. -/
structure HasRedshiftCurvatureTailBlowUp4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) where
  κ_minus : ℝ
  u_bar0 : ℝ
  q_pow : ℝ
  hκ_pos : 0 < κ_minus
  hu_bar0_ge1 : 1 ≤ u_bar0
  hq_nn : 0 ≤ q_pow
  hV_in_collar : (2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar0) < H.V_0
  D_lc : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)
  hD_compat : g.toPseudoRiemannianMetric.Compatible D_lc
  hD_torsion : D_lc.torsion = 0
  hgenerator_blowup :
    ∀ u₀ ∈ H.I_u, ∀ᵐ θ ∂(volume.restrict H.W_ang),
      ∃ C_ω C_f C_df : ℝ,
        (∀ u_bar ≥ u_bar0,
          let z := mkVec4 u₀ (redshiftCoordV κ_minus u_bar) θ.1 θ.2
          |(H.Ω_ch z) ^ 2 * Real.exp (-2 * κ_minus * u_bar) *
              omegaSpin4 g D_lc H.e₄_aff H.E₁ H.E₂ (H.c_ch.symm z)| ≤ C_ω) ∧
        (∀ u_bar ≥ u_bar0,
          ‖H.fLS D_lc
            (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D_lc hD_compat hD_torsion)
            hD_torsion κ_minus u₀ u_bar θ‖ ≤ C_f) ∧
        (∀ u_bar ≥ u_bar0,
          ‖deriv (fun s => H.fLS D_lc
            (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D_lc hD_compat hD_torsion)
            hD_torsion κ_minus u₀ s θ) u_bar‖ ≤ C_df) ∧
        ¬ IntegrableOn (fun u_bar : ℝ =>
            u_bar ^ q_pow *
              ‖H.fLS D_lc
                (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D_lc hD_compat hD_torsion)
                hD_torsion κ_minus u₀ u_bar θ‖ ^ 2)
          (Set.Ici u_bar0)

/-- Additional global outgoing-completeness data on `H : OneSidedCauchyHorizonCollar4 g T`
(`H.c_ch.source = Set.univ`, `H.I_u = Set.Ioi u_min`, `H.W_ang = Set.univ`) ensuring that no future
timelike curve can escape to `u = +∞` or `‖θ‖ = +∞` in finite proper/chart time, so every future
boundary point `p_ext ∈ futureBoundary4 g T g_ext ι` generates a Cauchy-horizon crossing family. -/
structure IsGlobalOneSidedCauchyHorizon4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) where
  u_min : ℝ
  hsource_univ : H.c_ch.source = Set.univ
  hI_u_eq : H.I_u = Set.Ioi u_min
  hW_ang_eq : H.W_ang = Set.univ
  U_aff : ℝ → ℝ
  C_global : ℝ
  hU_smooth : ContDiffOn ℝ 2 U_aff (Set.Ioi u_min)
  hU_pos : ∀ u > u_min, 0 < U_aff u
  hdU_pos : ∀ u > u_min, 0 < deriv U_aff u
  hU_tendsto : Filter.Tendsto U_aff Filter.atTop Filter.atTop
  hC_global_nn : 0 ≤ C_global
  hglobal_ray : ∀ z ∈ H.c_ch.target,
    |deriv (deriv U_aff) (z 0) -
        2 * ((pderiv4 0 H.Ω_ch z +
          H.b_shift z 0 * pderiv4 2 H.Ω_ch z +
          H.b_shift z 1 * pderiv4 3 H.Ω_ch z) / H.Ω_ch z) * deriv U_aff (z 0)| /
      (deriv U_aff (z 0)) ^ 2 ≤ C_global / (U_aff (z 0)) ^ 2 ∧
    deriv U_aff (z 0) ≤ C_global ∧
    ((|pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z|) * H.Ω_ch z +
      (∑ a : Fin 2, ∑ b : Fin 2, |H.γ_ch z a b|) *
        (∑ a : Fin 2, |pderiv4 1 (fun w => H.b_shift w a) z|) ≤
      C_global * (H.Ω_ch z) ^ 2 * deriv U_aff (z 0) / U_aff (z 0)) ∧
    (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_global) ∧
    (∀ v : Fin 2 → ℝ,
      (v 0 ^ 2 + v 1 ^ 2) ≤
        C_global * (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b)) ∧
    (H.Ω_ch z ≤ C_global) ∧
    (|pderiv4 1 H.Ω_ch z| / H.Ω_ch z ≤ C_global * H.M_V (z 1)) ∧
    (∀ v : Fin 2 → ℝ,
      |∑ a : Fin 2, ∑ b : Fin 2, pderivScreenMat4 1 H.γ_ch z a b * v a * v b| ≤
        C_global * H.M_V (z 1) * (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b))


/-! ## Section 1: Sobolev Exponent Monotonicity and Collar Curvature-to-Shear `L^p_V` Bridge -/

/-- Monotonicity of `HasWeakChartDerivativesInLpLoc4` in the exponent `1 ≤ q ≤ p` on compact chart
subsets (`IsFiniteMeasure (volume.restrict K)`). -/
lemma HasWeakChartDerivativesInLpLoc4.mono_exponent
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {p q : ℝ}
    (hw : HasWeakChartDerivativesInLpLoc4 g_ext p) (hqp : q ≤ p) :
    HasWeakChartDerivativesInLpLoc4 g_ext q := by
  intro c hc
  obtain ⟨D, hD_lp, hD_weak⟩ := hw c hc
  refine ⟨D, fun K hKc hKt σ μ ν => ?_, hD_weak⟩
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact (hD_lp K hKc hKt σ μ ν).mono_exponent (ENNReal.ofReal_le_ofReal hqp)

/-- Monotonicity of `IsProperC0W1pLocExtension4` for `1 ≤ q ≤ p` (allowing every `s > 1` to reduce
to `p = min s 2 ∈ (1, 2]`). -/
lemma IsProperC0W1pLocExtension4.mono_exponent
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {p q : ℝ}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hext : IsProperC0W1pLocExtension4 g p g_ext ι) (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    IsProperC0W1pLocExtension4 g q g_ext ι :=
  ⟨hq1, hext.toC0, hext.weak_w1p.mono_exponent hqp⟩

/-- Monotone exhaustion criterion for `IntegrableOn` of a continuous nonnegative function on
`Set.Ici u₀` from uniformly bounded partial integrals on `Set.Icc u₀ R`. -/
private lemma integrableOn_Ici_of_Icc_bounded {u₀ B : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici u₀))
    (hg_nn : ∀ s ≥ u₀, 0 ≤ g s)
    (h_bdd : ∀ R ≥ u₀, ∫ s in u₀..R, g s ≤ B) :
    IntegrableOn g (Set.Ici u₀) := by
  refine ⟨hg_cont.aestronglyMeasurable measurableSet_Ici, ?_⟩
  change (∫⁻ s in Set.Ici u₀, ‖g s‖ₑ) < ⊤
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n s =>
    (Set.Icc u₀ (u₀ + (n : ℝ))).indicator (fun t => ‖g t‖ₑ) s
  have hgn_meas : ∀ n : ℕ, Measurable (gn n) := fun n => by
    let g_cl : ℝ → ℝ := fun t => g (max t u₀)
    have hg_cl_cont : Continuous g_cl :=
      hg_cont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t u₀
    have heq : gn n = (Set.Icc u₀ (u₀ + (n : ℝ))).indicator (fun t => ‖g_cl t‖ₑ) := by
      ext t
      by_cases ht : t ∈ Set.Icc u₀ (u₀ + (n : ℝ))
      · simp only [gn, Set.indicator_of_mem ht, g_cl]
        rw [max_eq_left ht.1]
      · simp [gn, Set.indicator_of_notMem ht]
    rw [heq]
    exact hg_cl_cont.enorm.measurable.indicator measurableSet_Icc
  have hgn_mono : Monotone gn := fun m n hmn s => by
    have hsub : Set.Icc u₀ (u₀ + (m : ℝ)) ⊆ Set.Icc u₀ (u₀ + (n : ℝ)) := fun t ht =>
      ⟨ht.1, by have hc : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith [ht.2]⟩
    by_cases hsm : s ∈ Set.Icc u₀ (u₀ + (m : ℝ))
    · dsimp [gn]; rw [Set.indicator_of_mem hsm, Set.indicator_of_mem (hsub hsm)]
    · dsimp [gn]; rw [Set.indicator_of_notMem hsm]; exact bot_le
  have hgn_sup : (fun s => ⨆ n : ℕ, gn n s) =
      (Set.Ici u₀).indicator (fun t => ‖g t‖ₑ) := by
    ext s
    by_cases hs : s ∈ Set.Ici u₀
    · rw [Set.indicator_of_mem hs]
      apply le_antisymm
      · refine iSup_le fun n => ?_
        by_cases hsn : s ∈ Set.Icc u₀ (u₀ + (n : ℝ))
        · simp [gn, Set.indicator_of_mem hsn]
        · simp [gn, Set.indicator_of_notMem hsn]
      · obtain ⟨N, hN⟩ := exists_nat_gt (s - u₀)
        have hsN : s ∈ Set.Icc u₀ (u₀ + (N : ℝ)) := ⟨hs, by linarith⟩
        calc
          ‖g s‖ₑ = gn N s := by simp [gn, Set.indicator_of_mem hsN]
          _ ≤ ⨆ n : ℕ, gn n s := le_iSup (fun n => gn n s) N
    · rw [Set.indicator_of_notMem hs]
      have hall : ∀ n : ℕ, gn n s = 0 := fun n =>
        Set.indicator_of_notMem (fun h => hs h.1) _
      simp [hall]
  rw [← MeasureTheory.lintegral_indicator measurableSet_Ici, ← hgn_sup,
    MeasureTheory.lintegral_iSup hgn_meas hgn_mono]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := max B 0))
  dsimp [gn]
  rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
  let R : ℝ := u₀ + (n : ℝ)
  have hR : u₀ ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint_n : IntegrableOn g (Set.Icc u₀ R) :=
    (hg_cont.mono fun t ht => ht.1).integrableOn_Icc
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Icc u₀ R)] g := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht => hg_nn t ht.1
  have hen : ∫⁻ t in Set.Icc u₀ R, ‖g t‖ₑ =
      ∫⁻ t in Set.Icc u₀ R, ENNReal.ofReal (g t) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [Real.enorm_eq_ofReal (hg_nn t ht.1)]
  rw [hen, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n hnn_ae,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
  exact ENNReal.ofReal_le_ofReal ((h_bdd R hR).trans (le_max_left B 0))

/-- Redshift substitution transfer: if `G` is continuous and nonnegative on `(-V_0, 0)` and
`IntegrableOn G (Set.Ioo (-V_0) 0)`, then for `κ > 0` and `-redshiftCoordV κ u₀ < V_0`,
`u̲ ↦ G(redshiftCoordV κ u̲) * exp(-2 κ u̲)` is integrable on `Set.Ici u₀`. -/
private lemma integrableOn_comp_redshiftCoordV
    {V_0 κ u₀ : ℝ} (hκ : 0 < κ) (hu₀_V : (2 * κ)⁻¹ * Real.exp (-2 * κ * u₀) < V_0)
    {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Set.Ioo (-V_0) 0))
    (hG_nn : ∀ V ∈ Set.Ioo (-V_0) 0, 0 ≤ G V)
    (hG_int : IntegrableOn G (Set.Ioo (-V_0) 0)) :
    IntegrableOn (fun u_bar : ℝ => G (redshiftCoordV κ u_bar) * Real.exp (-2 * κ * u_bar))
      (Set.Ici u₀) := by
  have hV_mem : ∀ s ≥ u₀, redshiftCoordV κ s ∈ Set.Ioo (-V_0) 0 := by
    intro s hs
    unfold redshiftCoordV
    have hexp_pos : 0 < Real.exp (-2 * κ * s) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * κ * s) ≤ Real.exp (-2 * κ * u₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul_le : (2 * κ)⁻¹ * Real.exp (-2 * κ * s) ≤ (2 * κ)⁻¹ * Real.exp (-2 * κ * u₀) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hpos_prod : 0 < (2 * κ)⁻¹ * Real.exp (-2 * κ * s) := by positivity
    refine ⟨by linarith, by linarith⟩
  have hV_deriv : ∀ s : ℝ, HasDerivAt (redshiftCoordV κ) (Real.exp (-2 * κ * s)) s := by
    intro s
    unfold redshiftCoordV
    have hd := (((hasDerivAt_id s).const_mul (-2 * κ)).exp).const_mul (-(2 * κ)⁻¹)
    refine hd.congr_deriv ?_
    dsimp only [id]
    field_simp [hκ.ne']
  have hV_cont : Continuous (redshiftCoordV κ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hg_cont : ContinuousOn
      (fun s : ℝ => G (redshiftCoordV κ s) * Real.exp (-2 * κ * s)) (Set.Ici u₀) :=
    (hG_cont.comp hV_cont.continuousOn fun s hs => hV_mem s hs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine integrableOn_Ici_of_Icc_bounded (B := ∫ V in Set.Ioo (-V_0) 0, G V) hg_cont
    (fun s hs => mul_nonneg (hG_nn _ (hV_mem s hs)) (Real.exp_pos _).le)
    (fun R hR => ?_)
  have hVR_le : redshiftCoordV κ u₀ ≤ redshiftCoordV κ R := by
    unfold redshiftCoordV
    have hexp_le : Real.exp (-2 * κ * R) ≤ Real.exp (-2 * κ * u₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (2 * κ)⁻¹)
    linarith
  have hIcc_sub : Set.uIcc (redshiftCoordV κ u₀) (redshiftCoordV κ R) ⊆ Set.Ioo (-V_0) 0 := by
    rw [Set.uIcc_of_le hVR_le]
    intro V hV
    exact ⟨lt_of_lt_of_le (hV_mem u₀ le_rfl).1 hV.1, lt_of_le_of_lt hV.2 (hV_mem R hR).2⟩
  let G_cl : ℝ → ℝ := fun V =>
    G (max (redshiftCoordV κ u₀) (min V (redshiftCoordV κ R)))
  have hG_cl_cont : Continuous G_cl :=
    (hG_cont.mono hIcc_sub).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) fun V => by
        rw [Set.uIcc_of_le hVR_le]
        exact ⟨le_max_left _ _, max_le hVR_le (min_le_right _ _)⟩
  have hsub_eq := intervalIntegral.integral_comp_mul_deriv
    (f := redshiftCoordV κ) (f' := fun s => Real.exp (-2 * κ * s)) (g := G_cl)
    (a := u₀) (b := R)
    (fun s _ => hV_deriv s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    hG_cl_cont
  have hcongr_lhs : (∫ s in u₀..R, G (redshiftCoordV κ s) * Real.exp (-2 * κ * s)) =
      ∫ s in u₀..R, (G_cl ∘ redshiftCoordV κ) s * Real.exp (-2 * κ * s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hR] at hs
    have hVs_lo : redshiftCoordV κ u₀ ≤ redshiftCoordV κ s := by
      unfold redshiftCoordV
      have hexp_le : Real.exp (-2 * κ * s) ≤ Real.exp (-2 * κ * u₀) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1])
      linarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (2 * κ)⁻¹)]
    have hVs_hi : redshiftCoordV κ s ≤ redshiftCoordV κ R := by
      unfold redshiftCoordV
      have hexp_le : Real.exp (-2 * κ * R) ≤ Real.exp (-2 * κ * s) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      linarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (2 * κ)⁻¹)]
    dsimp [G_cl, Function.comp]
    rw [min_eq_left hVs_hi, max_eq_right hVs_lo]
  have hcongr_rhs : (∫ V in (redshiftCoordV κ u₀)..(redshiftCoordV κ R), G_cl V) =
      ∫ V in (redshiftCoordV κ u₀)..(redshiftCoordV κ R), G V := by
    refine intervalIntegral.integral_congr fun V hV => ?_
    rw [Set.uIcc_of_le hVR_le] at hV
    dsimp [G_cl]
    rw [min_eq_left hV.2, max_eq_right hV.1]
  rw [hcongr_lhs, hsub_eq, hcongr_rhs, intervalIntegral.integral_of_le hVR_le]
  exact MeasureTheory.setIntegral_mono_set hG_int
    (by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun V hV => hG_nn V hV)
    (Filter.Eventually.of_forall fun V hV =>
      hIcc_sub ((Set.uIcc_of_le hVR_le).symm ▸ Set.Ioc_subset_Icc_self hV))

lemma oneSidedDoubleNullMetricMat4_one_zero (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    oneSidedDoubleNullMetricMat4 Ω γ s 1 0 = -2 * Ω ^ 2 := by
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma oneSidedDoubleNullMetricMat4_zero_one (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    oneSidedDoubleNullMetricMat4 Ω γ s 0 1 = -2 * Ω ^ 2 := by
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma oneSidedDoubleNullMetricMat4_one_one (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    oneSidedDoubleNullMetricMat4 Ω γ s 1 1 = 0 := by
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma oneSidedDoubleNullMetricMat4_one_two (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    oneSidedDoubleNullMetricMat4 Ω γ s 1 2 = 0 := by
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma oneSidedDoubleNullMetricMat4_one_three (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    oneSidedDoubleNullMetricMat4 Ω γ s 1 3 = 0 := by
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma oneSidedDoubleNullMetricMat4_two_one (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    oneSidedDoubleNullMetricMat4 Ω γ s 2 1 = 0 := by
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma oneSidedDoubleNullMetricMat4_three_one (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    oneSidedDoubleNullMetricMat4 Ω γ s 3 1 = 0 := by
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma oneSidedDoubleNullMetricMat4_ang
    (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) (A B : Fin 2) :
    let idx : Fin 2 → Fin 4 := fun k => if k = 0 then 2 else 3
    oneSidedDoubleNullMetricMat4 Ω γ s (idx A) (idx B) = γ A B := by
  fin_cases A <;> fin_cases B <;> simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]

lemma contDiff_mkVec4 {n : WithTop ℕ∞} {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁)
    (h₂ : ContDiff ℝ n f₂) (h₃ : ContDiff ℝ n f₃) :
    ContDiff ℝ n (fun t : ℝ => mkVec4 (f₀ t) (f₁ t) (f₂ t) (f₃ t)) := by
  have hsum : (fun t : ℝ => mkVec4 (f₀ t) (f₁ t) (f₂ t) (f₃ t)) =
      fun t : ℝ => f₀ t • basisVec4 0 + f₁ t • basisVec4 1 +
        f₂ t • basisVec4 2 + f₃ t • basisVec4 3 := by
    ext t i
    fin_cases i <;> simp [mkVec4, basisVec4_apply]
  rw [hsum]
  exact (((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add
    (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)

/-- Strict positivity `0 < H.Ω_ch z` everywhere on `H.c_ch.target`. -/
lemma OneSidedCauchyHorizonCollar4.Ω_ch_pos
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) {z : Vec4} (hz : z ∈ H.c_ch.target) :
    0 < H.Ω_ch z := by
  have hz' : z 0 ∈ H.I_u ∧ z 1 ∈ Set.Ioo (-H.V_0) 0 ∧ (z 2, z 3) ∈ H.W_ang := by
    rwa [H.htarget_eq] at hz
  obtain ⟨Ω_lo, _, _, _, _, hΩ_lo_pos, _, _, _, _, hbd⟩ :=
    H.hstrip_bounds {z 0} {(z 2, z 3)} isCompact_singleton
      (Set.singleton_subset_iff.mpr hz'.1) isCompact_singleton
      (Set.singleton_subset_iff.mpr hz'.2.2)
  exact lt_of_lt_of_le hΩ_lo_pos (hbd z rfl hz'.2.1 rfl).1

/-- Smoothness of `H.e₄_aff = Ω_ch⁻² ∂_V` on `H.c_ch.source`. -/
lemma OneSidedCauchyHorizonCollar4.e₄_aff_smooth
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) :
    SmoothTangentFieldOn4 H.c_ch.source H.e₄_aff := by
  intro x hx
  have hz : H.c_ch x ∈ H.c_ch.target := H.c_ch.map_source hx
  have hΩ_at : ContDiffAt ℝ (⊤ : ℕ∞) H.Ω_ch (H.c_ch x) :=
    H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hz)
  have hΩ_cm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q => H.Ω_ch (H.c_ch q)) x :=
    hΩ_at.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas H.hc_ch_atlas hx)
  have hinv_sq : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q => (H.Ω_ch (H.c_ch q))⁻¹ ^ 2) x :=
    (((contDiffAt_inv ℝ (H.Ω_ch_pos hz).ne').pow 2).contMDiffAt).comp x hΩ_cm
  exact (hinv_sq.smul_section (AtlasChart.field_smooth H.c_ch H.hc_ch_atlas (basisVec4 1) hx)).contMDiffWithinAt

/-- Expansion of any tangent vector at `x ∈ H.c_ch.source` in the coordinate basis of `H.c_ch`. -/
lemma OneSidedCauchyHorizonCollar4.tangent_decomp4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) {x : M} (hx : x ∈ H.c_ch.source)
    (v : TangentSpace I₄ x) :
    v = ∑ i : Fin 4, (mvfderiv I₄ H.c_ch x v) i • AtlasChart.field H.c_ch (basisVec4 i) x := by
  obtain ⟨B, hB_eq, hB_repr⟩ := exists_chartBasis4 H.c_ch H.hc_ch_atlas hx
  conv_lhs => rw [← B.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← B.equivFun_apply, hB_repr v i, hB_eq i]

/-- Decomposition of a screen tangent vector (`du = 0`, `dV = 0`) into `∂_{θ¹}` and `∂_{θ²}`. -/
lemma OneSidedCauchyHorizonCollar4.screen_tangent_decomp4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) {x : M} (hx : x ∈ H.c_ch.source)
    {v : TangentSpace I₄ x}
    (hv0 : (mvfderiv I₄ H.c_ch x v) 0 = 0) (hv1 : (mvfderiv I₄ H.c_ch x v) 1 = 0) :
    v = (mvfderiv I₄ H.c_ch x v) 2 • AtlasChart.field H.c_ch (basisVec4 2) x +
        (mvfderiv I₄ H.c_ch x v) 3 • AtlasChart.field H.c_ch (basisVec4 3) x := by
  conv_lhs => rw [H.tangent_decomp4 hx v]
  simp [Fin.sum_univ_four, hv0, hv1]

/-- Pairing of `H.e₄_aff x` with any tangent vector `v` at `x ∈ H.c_ch.source`:
`g(e₄_aff, v) = -2 (mvfderiv c_ch x v) 0`. -/
lemma OneSidedCauchyHorizonCollar4.form_e₄_aff_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) {x : M} (hx : x ∈ H.c_ch.source)
    (v : TangentSpace I₄ x) :
    g.form x (H.e₄_aff x) v = -2 * (mvfderiv I₄ H.c_ch x v) 0 := by
  let z := H.c_ch x
  have hz : z ∈ H.c_ch.target := H.c_ch.map_source hx
  have hsymm_z : H.c_ch.symm z = x := H.c_ch.left_inv hx
  have hΩ_ne : H.Ω_ch z ≠ 0 := (H.Ω_ch_pos hz).ne'
  have hpair_basis : ∀ i : Fin 4,
      g.form x (AtlasChart.field H.c_ch (basisVec4 1) x)
        (AtlasChart.field H.c_ch (basisVec4 i) x) =
      oneSidedDoubleNullMetricMat4 (H.Ω_ch z) (H.γ_ch z) (H.b_shift z) 1 i := by
    intro i
    rw [← H.hmetric_eq z hz 1 i]
    dsimp [metricInChart4]
    rw [hsymm_z]
  conv_lhs => rw [H.tangent_decomp4 hx v]
  unfold OneSidedCauchyHorizonCollar4.e₄_aff
  dsimp only [z] at hpair_basis hΩ_ne ⊢
  simp only [Fin.sum_univ_four, map_add, map_smul, smul_apply, smul_eq_mul, hpair_basis,
    oneSidedDoubleNullMetricMat4_one_zero, oneSidedDoubleNullMetricMat4_one_one,
    oneSidedDoubleNullMetricMat4_one_two, oneSidedDoubleNullMetricMat4_one_three]
  field_simp [hΩ_ne]
  ring

/-- Affine null geodesic identity `∇_{e₄_aff} e₄_aff = 0` everywhere on `H.c_ch.source`. -/
lemma OneSidedCauchyHorizonCollar4.along_e₄_aff_self_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {x : M} (hx : x ∈ H.c_ch.source) :
    along D H.e₄_aff H.e₄_aff x = 0 := by
  let z := H.c_ch x
  have hz : z ∈ H.c_ch.target := H.c_ch.map_source hx
  have hsymm_z : H.c_ch.symm z = x := H.c_ch.left_inv hx
  have hΩ_ne : H.Ω_ch z ≠ 0 := (H.Ω_ch_pos hz).ne'
  let dV_f := AtlasChart.field H.c_ch (basisVec4 1)
  -- First compute D dV_f x (dV_f x) = (2 ∂_V Ω / Ω) • dV_f x via Koszul
  have hD11 : D dV_f x (dV_f x) = (2 * pderiv4 1 H.Ω_ch z / H.Ω_ch z) • dV_f x := by
    have hbasis_eq : ∀ k : Fin 4,
        g.form x (D dV_f x (dV_f x) - (2 * pderiv4 1 H.Ω_ch z / H.Ω_ch z) • dV_f x)
          (AtlasChart.field H.c_ch (basisVec4 k) x) = 0 := by
      intro k
      have hkosz := AtlasChart.koszul H.c_ch H.hc_ch_atlas g.toPseudoRiemannianMetric D hc ht hx
        (basisVec4 1) (basisVec4 1) (basisVec4 k)
      rw [metricRate_inChart4 g.toPseudoRiemannianMetric H.c_ch H.hc_ch_atlas hx,
          metricRate_inChart4 g.toPseudoRiemannianMetric H.c_ch H.hc_ch_atlas hx,
          metricRate_inChart4 g.toPseudoRiemannianMetric H.c_ch H.hc_ch_atlas hx] at hkosz
      have hp_11 : pderiv4 k (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 1) z = 0 := by
        have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 1) =ᶠ[𝓝 z]
            fun _ => (0 : ℝ) := by
          filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
          rw [H.hmetric_eq w hw 1 1, oneSidedDoubleNullMetricMat4_one_one]
        unfold pderiv4
        rw [hev.fderiv_eq]
        simp
      have hsymm_k1 : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w k 1) =
          (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 k) := by
        funext w; exact g.toPseudoRiemannianMetric.symmetric _ _ _
      rw [hsymm_k1] at hkosz
      change 2 * g.form x (D dV_f x (dV_f x)) (AtlasChart.field H.c_ch (basisVec4 k) x) =
        pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 k) z +
        pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 k) z -
        pderiv4 k (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 1) z at hkosz
      rw [hp_11, sub_zero] at hkosz
      have hpair_1k : g.form x (dV_f x) (AtlasChart.field H.c_ch (basisVec4 k) x) =
          oneSidedDoubleNullMetricMat4 (H.Ω_ch z) (H.γ_ch z) (H.b_shift z) 1 k := by
        rw [← H.hmetric_eq z hz 1 k]
        dsimp [metricInChart4, dV_f]
        rw [hsymm_z]
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul, hpair_1k]
      fin_cases k
      · have hp_10 : pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 0) z =
            -4 * H.Ω_ch z * pderiv4 1 H.Ω_ch z := by
          have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 0) =ᶠ[𝓝 z]
              fun w => -2 * (H.Ω_ch w) ^ 2 := by
            filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
            rw [H.hmetric_eq w hw 1 0, oneSidedDoubleNullMetricMat4_one_zero]
          have hΩ_diff : DifferentiableAt ℝ H.Ω_ch z :=
            (H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hz)).differentiableAt (by simp)
          unfold pderiv4
          rw [hev.fderiv_eq]
          have hfd : HasFDerivAt (fun w => -2 * (H.Ω_ch w) ^ 2)
              ((-4 * H.Ω_ch z) • fderiv ℝ H.Ω_ch z) z := by
            have h1 := (hΩ_diff.hasFDerivAt.pow 2).const_mul (-2 : ℝ)
            refine h1.congr_fderiv ?_
            ext v; simp; ring
          rw [hfd.fderiv]
          simp
        dsimp at hkosz ⊢
        rw [hp_10] at hkosz
        rw [oneSidedDoubleNullMetricMat4_one_zero]
        have h1 : g.form x (D dV_f x (dV_f x)) (AtlasChart.field H.c_ch (basisVec4 0) x) =
            -4 * H.Ω_ch z * pderiv4 1 H.Ω_ch z := by linarith
        rw [h1]
        field_simp [hΩ_ne]
        ring
      · have hp0 : pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 1) z = 0 := by
          have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 1) =ᶠ[𝓝 z]
              fun _ => (0 : ℝ) := by
            filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
            rw [H.hmetric_eq w hw 1 1, oneSidedDoubleNullMetricMat4_one_one]
          unfold pderiv4; rw [hev.fderiv_eq]; simp
        dsimp at hkosz ⊢
        rw [hp0] at hkosz
        rw [oneSidedDoubleNullMetricMat4_one_one]
        linarith
      · have hp0 : pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 2) z = 0 := by
          have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 2) =ᶠ[𝓝 z]
              fun _ => (0 : ℝ) := by
            filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
            rw [H.hmetric_eq w hw 1 2, oneSidedDoubleNullMetricMat4_one_two]
          unfold pderiv4; rw [hev.fderiv_eq]; simp
        dsimp at hkosz ⊢
        rw [hp0] at hkosz
        rw [oneSidedDoubleNullMetricMat4_one_two]
        linarith
      · have hp0 : pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 3) z = 0 := by
          have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 3) =ᶠ[𝓝 z]
              fun _ => (0 : ℝ) := by
            filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
            rw [H.hmetric_eq w hw 1 3, oneSidedDoubleNullMetricMat4_one_three]
          unfold pderiv4; rw [hev.fderiv_eq]; simp
        dsimp at hkosz ⊢
        rw [hp0] at hkosz
        rw [oneSidedDoubleNullMetricMat4_one_three]
        linarith
    have hform_zero : g.form x (D dV_f x (dV_f x) - (2 * pderiv4 1 H.Ω_ch z / H.Ω_ch z) • dV_f x) = 0 := by
      ext w
      rw [H.tangent_decomp4 hx w]
      simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul, hbasis_eq,
        mul_zero, add_zero, zero_apply]
    exact sub_eq_zero.mp (g.nondegenerate x (hform_zero.trans (map_zero (g.form x)).symm))
  -- Now apply Leibniz rule to H.e₄_aff = f • dV_f where f q = (H.Ω_ch (H.c_ch q))⁻¹ ^ 2
  let f : M → ℝ := fun q => (H.Ω_ch (H.c_ch q))⁻¹ ^ 2
  have hf_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) f x := by
    have hΩ_at : ContDiffAt ℝ (⊤ : ℕ∞) H.Ω_ch z :=
      H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hz)
    have hΩ_cm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q => H.Ω_ch (H.c_ch q)) x :=
      hΩ_at.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas H.hc_ch_atlas hx)
    have hsq : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ f x :=
      (((contDiffAt_inv ℝ hΩ_ne).pow 2).contMDiffAt).comp x hΩ_cm
    exact hsq.mdifferentiableAt (by simp)
  have hleib := D.isCovariantDerivativeOnUniv.leibniz
    (AtlasChart.field_mdifferentiable H.c_ch H.hc_ch_atlas (basisVec4 1) hx) hf_md
  have hrate : (mvfderiv I₄ f x) (dV_f x) = -2 * (H.Ω_ch z)⁻¹ ^ 3 * pderiv4 1 H.Ω_ch z := by
    have hr := AtlasChart.rate H.c_ch H.hc_ch_atlas hx f (basisVec4 1)
    change (mvfderiv I₄ f x) (dV_f x) = fderiv ℝ (fun y => f (H.c_ch.symm y)) z (basisVec4 1) at hr
    rw [hr]
    have hev : (fun y => f (H.c_ch.symm y)) =ᶠ[𝓝 z] fun y => (H.Ω_ch y)⁻¹ ^ 2 := by
      filter_upwards [H.c_ch.open_target.mem_nhds hz] with y hy
      dsimp [f]; rw [H.c_ch.right_inv hy]
    rw [hev.fderiv_eq]
    have hΩ_diff : DifferentiableAt ℝ H.Ω_ch z :=
      (H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun y => (H.Ω_ch y)⁻¹ ^ 2)
        ((-2 * (H.Ω_ch z)⁻¹ ^ 3) • fderiv ℝ H.Ω_ch z) z := by
      have hpow := ((hasDerivAt_inv hΩ_ne).comp_hasFDerivAt z hΩ_diff.hasFDerivAt).pow 2
      refine hpow.congr_fderiv ?_
      ext v; simp
      field_simp [hΩ_ne]
    rw [hfd.fderiv]
    simp [pderiv4]
  change (D (f • dV_f) x) (f x • dV_f x) = 0
  dsimp only [dV_f] at hD11 hrate ⊢
  rw [hleib, map_smul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hrate, hD11, smul_smul,
    smul_add]
  have hcoef : f x * (f x * (2 * pderiv4 1 H.Ω_ch z / H.Ω_ch z)) +
      f x * (-2 * (H.Ω_ch z)⁻¹ ^ 3 * pderiv4 1 H.Ω_ch z) = 0 := by
    dsimp [f, z]
    field_simp [hΩ_ne]
    ring
  rw [← add_smul, hcoef, zero_smul]

/-- Coordinate expression for the null second fundamental form `χ_{AB}(e₄_aff)` on `H.c_ch.source`:
`χ_{AB}(x) = (2 Ω_ch(z)²)⁻¹ ∑_{a,b : Fin 2} c_A(a) c_B(b) (∂_V γ_ch)(z)_{ab}`, where
`c_K(a) = (mvfderiv c_ch x (E_K x)) (a + 2)`. -/
lemma OneSidedCauchyHorizonCollar4.chiScreen4_eq_pderiv_γ
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {x : M} (hx : x ∈ H.c_ch.source) (A B : Fin 2) :
    let z := H.c_ch x
    let idx : Fin 2 → Fin 4 := fun a => if a = 0 then 2 else 3
    let cE : Fin 2 → Fin 2 → ℝ := fun K a =>
      (mvfderiv I₄ H.c_ch x (screenField4 H.E₁ H.E₂ K x)) (idx a)
    chiScreen4 g D H.e₄_aff H.E₁ H.E₂ A B x =
      (1 / (2 * (H.Ω_ch z) ^ 2)) *
        ∑ a : Fin 2, ∑ b : Fin 2, cE A a * cE B b * pderivScreenMat4 1 H.γ_ch z a b := by
  intro z idx cE
  have hz : z ∈ H.c_ch.target := H.c_ch.map_source hx
  have hsymm_z : H.c_ch.symm z = x := H.c_ch.left_inv hx
  have hΩ_ne : H.Ω_ch z ≠ 0 := (H.Ω_ch_pos hz).ne'
  let dV_f := AtlasChart.field H.c_ch (basisVec4 1)
  let f : M → ℝ := fun q => (H.Ω_ch (H.c_ch q))⁻¹ ^ 2
  have hf_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) f x := by
    have hΩ_at : ContDiffAt ℝ (⊤ : ℕ∞) H.Ω_ch z :=
      H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hz)
    have hΩ_cm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q => H.Ω_ch (H.c_ch q)) x :=
      hΩ_at.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas H.hc_ch_atlas hx)
    have hsq : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ f x :=
      (((contDiffAt_inv ℝ hΩ_ne).pow 2).contMDiffAt).comp x hΩ_cm
    exact hsq.mdifferentiableAt (by simp)
  have hleib := D.isCovariantDerivativeOnUniv.leibniz
    (AtlasChart.field_mdifferentiable H.c_ch H.hc_ch_atlas (basisVec4 1) hx) hf_md
  -- Evaluate g(D e₄_aff x (∂_{idx a} x), ∂_{idx b} x) for a, b : Fin 2
  have hbasis_chi : ∀ a b : Fin 2,
      g.form x (D H.e₄_aff x (AtlasChart.field H.c_ch (basisVec4 (idx a)) x))
        (AtlasChart.field H.c_ch (basisVec4 (idx b)) x) =
      (1 / (2 * (H.Ω_ch z) ^ 2)) * pderivScreenMat4 1 H.γ_ch z a b := by
    intro a b
    change g.form x ((D (f • dV_f) x) (AtlasChart.field H.c_ch (basisVec4 (idx a)) x))
      (AtlasChart.field H.c_ch (basisVec4 (idx b)) x) = _
    rw [hleib]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    have h1_orth : g.form x (dV_f x) (AtlasChart.field H.c_ch (basisVec4 (idx b)) x) = 0 := by
      have hm := H.hmetric_eq z hz 1 (idx b)
      dsimp [metricInChart4] at hm
      rw [hsymm_z] at hm
      rw [hm]
      fin_cases b <;>
        simp [idx, oneSidedDoubleNullMetricMat4_one_two, oneSidedDoubleNullMetricMat4_one_three]
    dsimp only [dV_f] at h1_orth
    rw [h1_orth, mul_zero, add_zero]
    have hkosz := AtlasChart.koszul H.c_ch H.hc_ch_atlas g.toPseudoRiemannianMetric D hc ht hx
      (basisVec4 (idx a)) (basisVec4 1) (basisVec4 (idx b))
    rw [metricRate_inChart4 g.toPseudoRiemannianMetric H.c_ch H.hc_ch_atlas hx,
        metricRate_inChart4 g.toPseudoRiemannianMetric H.c_ch H.hc_ch_atlas hx,
        metricRate_inChart4 g.toPseudoRiemannianMetric H.c_ch H.hc_ch_atlas hx] at hkosz
    have hp1 : pderiv4 (idx a) (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 (idx b)) z = 0 := by
      have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 (idx b)) =ᶠ[𝓝 z]
          fun _ => (0 : ℝ) := by
        filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
        rw [H.hmetric_eq w hw 1 (idx b)]
        fin_cases b <;>
          simp [idx, oneSidedDoubleNullMetricMat4_one_two, oneSidedDoubleNullMetricMat4_one_three]
      unfold pderiv4; rw [hev.fderiv_eq]; simp
    have hp3 : pderiv4 (idx b) (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w (idx a) 1) z = 0 := by
      have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w (idx a) 1) =ᶠ[𝓝 z]
          fun _ => (0 : ℝ) := by
        filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
        rw [H.hmetric_eq w hw (idx a) 1]
        fin_cases a <;>
          simp [idx, oneSidedDoubleNullMetricMat4_two_one, oneSidedDoubleNullMetricMat4_three_one]
      unfold pderiv4; rw [hev.fderiv_eq]; simp
    have hp2 : pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w (idx b) (idx a)) z =
        pderivScreenMat4 1 H.γ_ch z a b := by
      have hev : (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w (idx b) (idx a)) =ᶠ[𝓝 z]
          fun w => H.γ_ch w a b := by
        filter_upwards [H.c_ch.open_target.mem_nhds hz] with w hw
        rw [H.hmetric_eq w hw (idx b) (idx a), oneSidedDoubleNullMetricMat4_ang]
        exact (H.hγ_symm w hw).apply a b
      unfold pderivScreenMat4 pderiv4
      simp only [Matrix.of_apply]
      rw [hev.fderiv_eq]
    change 2 * g.form x (D dV_f x (AtlasChart.field H.c_ch (basisVec4 (idx a)) x))
        (AtlasChart.field H.c_ch (basisVec4 (idx b)) x) =
      pderiv4 (idx a) (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w 1 (idx b)) z +
      pderiv4 1 (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w (idx b) (idx a)) z -
      pderiv4 (idx b) (fun w => metricInChart4 g.toPseudoRiemannianMetric H.c_ch w (idx a) 1) z at hkosz
    rw [hp1, hp2, hp3] at hkosz
    have hval : g.form x (D dV_f x (AtlasChart.field H.c_ch (basisVec4 (idx a)) x))
        (AtlasChart.field H.c_ch (basisVec4 (idx b)) x) =
        (1 / 2 : ℝ) * pderivScreenMat4 1 H.γ_ch z a b := by linarith
    rw [hval]
    dsimp [f, z]
    field_simp [hΩ_ne]
  -- Expand E_A and E_B into idx 0 = 2 and idx 1 = 3
  have hscr : ∀ K : Fin 2,
      screenField4 H.E₁ H.E₂ K x =
        cE K 0 • AtlasChart.field H.c_ch (basisVec4 (idx 0)) x +
        cE K 1 • AtlasChart.field H.c_ch (basisVec4 (idx 1)) x := by
    intro K
    have hK := H.hE_in_screen x hx
    fin_cases K
    · exact H.screen_tangent_decomp4 hx hK.1 hK.2.1
    · exact H.screen_tangent_decomp4 hx hK.2.2.1 hK.2.2.2
  unfold chiScreen4 along
  rw [hscr A, hscr B]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hbasis_chi, Fin.sum_univ_two]
  ring

/-- **Curvature-to-Shear `L^p_V` Blow-Up Bridge on a One-Sided Cauchy-Horizon Collar
(`collar_shear_Lp_blowup_of_curvatureBlowUp`):**
Under `HasRedshiftCurvatureTailBlowUp4 H`, for every `u₀ ∈ H.I_u`, every `p > 1`, and
Lebesgue-almost every generator `θ ∈ H.W_ang`, the transverse coordinate screen shear
`V ↦ (screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u₀ V θ.1 θ.2))) ^ p` fails to be
integrable on `Set.Ioo (-H.V_0) 0`. -/
theorem collar_shear_Lp_blowup_of_curvatureBlowUp
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {u₀ : ℝ} (hu₀ : u₀ ∈ H.I_u) {p : ℝ} (hp : 1 < p) :
    ∀ᵐ θ ∂(volume.restrict H.W_ang),
      ¬ IntegrableOn
          (fun V : ℝ =>
            (screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u₀ V θ.1 θ.2))) ^ p)
          (Set.Ioo (-H.V_0) 0) := by
  let κ := hblow.κ_minus
  let u_b0 := hblow.u_bar0
  let D := hblow.D_lc
  have hκ : 0 < κ := hblow.hκ_pos
  have hu_b0 : 1 ≤ u_b0 := hblow.hu_bar0_ge1
  have hs_D := leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hblow.hD_compat hblow.hD_torsion
  obtain ⟨C_sup, hM_sup⟩ := H.hM_V_sup
  have hW_mem : ∀ᵐ θ ∂(volume.restrict H.W_ang), θ ∈ H.W_ang :=
    ae_restrict_mem H.hW_ang_open.measurableSet
  filter_upwards [hblow.hgenerator_blowup u₀ hu₀, hW_mem] with θ hgen hθ_mem
  rcases hgen with ⟨C_ω, C_f, C_df, hω_bdd, hf_bdd, hdf_bdd, hf_blowup⟩
  intro h_γ_lp
  -- Strip constants on K_u = {u₀}, K_ang = {θ}
  obtain ⟨Ω_lo, Ω_hi, γ_lo, γ_hi, C_K, hΩ_lo_pos, _, hγ_lo_pos, _, hCK_nn, hbd⟩ :=
    H.hstrip_bounds {u₀} {θ} isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
      isCompact_singleton (Set.singleton_subset_iff.mpr hθ_mem)
  -- Generator trajectory z_gen(u̲) and γ_EF(u̲) = c_ch.symm (z_gen u̲) on {u̲ | V(u̲) ∈ (-V_0, 0)}
  let z_gen : ℝ → Vec4 := fun s => mkVec4 u₀ (redshiftCoordV κ s) θ.1 θ.2
  have hV_in_Ioo : ∀ s ≥ u_b0, redshiftCoordV κ s ∈ Set.Ioo (-H.V_0) 0 := by
    intro s hs
    unfold redshiftCoordV
    have hexp_le : Real.exp (-2 * κ * s) ≤ Real.exp (-2 * κ * u_b0) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul_le : (2 * κ)⁻¹ * Real.exp (-2 * κ * s) ≤ (2 * κ)⁻¹ * Real.exp (-2 * κ * u_b0) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hpos : 0 < (2 * κ)⁻¹ * Real.exp (-2 * κ * s) := by positivity
    exact ⟨by linarith [hblow.hV_in_collar], by linarith⟩
  have hz_target : ∀ s ≥ u_b0, z_gen s ∈ H.c_ch.target := by
    intro s hs
    rw [H.htarget_eq]
    exact ⟨hu₀, hV_in_Ioo s hs, hθ_mem⟩
  -- Open domain I_gen = {s | -redshiftCoordV κ s < H.V_0} containing Ici u_b0
  let I_gen : Set ℝ := {s : ℝ | redshiftCoordV κ s ∈ Set.Ioo (-H.V_0) 0}
  have hI_gen_open : IsOpen I_gen :=
    isOpen_Ioo.preimage
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hIci_sub : Set.Ici u_b0 ⊆ I_gen := fun s hs => hV_in_Ioo s hs
  have hz_gen_smooth : ContDiff ℝ (⊤ : ℕ∞) z_gen :=
    contDiff_mkVec4 contDiff_const
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
      contDiff_const contDiff_const
  let γ_EF : ℝ → M := fun s => H.c_ch.symm (z_gen s)
  have hγ_EF_cm : ∀ s ∈ I_gen, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_EF s := fun s hs => by
    have hzt : z_gen s ∈ H.c_ch.target := by rw [H.htarget_eq]; exact ⟨hu₀, hs, hθ_mem⟩
    exact (contMDiffAt_symm_of_mem_maximalAtlas H.hc_ch_atlas hzt).comp s
      hz_gen_smooth.contDiffAt.contMDiffAt
  let ψ_chi : ℝ → ℂ := fun s => psiChi4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)
  let τ_real : ℝ → ℝ := fun s =>
    (H.Ω_ch (z_gen s)) ^ 2 * Real.exp (-2 * κ * s) *
      trChi4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)
  let ω_real : ℝ → ℝ := fun s =>
    (H.Ω_ch (z_gen s)) ^ 2 * Real.exp (-2 * κ * s) *
      omegaSpin4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)
  let f_LS : ℝ → ℂ := fun s => H.fLS D hs_D hblow.hD_torsion κ u₀ s θ
  -- Smoothness of chiScreen4, omegaSpin4, alphaTidal4 on H.c_ch.source
  have hpair_smooth : ∀ (Y Z : PseudoRiemannianMetric.TangentField I₄ M),
      SmoothTangentFieldOn4 H.c_ch.source Y → SmoothTangentFieldOn4 H.c_ch.source Z →
      ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ (fun q => g.form q (Y q) (Z q)) H.c_ch.source := by
    intro Y Z hY hZ x hx
    have hY_at := hY.contMDiffAt (H.c_ch.open_source.mem_nhds hx)
    have hZ_at := hZ.contMDiffAt (H.c_ch.open_source.mem_nhds hx)
    have hpair : ContMDiffAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, ℝ)) ∞
        (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (Y q) (Z q))) x :=
      (g.toPseudoRiemannianMetric.smooth_form x).clm_bundle_apply₂ hY_at hZ_at
    exact ((Bundle.contMDiffAt_section x).mp hpair).contMDiffWithinAt
  have halong_smooth : ∀ (F G : PseudoRiemannianMetric.TangentField I₄ M),
      SmoothTangentFieldOn4 H.c_ch.source F → SmoothTangentFieldOn4 H.c_ch.source G →
      SmoothTangentFieldOn4 H.c_ch.source (along D F G) :=
    fun F G hF hG => ((hs_D H.c_ch.source H.c_ch.open_source).contMDiff (σ := G) hG).clm_bundle_apply hF
  have hchi_smooth : ∀ A B : Fin 2,
      ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ (chiScreen4 g D H.e₄_aff H.E₁ H.E₂ A B) H.c_ch.source := by
    intro A B
    have hEA : SmoothTangentFieldOn4 H.c_ch.source (screenField4 H.E₁ H.E₂ A) := by
      fin_cases A
      · exact H.hE₁_smooth
      · exact H.hE₂_smooth
    have hEB : SmoothTangentFieldOn4 H.c_ch.source (screenField4 H.E₁ H.E₂ B) := by
      fin_cases B
      · exact H.hE₁_smooth
      · exact H.hE₂_smooth
    exact hpair_smooth _ _ (halong_smooth _ _ hEA H.e₄_aff_smooth) hEB
  have hω_smooth_on :
      ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ (omegaSpin4 g D H.e₄_aff H.E₁ H.E₂) H.c_ch.source :=
    hpair_smooth _ _ (halong_smooth _ _ H.e₄_aff_smooth H.hE₁_smooth) H.hE₂_smooth
  have hα_smooth_on : ∀ A B : Fin 2,
      ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞
        (alphaTidal4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ A B) H.c_ch.source := by
    intro A B
    have hEA : SmoothTangentFieldOn4 H.c_ch.source (screenField4 H.E₁ H.E₂ A) := by
      fin_cases A
      · exact H.hE₁_smooth
      · exact H.hE₂_smooth
    have hEB : SmoothTangentFieldOn4 H.c_ch.source (screenField4 H.E₁ H.E₂ B) := by
      fin_cases B
      · exact H.hE₁_smooth
      · exact H.hE₂_smooth
    have hR := riemannOnFields_contMDiffOn D hs_D hblow.hD_torsion H.c_ch.open_source
      H.e₄_aff (screenField4 H.E₁ H.E₂ A) H.e₄_aff H.e₄_aff_smooth hEA H.e₄_aff_smooth
    exact hpair_smooth _ _ hR hEB
  -- Deduce C¹ / continuity along [u_b0, ∞)
  have hψ_c1 : ContDiffOn ℝ 1 ψ_chi (Set.Ici u_b0) := by
    intro s hs
    have hx_src : γ_EF s ∈ H.c_ch.source :=
      H.c_ch.map_target (by rw [H.htarget_eq]; exact ⟨hu₀, hIci_sub hs, hθ_mem⟩)
    have hre : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t)) s := by
      unfold chiHat11_4
      have h00 := ((hchi_smooth 0 0).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
        (hγ_EF_cm s (hIci_sub hs))
      have h11 := ((hchi_smooth 1 1).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
        (hγ_EF_cm s (hIci_sub hs))
      exact contDiffAt_const.mul ((contMDiffAt_iff_contDiffAt.mp h00).sub
        (contMDiffAt_iff_contDiffAt.mp h11))
    have him : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t)) s := by
      unfold chiHat12_4
      have h01 := ((hchi_smooth 0 1).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
        (hγ_EF_cm s (hIci_sub hs))
      have h10 := ((hchi_smooth 1 0).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
        (hγ_EF_cm s (hIci_sub hs))
      exact contDiffAt_const.mul ((contMDiffAt_iff_contDiffAt.mp h01).add
        (contMDiffAt_iff_contDiffAt.mp h10))
    have heq : ψ_chi = fun t =>
        (chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t) : ℂ) +
        (chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t) : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp [ψ_chi, psiChi4]
    rw [heq]
    have htop : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => (chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t) : ℂ) +
          (chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t) : ℂ) * Complex.I) s :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp s hre).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp s him).mul contDiffAt_const)
    exact (htop.of_le (by simp)).contDiffWithinAt
  have hf_c1 : ContDiffOn ℝ 1 f_LS (Set.Ici u_b0) := by
    intro s hs
    have hzt : z_gen s ∈ H.c_ch.target := hz_target s hs
    have hx_src : γ_EF s ∈ H.c_ch.source := H.c_ch.map_target hzt
    have hΩ_s : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => H.Ω_ch (z_gen t)) s :=
      (H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hzt)).comp s hz_gen_smooth.contDiffAt
    have hpref : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => (((H.Ω_ch (z_gen t)) ^ 2 * Real.exp (-4 * κ * t) : ℝ) : ℂ)) s :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp s
        ((hΩ_s.pow 2).mul (Real.contDiff_exp.contDiffAt.comp s
          (contDiffAt_const.mul contDiffAt_id)))
    have hα_at : ∀ A B : Fin 2,
        ContDiffAt ℝ (⊤ : ℕ∞)
          (fun t => alphaTidal4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ A B (γ_EF t)) s :=
      fun A B => contMDiffAt_iff_contDiffAt.mp
        (((hα_smooth_on A B).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
          (hγ_EF_cm s (hIci_sub hs)))
    have hpsiα : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => psiAlphaTf4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ (γ_EF t)) s := by
      have heq : (fun t => psiAlphaTf4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ (γ_EF t)) =
          fun t => (((1 / 2 : ℝ) *
            (alphaTidal4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ 0 0 (γ_EF t) -
             alphaTidal4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ 1 1 (γ_EF t)) : ℝ) : ℂ) +
            (((1 / 2 : ℝ) *
            (alphaTidal4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ 0 1 (γ_EF t) +
             alphaTidal4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ 1 0 (γ_EF t)) : ℝ) : ℂ) *
            Complex.I := by
        funext t; apply Complex.ext <;> simp [psiAlphaTf4]
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp s
        (contDiffAt_const.mul ((hα_at 0 0).sub (hα_at 1 1)))).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp s
          (contDiffAt_const.mul ((hα_at 0 1).add (hα_at 1 0)))).mul contDiffAt_const)
    exact ((hpref.mul hpsiα).of_le (by simp)).contDiffWithinAt
  have hτ_cont : ContinuousOn τ_real (Set.Ici u_b0) := by
    intro s hs
    have hzt : z_gen s ∈ H.c_ch.target := hz_target s hs
    have hx_src : γ_EF s ∈ H.c_ch.source := H.c_ch.map_target hzt
    have hΩ_c : ContinuousAt (fun t => H.Ω_ch (z_gen t)) s :=
      ((H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hzt)).continuousAt).comp
        hz_gen_smooth.continuous.continuousAt
    have htr_c : ContinuousAt (fun t => trChi4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t)) s := by
      unfold trChi4
      have h00 := (((hchi_smooth 0 0).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
        (hγ_EF_cm s (hIci_sub hs))).continuousAt
      have h11 := (((hchi_smooth 1 1).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
        (hγ_EF_cm s (hIci_sub hs))).continuousAt
      exact h00.add h11
    exact (((hΩ_c.pow 2).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)).mul
      htr_c).continuousWithinAt
  have hω_cont : ContinuousOn ω_real (Set.Ici u_b0) := by
    intro s hs
    have hzt : z_gen s ∈ H.c_ch.target := hz_target s hs
    have hx_src : γ_EF s ∈ H.c_ch.source := H.c_ch.map_target hzt
    have hΩ_c : ContinuousAt (fun t => H.Ω_ch (z_gen t)) s :=
      ((H.hΩ_smooth.contDiffAt (H.c_ch.open_target.mem_nhds hzt)).continuousAt).comp
        hz_gen_smooth.continuous.continuousAt
    have hω_c : ContinuousAt (fun t => omegaSpin4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF t)) s :=
      (((hω_smooth_on).contMDiffAt (H.c_ch.open_source.mem_nhds hx_src)).comp s
        (hγ_EF_cm s (hIci_sub hs))).continuousAt
    exact (((hΩ_c.pow 2).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)).mul
      hω_c).continuousWithinAt
  -- Pointwise bounds on |chiScreen4|, |trChi4|, and ‖psiChi4‖ via screenMatAbsSum2 (∂_V γ)
  have hchi_bound : ∀ z : Vec4, z 0 = u₀ → z 1 ∈ Set.Ioo (-H.V_0) 0 → z 2 = θ.1 → z 3 = θ.2 →
      ∀ A B : Fin 2,
        |chiScreen4 g D H.e₄_aff H.E₁ H.E₂ A B (H.c_ch.symm z)| ≤
          (1 / (2 * (H.Ω_ch z) ^ 2 * γ_lo)) * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) := by
    intro z hz0 hz1 hz2 hz3 A B
    have hzt : z ∈ H.c_ch.target := by
      rw [H.htarget_eq]; exact ⟨hz0 ▸ hu₀, hz1, by rw [hz2, hz3]; exact hθ_mem⟩
    let x := H.c_ch.symm z
    have hx_src : x ∈ H.c_ch.source := H.c_ch.map_target hzt
    have hcx : H.c_ch x = z := H.c_ch.right_inv hzt
    have hbd_z := hbd z (Set.mem_singleton_iff.mpr hz0) hz1
      (Set.mem_singleton_iff.mpr (Prod.ext hz2 hz3))
    let idx : Fin 2 → Fin 4 := fun a => if a = 0 then 2 else 3
    let cE : Fin 2 → Fin 2 → ℝ := fun K a =>
      (mvfderiv I₄ H.c_ch x (screenField4 H.E₁ H.E₂ K x)) (idx a)
    have hcE_sq : ∀ K : Fin 2, (cE K 0) ^ 2 + (cE K 1) ^ 2 ≤ 1 / γ_lo := by
      intro K
      have hK_norm : g.form x (screenField4 H.E₁ H.E₂ K x) (screenField4 H.E₁ H.E₂ K x) = 1 := by
        fin_cases K
        · exact (H.hE_orthonormal x hx_src).1
        · exact (H.hE_orthonormal x hx_src).2.1
      have hK_scr : screenField4 H.E₁ H.E₂ K x =
          cE K 0 • AtlasChart.field H.c_ch (basisVec4 (idx 0)) x +
          cE K 1 • AtlasChart.field H.c_ch (basisVec4 (idx 1)) x := by
        have hscr_x := H.hE_in_screen x hx_src
        fin_cases K
        · exact H.screen_tangent_decomp4 hx_src hscr_x.1 hscr_x.2.1
        · exact H.screen_tangent_decomp4 hx_src hscr_x.2.2.1 hscr_x.2.2.2
      have hform_γ : g.form x (screenField4 H.E₁ H.E₂ K x) (screenField4 H.E₁ H.E₂ K x) =
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * cE K a * cE K b := by
        conv_lhs => rw [hK_scr]
        have hpair : ∀ a b : Fin 2,
            g.form x (AtlasChart.field H.c_ch (basisVec4 (idx a)) x)
              (AtlasChart.field H.c_ch (basisVec4 (idx b)) x) = H.γ_ch z a b := by
          intro a b
          have hm := H.hmetric_eq z hzt (idx a) (idx b)
          dsimp [metricInChart4] at hm
          change g.form x (AtlasChart.field H.c_ch (basisVec4 (idx a)) x)
            (AtlasChart.field H.c_ch (basisVec4 (idx b)) x) = _ at hm
          rw [hm, oneSidedDoubleNullMetricMat4_ang]
        simp only [map_add, map_smul, add_apply,
          smul_apply, smul_eq_mul, hpair, Fin.sum_univ_two]
        ring
      have hlo := (hbd_z.2.2.1 (cE K)).1
      rw [← hform_γ, hK_norm] at hlo
      exact (le_div_iff₀' hγ_lo_pos).mpr hlo
    have hcE_abs : ∀ K a : Fin 2, |cE K a| ≤ 1 / Real.sqrt γ_lo := by
      intro K a
      have hsq_le : (cE K a) ^ 2 ≤ 1 / γ_lo := by
        have h := hcE_sq K
        fin_cases a <;> dsimp at * <;> nlinarith [sq_nonneg (cE K 0), sq_nonneg (cE K 1)]
      rw [← Real.sqrt_sq_eq_abs]
      calc
        Real.sqrt ((cE K a) ^ 2) ≤ Real.sqrt (1 / γ_lo) := Real.sqrt_le_sqrt hsq_le
        _ = 1 / Real.sqrt γ_lo := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hchi_eq := H.chiScreen4_eq_pderiv_γ D hblow.hD_compat hblow.hD_torsion hx_src A B
    dsimp only at hchi_eq
    rw [hcx] at hchi_eq
    have hΩz_pos : 0 < H.Ω_ch z := H.Ω_ch_pos hzt
    change |chiScreen4 g D H.e₄_aff H.E₁ H.E₂ A B x| ≤ _
    rw [hchi_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (H.Ω_ch z) ^ 2))]
    have hsum_le :
        |∑ a : Fin 2, ∑ b : Fin 2, cE A a * cE B b * pderivScreenMat4 1 H.γ_ch z a b| ≤
          (1 / γ_lo) * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) := by
      unfold screenMatAbsSum2
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul, abs_mul]
      have hprod_c : |cE A a| * |cE B b| ≤ 1 / γ_lo := by
        calc
          |cE A a| * |cE B b| ≤ (1 / Real.sqrt γ_lo) * (1 / Real.sqrt γ_lo) :=
            mul_le_mul (hcE_abs A a) (hcE_abs B b) (abs_nonneg _) (by positivity)
          _ = 1 / γ_lo := by
            have hs_ne : Real.sqrt γ_lo ≠ 0 := (Real.sqrt_pos.mpr hγ_lo_pos).ne'
            field_simp [hs_ne]
            rw [Real.sq_sqrt hγ_lo_pos.le]
      exact mul_le_mul_of_nonneg_right hprod_c (abs_nonneg _)
    calc
      (1 / (2 * (H.Ω_ch z) ^ 2)) *
          |∑ a : Fin 2, ∑ b : Fin 2, cE A a * cE B b * pderivScreenMat4 1 H.γ_ch z a b|
        ≤ (1 / (2 * (H.Ω_ch z) ^ 2)) *
            ((1 / γ_lo) * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (2 * (H.Ω_ch z) ^ 2 * γ_lo)) * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) := by
          ring
  -- Verify τ_real ∈ L¹([u_b0, ∞)) and |τ_real| ≤ C_τ
  have hτ_pointwise : ∀ s ≥ u_b0,
      |τ_real s| ≤ (C_K / γ_lo) * H.M_V (redshiftCoordV κ s) * Real.exp (-2 * κ * s) := by
    intro s hs
    have hVs : redshiftCoordV κ s ∈ Set.Ioo (-H.V_0) 0 := hV_in_Ioo s hs
    have hzt : z_gen s ∈ H.c_ch.target := hz_target s hs
    have hΩ_ne : H.Ω_ch (z_gen s) ≠ 0 := (H.Ω_ch_pos hzt).ne'
    have hb00 := hchi_bound (z_gen s) rfl hVs rfl rfl 0 0
    have hb11 := hchi_bound (z_gen s) rfl hVs rfl rfl 1 1
    have htr_le : |trChi4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)| ≤
        (1 / ((H.Ω_ch (z_gen s)) ^ 2 * γ_lo)) *
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := by
      unfold trChi4
      calc
        |chiScreen4 g D H.e₄_aff H.E₁ H.E₂ 0 0 (γ_EF s) +
          chiScreen4 g D H.e₄_aff H.E₁ H.E₂ 1 1 (γ_EF s)|
          ≤ |chiScreen4 g D H.e₄_aff H.E₁ H.E₂ 0 0 (γ_EF s)| +
            |chiScreen4 g D H.e₄_aff H.E₁ H.E₂ 1 1 (γ_EF s)| := abs_add_le _ _
        _ ≤ (1 / (2 * (H.Ω_ch (z_gen s)) ^ 2 * γ_lo)) *
              screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) +
            (1 / (2 * (H.Ω_ch (z_gen s)) ^ 2 * γ_lo)) *
              screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := add_le_add hb00 hb11
        _ = (1 / ((H.Ω_ch (z_gen s)) ^ 2 * γ_lo)) *
              screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := by ring
    have hγ_le_M : screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) ≤
        C_K * H.M_V (redshiftCoordV κ s) := by
      have hbd_s := (hbd (z_gen s) rfl hVs rfl).2.2.2.2.2.2.2.1
      have hz1_eq : (z_gen s) 1 = redshiftCoordV κ s := rfl
      rw [hz1_eq] at hbd_s
      have h1 : 0 ≤ |pderiv4 1 H.Ω_ch (z_gen s)| := abs_nonneg _
      have h2 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) (z_gen s)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) (z_gen s)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    dsimp [τ_real]
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_ne_zero hΩ_ne), abs_of_pos (Real.exp_pos _)]
    calc
      (H.Ω_ch (z_gen s)) ^ 2 * Real.exp (-2 * κ * s) *
          |trChi4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)|
        ≤ (H.Ω_ch (z_gen s)) ^ 2 * Real.exp (-2 * κ * s) *
            ((1 / ((H.Ω_ch (z_gen s)) ^ 2 * γ_lo)) *
              screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s))) :=
          mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = (1 / γ_lo) * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) *
            Real.exp (-2 * κ * s) := by field_simp [hΩ_ne, hγ_lo_pos.ne']
      _ ≤ (1 / γ_lo) * (C_K * H.M_V (redshiftCoordV κ s)) * Real.exp (-2 * κ * s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hγ_le_M (by positivity)) (Real.exp_pos _).le
      _ = (C_K / γ_lo) * H.M_V (redshiftCoordV κ s) * Real.exp (-2 * κ * s) := by ring
  have hτ_l1 : IntegrableOn τ_real (Set.Ici u_b0) := by
    have hM_sub := integrableOn_comp_redshiftCoordV hκ hblow.hV_in_collar H.hM_V_cont
      (fun V hV => le_trans zero_le_one (H.hM_V_ge_one V hV)) H.hM_V_l1
    have hdom := hM_sub.const_mul (C_K / γ_lo)
    refine hdom.mono' (hτ_cont.aestronglyMeasurable measurableSet_Ici) ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs]
    calc
      |τ_real s| ≤ (C_K / γ_lo) * H.M_V (redshiftCoordV κ s) * Real.exp (-2 * κ * s) :=
        hτ_pointwise s hs
      _ = (C_K / γ_lo) * (H.M_V (redshiftCoordV κ s) * Real.exp (-2 * κ * s)) := by ring
  let C_τ : ℝ := (2 * κ * C_K / γ_lo) * max C_sup 0
  have hτ_bdd : ∀ s ≥ u_b0, |τ_real s| ≤ C_τ := by
    intro s hs
    have hVs : redshiftCoordV κ s ∈ Set.Ioo (-H.V_0) 0 := hV_in_Ioo s hs
    have hsup_s : (-redshiftCoordV κ s) * H.M_V (redshiftCoordV κ s) ≤ max C_sup 0 :=
      (hM_sup (redshiftCoordV κ s) hVs).trans (le_max_left _ _)
    have hexp_eq : Real.exp (-2 * κ * s) = 2 * κ * (-redshiftCoordV κ s) := by
      unfold redshiftCoordV
      field_simp [hκ.ne']
    calc
      |τ_real s| ≤ (C_K / γ_lo) * H.M_V (redshiftCoordV κ s) * Real.exp (-2 * κ * s) :=
        hτ_pointwise s hs
      _ = (2 * κ * C_K / γ_lo) * ((-redshiftCoordV κ s) * H.M_V (redshiftCoordV κ s)) := by
        rw [hexp_eq]; ring
      _ ≤ (2 * κ * C_K / γ_lo) * max C_sup 0 :=
        mul_le_mul_of_nonneg_left hsup_s (by positivity)
  -- Verify Eddington–Finkelstein ODE for ψ_chi via local affine chart curve γ_loc
  have hode : ∀ s ≥ u_b0,
      HasDerivAt ψ_chi
        (Real.exp (2 * κ * s) * f_LS s -
          ((τ_real s : ℂ) + 2 * Complex.I * (ω_real s : ℂ)) * ψ_chi s) s := by
    intro s hs
    have hzt : z_gen s ∈ H.c_ch.target := hz_target s hs
    have hx_src : γ_EF s ∈ H.c_ch.source := H.c_ch.map_target hzt
    have hΩ_pos : 0 < H.Ω_ch (z_gen s) := H.Ω_ch_pos hzt
    let lam₀ : ℝ := (H.Ω_ch (z_gen s))⁻¹ ^ 2
    have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; positivity
    let z_loc : ℝ → Vec4 := fun τ => mkVec4 u₀ (redshiftCoordV κ s + lam₀ * τ) θ.1 θ.2
    have hz_loc0 : z_loc 0 = z_gen s := by dsimp [z_loc, z_gen]; simp
    have hz_loc_smooth : ContDiff ℝ (⊤ : ℕ∞) z_loc :=
      contDiff_mkVec4 contDiff_const (contDiff_const.add (contDiff_const.mul contDiff_id))
        contDiff_const contDiff_const
    let γ_loc : ℝ → M := fun τ => H.c_ch.symm (z_loc τ)
    have hγ_loc0 : γ_loc 0 = γ_EF s := by dsimp [γ_loc, γ_EF]; rw [hz_loc0]
    have hγ_loc_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_loc 0 :=
      (contMDiffAt_symm_of_mem_maximalAtlas H.hc_ch_atlas (hz_loc0.symm ▸ hzt)).comp 0
        hz_loc_smooth.contDiffAt.contMDiffAt
    have hvel_loc : curveVelocity4 γ_loc 0 = H.e₄_aff (γ_loc 0) := by
      have hx0_s : γ_loc 0 ∈ H.c_ch.source := hγ_loc0.symm ▸ hx_src
      rw [H.tangent_decomp4 hx0_s (curveVelocity4 γ_loc 0),
          H.tangent_decomp4 hx0_s (H.e₄_aff (γ_loc 0))]
      suffices hmv : (mvfderiv I₄ H.c_ch (γ_loc 0)) (curveVelocity4 γ_loc 0) =
          (mvfderiv I₄ H.c_ch (γ_loc 0)) (H.e₄_aff (γ_loc 0)) by rw [hmv]
      have hrhs : (mvfderiv I₄ H.c_ch (γ_loc 0)) (H.e₄_aff (γ_loc 0)) = lam₀ • basisVec4 1 := by
        unfold OneSidedCauchyHorizonCollar4.e₄_aff
        rw [map_smul, hγ_loc0, H.c_ch.right_inv hzt]
        change lam₀ • mfderiv I₄ I₄ H.c_ch (γ_EF s)
          (AtlasChart.field H.c_ch (basisVec4 1) (γ_EF s)) = lam₀ • basisVec4 1
        rw [AtlasChart.push_field H.c_ch H.hc_ch_atlas (basisVec4 1) hx_src]
      have hdz_at : HasDerivAt z_loc (lam₀ • basisVec4 1) 0 := by
        have hd1 : HasDerivAt (fun τ : ℝ => redshiftCoordV κ s + lam₀ * τ) lam₀ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam₀).const_add (redshiftCoordV κ s)
        have hd_sum : HasDerivAt
            (fun τ : ℝ => u₀ • basisVec4 0 + (redshiftCoordV κ s + lam₀ * τ) • basisVec4 1 +
              θ.1 • basisVec4 2 + θ.2 • basisVec4 3)
            (0 + lam₀ • basisVec4 1 + 0 + 0) 0 :=
          (((hasDerivAt_const (0 : ℝ) (u₀ • basisVec4 0)).add
            (hd1.smul_const (basisVec4 1))).add
            (hasDerivAt_const (0 : ℝ) (θ.1 • basisVec4 2))).add
            (hasDerivAt_const (0 : ℝ) (θ.2 • basisVec4 3))
        have hd_sum' : HasDerivAt
            (fun τ : ℝ => u₀ • basisVec4 0 + (redshiftCoordV κ s + lam₀ * τ) • basisVec4 1 +
              θ.1 • basisVec4 2 + θ.2 • basisVec4 3)
            (lam₀ • basisVec4 1) 0 := by simpa using hd_sum
        refine hd_sum'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
        ext i; fin_cases i <;> simp [z_loc, mkVec4, basisVec4_apply]
      have hlhs : (mvfderiv I₄ H.c_ch (γ_loc 0)) (curveVelocity4 γ_loc 0) =
          deriv z_loc 0 := by
        have hc_md : MDifferentiableAt I₄ I₄ H.c_ch (γ_loc 0) :=
          (contMDiffAt_of_mem_maximalAtlas H.hc_ch_atlas (hγ_loc0.symm ▸ hx_src)).mdifferentiableAt
            (by simp)
        have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ_loc 0 := hγ_loc_cm.mdifferentiableAt (by simp)
        have hcomp_mf := mfderiv_comp (0 : ℝ) hc_md hγ_md
        have happ := congrArg (fun L => L (1 : ℝ)) hcomp_mf
        change mfderiv 𝓘(ℝ, ℝ) I₄ (H.c_ch ∘ γ_loc) 0 (1 : ℝ) =
          (mvfderiv I₄ H.c_ch (γ_loc 0)) (curveVelocity4 γ_loc 0) at happ
        rw [← happ]
        have hev : H.c_ch ∘ γ_loc =ᶠ[𝓝 (0 : ℝ)] z_loc := by
          have hnhds : z_loc ⁻¹' H.c_ch.target ∈ 𝓝 (0 : ℝ) :=
            (H.c_ch.open_target.preimage hz_loc_smooth.continuous).mem_nhds (show z_loc 0 ∈ H.c_ch.target by rw [hz_loc0]; exact hzt)
          filter_upwards [hnhds] with τ hτ
          exact H.c_ch.right_inv hτ
        rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
        rfl
      have hdz : deriv z_loc 0 = lam₀ • basisVec4 1 := hdz_at.deriv
      rw [hlhs, hdz, hrhs]
    -- Verify nonvanishing, orthogonality, and screen integrability of H.e₄_aff
    have he₄_ne : H.e₄_aff (γ_loc 0) ≠ 0 := by
      intro h0
      have hf0 := H.form_e₄_aff_eq (hγ_loc0.symm ▸ hx_src)
        (AtlasChart.field H.c_ch (basisVec4 0) (γ_loc 0))
      rw [h0, map_zero, zero_apply] at hf0
      have hp0 : (mvfderiv I₄ H.c_ch (γ_loc 0)
          (AtlasChart.field H.c_ch (basisVec4 0) (γ_loc 0))) 0 = 1 := by
        have hpf : (mvfderiv I₄ H.c_ch (γ_loc 0))
            (AtlasChart.field H.c_ch (basisVec4 0) (γ_loc 0)) = basisVec4 0 :=
          AtlasChart.push_field H.c_ch H.hc_ch_atlas (basisVec4 0) (hγ_loc0.symm ▸ hx_src)
        rw [hpf]
        simp [basisVec4_apply]
      rw [hp0] at hf0; norm_num at hf0
    have hnull_on : ∀ q ∈ H.c_ch.source, g.form q (H.e₄_aff q) (H.e₄_aff q) = 0 := by
      intro q hq
      rw [H.form_e₄_aff_eq hq]
      unfold OneSidedCauchyHorizonCollar4.e₄_aff
      have hpf : (mvfderiv I₄ H.c_ch q) (AtlasChart.field H.c_ch (basisVec4 1) q) = basisVec4 1 :=
        AtlasChart.push_field H.c_ch H.hc_ch_atlas (basisVec4 1) hq
      rw [map_smul, hpf]
      simp [basisVec4_apply]
    have horth₁_on : ∀ q ∈ H.c_ch.source, g.form q (H.e₄_aff q) (H.E₁ q) = 0 := by
      intro q hq; rw [H.form_e₄_aff_eq hq, (H.hE_in_screen q hq).1, mul_zero]
    have horth₂_on : ∀ q ∈ H.c_ch.source, g.form q (H.e₄_aff q) (H.E₂ q) = 0 := by
      intro q hq; rw [H.form_e₄_aff_eq hq, (H.hE_in_screen q hq).2.2.1, mul_zero]
    have hinteg_0 : g.form (γ_loc 0) (H.e₄_aff (γ_loc 0))
        (VectorField.mlieBracket I₄ H.E₁ H.E₂ (γ_loc 0)) = 0 := by
      have hcomm := chiScreen4_sub_comm g D hblow.hD_compat hblow.hD_torsion H.c_ch.open_source
        (hγ_loc0.symm ▸ hx_src) H.e₄_aff_smooth H.hE₁_smooth H.hE₂_smooth horth₁_on horth₂_on
      have h01 := H.chiScreen4_eq_pderiv_γ D hblow.hD_compat hblow.hD_torsion
        (hγ_loc0.symm ▸ hx_src) 0 1
      have h10 := H.chiScreen4_eq_pderiv_γ D hblow.hD_compat hblow.hD_torsion
        (hγ_loc0.symm ▸ hx_src) 1 0
      dsimp only at h01 h10
      have hsymm_pderiv : ∀ a b : Fin 2,
          pderivScreenMat4 1 H.γ_ch (H.c_ch (γ_loc 0)) a b =
          pderivScreenMat4 1 H.γ_ch (H.c_ch (γ_loc 0)) b a := by
        intro a b
        have hz0_t : H.c_ch (γ_loc 0) ∈ H.c_ch.target :=
          H.c_ch.map_source (hγ_loc0.symm ▸ hx_src)
        have hev : (fun w => H.γ_ch w a b) =ᶠ[𝓝 (H.c_ch (γ_loc 0))] fun w => H.γ_ch w b a := by
          filter_upwards [H.c_ch.open_target.mem_nhds hz0_t] with w hw
          exact (H.hγ_symm w hw).apply b a
        unfold pderivScreenMat4 pderiv4
        simp only [Matrix.of_apply]
        rw [hev.fderiv_eq]
      have heq_01_10 :
          chiScreen4 g D H.e₄_aff H.E₁ H.E₂ 0 1 (γ_loc 0) =
          chiScreen4 g D H.e₄_aff H.E₁ H.E₂ 1 0 (γ_loc 0) := by
        rw [h01, h10]
        simp only [Fin.sum_univ_two]
        rw [hsymm_pderiv 0 1]
        ring
      linarith
    have hprop := unpolarized_tidal_shear_propagation4 g D hblow.hD_compat hblow.hD_torsion
      H.c_ch.open_source hγ_loc_cm (hγ_loc0.symm ▸ hx_src) hvel_loc
      H.e₄_aff_smooth H.hE₁_smooth H.hE₂_smooth he₄_ne hnull_on horth₁_on horth₂_on
      (fun q hq => (H.hE_orthonormal q hq).1)
      (fun q hq => (H.hE_orthonormal q hq).2.1)
      (fun q hq => (H.hE_orthonormal q hq).2.2)
      (fun q hq => H.along_e₄_aff_self_zero D hblow.hD_compat hblow.hD_torsion hq)
      hinteg_0
    dsimp only at hprop
    -- Differentiate ψ_loc(τ) := psiChi4 ... (γ_loc τ) at τ = 0, then compose with φ(t)
    let ψ_loc : ℝ → ℂ := fun τ => psiChi4 g D H.e₄_aff H.E₁ H.E₂ (γ_loc τ)
    have hψ_loc_diff : DifferentiableAt ℝ ψ_loc 0 := by
      have hx0_src : γ_loc 0 ∈ H.c_ch.source := hγ_loc0.symm ▸ hx_src
      have hre : DifferentiableAt ℝ (fun τ => chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_loc τ)) 0 := by
        unfold chiHat11_4
        have h00 := contMDiffAt_iff_contDiffAt.mp
          (((hchi_smooth 0 0).contMDiffAt (H.c_ch.open_source.mem_nhds hx0_src)).comp 0 hγ_loc_cm)
        have h11 := contMDiffAt_iff_contDiffAt.mp
          (((hchi_smooth 1 1).contMDiffAt (H.c_ch.open_source.mem_nhds hx0_src)).comp 0 hγ_loc_cm)
        exact ((h00.differentiableAt (by simp)).sub (h11.differentiableAt (by simp))).const_mul _
      have him : DifferentiableAt ℝ (fun τ => chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_loc τ)) 0 := by
        unfold chiHat12_4
        have h01 := contMDiffAt_iff_contDiffAt.mp
          (((hchi_smooth 0 1).contMDiffAt (H.c_ch.open_source.mem_nhds hx0_src)).comp 0 hγ_loc_cm)
        have h10 := contMDiffAt_iff_contDiffAt.mp
          (((hchi_smooth 1 0).contMDiffAt (H.c_ch.open_source.mem_nhds hx0_src)).comp 0 hγ_loc_cm)
        exact ((h01.differentiableAt (by simp)).add (h10.differentiableAt (by simp))).const_mul _
      have heq : ψ_loc = fun τ =>
          (chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_loc τ) : ℂ) +
          (chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_loc τ) : ℂ) * Complex.I := by
        funext τ; apply Complex.ext <;> simp [ψ_loc, psiChi4]
      rw [heq]
      exact (Complex.ofRealCLM.differentiableAt.comp 0 hre).add
        ((Complex.ofRealCLM.differentiableAt.comp 0 him).mul_const Complex.I)
    let φ_map : ℝ → ℝ := fun t => (redshiftCoordV κ t - redshiftCoordV κ s) / lam₀
    have hφ_0 : φ_map s = 0 := by dsimp [φ_map]; simp
    have hφ_deriv : HasDerivAt φ_map ((H.Ω_ch (z_gen s)) ^ 2 * Real.exp (-2 * κ * s)) s := by
      have hdV : HasDerivAt (redshiftCoordV κ) (Real.exp (-2 * κ * s)) s := by
        unfold redshiftCoordV
        have hd := (((hasDerivAt_id s).const_mul (-2 * κ)).exp).const_mul (-(2 * κ)⁻¹)
        refine hd.congr_deriv ?_
        dsimp only [id]; field_simp [hκ.ne']
      have hd_div := (hdV.sub_const (redshiftCoordV κ s)).div_const lam₀
      refine hd_div.congr_deriv ?_
      dsimp [lam₀]
      field_simp [hΩ_pos.ne']
    have hψ_comp_eq : ψ_chi = ψ_loc ∘ φ_map := by
      funext t
      dsimp [ψ_chi, ψ_loc, γ_EF, γ_loc, z_gen, z_loc, φ_map]
      have hlin : redshiftCoordV κ s + lam₀ * ((redshiftCoordV κ t - redshiftCoordV κ s) / lam₀) =
          redshiftCoordV κ t := by
        field_simp [hlam₀_pos.ne']; ring
      rw [hlin]
    rw [hψ_comp_eq]
    have hd_comp := (hφ_0.symm ▸ hψ_loc_diff.hasDerivAt).scomp s hφ_deriv
    refine hd_comp.congr_deriv ?_
    have hderiv_loc : deriv ψ_loc 0 =
        psiAlphaTf4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ (γ_EF s) -
        ((trChi4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ) +
          2 * Complex.I * (omegaSpin4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ)) * ψ_chi s := by
      dsimp [ψ_loc, ψ_chi]
      rw [hγ_loc0] at hprop
      linear_combination hprop
    have hcomp_s : (ψ_loc ∘ φ_map) s = ψ_chi s := by rw [← hψ_comp_eq]
    rw [hcomp_s, hφ_0, Complex.real_smul, hderiv_loc]
    have hexp_f : (Real.exp (2 * κ * s) : ℂ) * f_LS s =
        (((H.Ω_ch (z_gen s)) ^ 2 * Real.exp (-2 * κ * s) : ℝ) : ℂ) *
          psiAlphaTf4 g D hs_D hblow.hD_torsion H.e₄_aff H.E₁ H.E₂ (γ_EF s) := by
      dsimp [f_LS, OneSidedCauchyHorizonCollar4.fLS, z_gen, γ_EF]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 1
      have hprod : Real.exp (2 * κ * s) * ((H.Ω_ch (mkVec4 u₀ (redshiftCoordV κ s) θ.1 θ.2)) ^ 2 *
          Real.exp (-4 * κ * s)) =
          (H.Ω_ch (mkVec4 u₀ (redshiftCoordV κ s) θ.1 θ.2)) ^ 2 *
            (Real.exp (2 * κ * s) * Real.exp (-4 * κ * s)) := by ring
      rw [hprod, ← Real.exp_add]
      have harg : 2 * κ * s + -4 * κ * s = -2 * κ * s := by ring
      rw [harg]
    rw [hexp_f]
    dsimp [τ_real, ω_real]
    simp only [Complex.ofReal_mul]
    ring
  -- Apply redshift_curvature_to_shear_Lp_blowup to obtain shear L^p blow-up!
  have hnot_psi_lp := redshift_curvature_to_shear_Lp_blowup hu_b0 hκ hblow.hq_nn hp
    hψ_c1 hf_c1 hτ_cont hω_cont hτ_l1 hτ_bdd hω_bdd hf_bdd hdf_bdd hode hf_blowup
  -- Contradict hnot_psi_lp using h_γ_lp and ‖ψ_chi(s)‖ ≤ C_ψ * screenMatAbsSum2 (∂_V γ)
  let C_ψ : ℝ := 1 / (Ω_lo ^ 2 * γ_lo)
  have hC_ψ_nn : 0 ≤ C_ψ := by dsimp [C_ψ]; positivity
  have hψ_le_γ : ∀ s ≥ u_b0,
      ‖ψ_chi s‖ ≤ C_ψ * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := by
    intro s hs
    have hVs : redshiftCoordV κ s ∈ Set.Ioo (-H.V_0) 0 := hV_in_Ioo s hs
    have hΩ_lo_s : Ω_lo ≤ H.Ω_ch (z_gen s) := (hbd (z_gen s) rfl hVs rfl).1
    have hinv_Ω : (1 / (2 * (H.Ω_ch (z_gen s)) ^ 2 * γ_lo)) ≤ (1 / (2 * Ω_lo ^ 2 * γ_lo)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : Ω_lo ^ 2 ≤ (H.Ω_ch (z_gen s)) ^ 2 :=
        pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lo_s 2
      nlinarith
    have hS_nn : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb_all : ∀ A B : Fin 2,
        |chiScreen4 g D H.e₄_aff H.E₁ H.E₂ A B (γ_EF s)| ≤
          (1 / (2 * Ω_lo ^ 2 * γ_lo)) *
            screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := fun A B =>
      (hchi_bound (z_gen s) rfl hVs rfl rfl A B).trans
        (mul_le_mul_of_nonneg_right hinv_Ω hS_nn)
    have hre_le : |chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)| ≤
        (1 / (2 * Ω_lo ^ 2 * γ_lo)) *
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := by
      unfold chiHat11_4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [(abs_sub _ _).trans (add_le_add (hb_all 0 0) (hb_all 1 1))]
    have him_le : |chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)| ≤
        (1 / (2 * Ω_lo ^ 2 * γ_lo)) *
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := by
      unfold chiHat12_4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [(abs_add_le _ _).trans (add_le_add (hb_all 0 1) (hb_all 1 0))]
    have hcsum : ψ_chi s =
        (chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ) +
        (chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ψ_chi, psiChi4]
    rw [hcsum]
    calc
      ‖(chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ) +
        (chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ) * Complex.I‖
        ≤ ‖(chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ)‖ +
          ‖(chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |chiHat11_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)| +
          |chiHat12_4 g D H.e₄_aff H.E₁ H.E₂ (γ_EF s)| := by
          simp [Complex.norm_real]
      _ ≤ (1 / (2 * Ω_lo ^ 2 * γ_lo)) *
            screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) +
          (1 / (2 * Ω_lo ^ 2 * γ_lo)) *
            screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := add_le_add hre_le him_le
      _ = C_ψ * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) := by
          dsimp [C_ψ]; ring
  have hG_cont : ContinuousOn
      (fun V : ℝ => (screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u₀ V θ.1 θ.2))) ^ p)
      (Set.Ioo (-H.V_0) 0) := by
    have hmap_cont : Continuous (fun V : ℝ => mkVec4 u₀ V θ.1 θ.2) :=
      (contDiff_mkVec4 (n := (⊤ : ℕ∞)) contDiff_const contDiff_id
        contDiff_const contDiff_const).continuous
    have hsum_cont : ContinuousOn
        (fun V : ℝ => screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u₀ V θ.1 θ.2)))
        (Set.Ioo (-H.V_0) 0) := by
      unfold screenMatAbsSum2 pderivScreenMat4
      refine continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ => ?_
      simp only [Matrix.of_apply]
      have hpd_cont : ContinuousOn (pderiv4 1 (fun w => H.γ_ch w a b)) H.c_ch.target := by
        intro w hw
        have hwy := (H.hγ_smooth a b).contDiffAt (H.c_ch.open_target.mem_nhds hw)
        exact (contDiffAt_pderiv4 (n := 0) 1 hwy (by simp)).continuousAt.continuousWithinAt
      exact (hpd_cont.comp hmap_cont.continuousOn fun V hV => by
        rw [H.htarget_eq]; exact ⟨hu₀, hV, hθ_mem⟩).abs
    exact hsum_cont.rpow_const fun V _ => Or.inr (by linarith)
  have hG_sub := (integrableOn_comp_redshiftCoordV hκ hblow.hV_in_collar hG_cont
    (fun V _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) p)
    h_γ_lp).const_mul (C_ψ ^ p)
  have hψ_cont_lp : ContinuousOn (fun s : ℝ => ‖ψ_chi s‖ ^ p * Real.exp (-2 * κ * s))
      (Set.Ici u_b0) :=
    ((hψ_c1.continuousOn.norm).rpow_const fun _ _ => Or.inr (by linarith)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine hnot_psi_lp (hG_sub.mono' (hψ_cont_lp.aestronglyMeasurable measurableSet_Ici) ?_)
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Filter.Eventually.of_forall fun s hs => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.exp_pos _).le)]
  have hS_nn : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrpow_le : ‖ψ_chi s‖ ^ p ≤
      C_ψ ^ p * (screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s))) ^ p := by
    rw [← Real.mul_rpow hC_ψ_nn hS_nn]
    exact Real.rpow_le_rpow (norm_nonneg _) (hψ_le_γ s hs) (by linarith)
  calc
    ‖ψ_chi s‖ ^ p * Real.exp (-2 * κ * s)
      ≤ (C_ψ ^ p * (screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s))) ^ p) *
          Real.exp (-2 * κ * s) :=
        mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
    _ = C_ψ ^ p * ((screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_gen s))) ^ p *
          Real.exp (-2 * κ * s)) := by ring

/-! ## Section 2.1: Angular Density Cone and Nonlinear Screen Weight `A_p` (`1 < p ≤ 2`) -/

/-- Exact 2D Lebesgue measure of `Metric.closedBall x r` on `ℝ × ℝ` (`dist` = sup metric):
`volume (Metric.closedBall x r) = ENNReal.ofReal (4 * r ^ 2)` for `0 ≤ r`. -/
lemma volume_closedBall_plane (x : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (4 * r ^ 2) := by
  have hprod : Metric.closedBall x r =
      Metric.closedBall x.1 r ×ˢ Metric.closedBall x.2 r := by
    ext ⟨y₁, y₂⟩
    simp [Metric.mem_closedBall, Prod.dist_eq]
  rw [hprod, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Upper-semicontinuity / Borel measurability of `x ↦ ν (Metric.closedBall x r)` on `ℝ × ℝ` for any
finite Borel measure `ν`: every superlevel set `{x | c ≤ ν (Metric.closedBall x r)}` is closed. -/
private lemma isClosed_superlevel_closedBall_plane
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (r : ℝ) (c : ℝ≥0∞) :
    IsClosed {x : ℝ × ℝ | c ≤ ν (Metric.closedBall x r)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x₀ hseq_mem hseq_lim
  have hpoint : ∀ y : ℝ × ℝ,
      (Filter.limsup (fun n : ℕ =>
        (Metric.closedBall (seq n) r).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) y) Filter.atTop) ≤
      (Metric.closedBall x₀ r).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall x₀ r
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun n => ?_)
      by_cases hyn : y ∈ Metric.closedBall (seq n) r
      · simp [Set.indicator_of_mem hyn]
      · simp [Set.indicator_of_notMem hyn]
    · rw [Set.indicator_of_notMem hy]
      have hdist_gt : r < dist y x₀ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hy)
      have hev_out : ∀ᶠ n : ℕ in Filter.atTop, y ∉ Metric.closedBall (seq n) r := by
        have hlim_dist : Filter.Tendsto (fun n => dist y (seq n)) Filter.atTop (𝓝 (dist y x₀)) :=
          Filter.Tendsto.dist tendsto_const_nhds hseq_lim
        filter_upwards [hlim_dist.eventually (lt_mem_nhds hdist_gt)] with n hn
        simpa [Metric.mem_closedBall, not_le] using hn
      have hev0 : (fun n : ℕ =>
          (Metric.closedBall (seq n) r).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) y) =ᶠ[Filter.atTop]
          fun _ => (0 : ℝ≥0∞) := by
        filter_upwards [hev_out] with n hn
        exact Set.indicator_of_notMem hn _
      rw [Filter.limsup_congr hev0, Filter.limsup_const]
  have hrev := MeasureTheory.limsup_lintegral_le (μ := ν)
    (f := fun n : ℕ => (Metric.closedBall (seq n) r).indicator (1 : (ℝ × ℝ) → ℝ≥0∞))
    (fun _ => (1 : ℝ≥0∞))
    (fun n => measurable_const.indicator Metric.isClosed_closedBall.measurableSet)
    (fun n => Filter.Eventually.of_forall fun y => by
      by_cases h : y ∈ Metric.closedBall (seq n) r <;> simp [h])
    (by simp)
  have hlhs : Filter.limsup (fun n : ℕ => ν (Metric.closedBall (seq n) r)) Filter.atTop ≥ c := by
    refine le_trans ?_ (Filter.liminf_le_limsup (h := by isBoundedDefault) (h' := by isBoundedDefault))
    exact Filter.le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall hseq_mem)
  calc
    c ≤ Filter.limsup (fun n : ℕ => ν (Metric.closedBall (seq n) r)) Filter.atTop := hlhs
    _ = Filter.limsup (fun n : ℕ =>
          ∫⁻ y, (Metric.closedBall (seq n) r).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) y ∂ν) Filter.atTop := by
        congr 1; ext n; rw [MeasureTheory.lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        simp
    _ ≤ ∫⁻ y, Filter.limsup (fun n : ℕ =>
          (Metric.closedBall (seq n) r).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) y) Filter.atTop ∂ν := hrev
    _ ≤ ∫⁻ y, (Metric.closedBall x₀ r).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) y ∂ν :=
        MeasureTheory.lintegral_mono hpoint
    _ = ν (Metric.closedBall x₀ r) := by
        rw [MeasureTheory.lintegral_indicator Metric.isClosed_closedBall.measurableSet]; simp

/-- **Compact Lower-Density Selection Lemma on `ℝ × ℝ` (Li, Lemma 3.1):**
If `ν` is a finite Borel measure on `ℝ × ℝ` dominated by `ENNReal.ofReal C_ν • volume` and
`0 < ν K_ang` on a compact set `K_ang ⊆ ℝ × ℝ`, then there exist a compact subset `J ⊆ K_ang` with
`0 < volume J` and constants `d₀ > 0`, `r₀ > 0` such that
`ENNReal.ofReal d₀ * volume (Metric.closedBall x r) ≤ ν (Metric.closedBall x r)` for all `x ∈ J`
and `r ∈ (0, r₀]`. -/
lemma exists_compact_lower_density_subset_plane
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {K_ang : Set (ℝ × ℝ)} (hK_comp : IsCompact K_ang)
    {C_ν : ℝ} (hν_le : ν ≤ ENNReal.ofReal C_ν • volume)
    (hν_pos : 0 < ν K_ang) :
    ∃ (J : Set (ℝ × ℝ)) (d₀ r₀ : ℝ),
      IsCompact J ∧ J ⊆ K_ang ∧ 0 < volume J ∧ 0 < d₀ ∧ 0 < r₀ ∧
      ∀ x ∈ J, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
        ENNReal.ofReal d₀ * volume (Metric.closedBall x r) ≤ ν (Metric.closedBall x r) := by
  have hν_ac : ν ≪ volume :=
    MeasureTheory.Measure.absolutelyContinuous_of_le_smul hν_le
  have hwd : volume.withDensity (ν.rnDeriv volume) = ν :=
    MeasureTheory.Measure.withDensity_rnDeriv_eq ν volume hν_ac
  have hlint_pos : 0 < ∫⁻ x in K_ang, ν.rnDeriv volume x ∂volume := by
    rw [← MeasureTheory.withDensity_apply _ hK_comp.measurableSet, hwd]
    exact hν_pos
  have hex_m : ∃ m : ℕ,
      0 < volume {x ∈ K_ang | ENNReal.ofReal (2 / ((m : ℝ) + 1)) ≤ ν.rnDeriv volume x} := by
    by_contra hall0
    push Not at hall0
    let S_pos := {x ∈ K_ang | 0 < ν.rnDeriv volume x}
    have hcov : S_pos ⊆ ⋃ m : ℕ,
        {x ∈ K_ang | ENNReal.ofReal (2 / ((m : ℝ) + 1)) ≤ ν.rnDeriv volume x} := by
      rintro x ⟨hxK, hx_pos⟩
      by_cases htop : ν.rnDeriv volume x = ⊤
      · refine Set.mem_iUnion.mpr ⟨0, hxK, ?_⟩
        rw [htop]; exact le_top
      · have hr_pos : 0 < (ν.rnDeriv volume x).toReal :=
          ENNReal.toReal_pos hx_pos.ne' htop
        obtain ⟨m, hm⟩ := exists_nat_gt (2 / (ν.rnDeriv volume x).toReal)
        refine Set.mem_iUnion.mpr ⟨m, hxK, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have hm' : 2 < ((m : ℝ) + 1) * (ν.rnDeriv volume x).toReal := by
          have h1 := (div_lt_iff₀ hr_pos).mp hm
          nlinarith
        linarith
    have hS_zero : volume S_pos = 0 :=
      le_antisymm ((measure_mono hcov).trans
        (measure_iUnion_null fun m => le_antisymm (hall0 m) zero_le).le) zero_le
    have hlint_zero : ∫⁻ x in K_ang, ν.rnDeriv volume x ∂volume = 0 := by
      rw [MeasureTheory.lintegral_eq_zero_iff (ν.measurable_rnDeriv volume)]
      rw [Filter.EventuallyEq, ae_restrict_iff' hK_comp.measurableSet]
      have hae_not : ∀ᵐ x ∂volume, x ∉ S_pos := by
        rw [ae_iff]; simpa using hS_zero
      filter_upwards [hae_not] with x hx_not hxK
      by_contra hne
      exact hx_not ⟨hxK, pos_iff_ne_zero.mpr hne⟩
    exact hlint_pos.ne' hlint_zero
  obtain ⟨m₀, hm₀_pos⟩ := hex_m
  let d₀ : ℝ := 1 / ((m₀ : ℝ) + 1)
  have hd₀_pos : 0 < d₀ := by dsimp [d₀]; positivity
  let Y₀ : Set (ℝ × ℝ) := {x ∈ K_ang | ENNReal.ofReal (2 * d₀) ≤ ν.rnDeriv volume x}
  have hY₀_eq : Y₀ = {x ∈ K_ang | ENNReal.ofReal (2 / ((m₀ : ℝ) + 1)) ≤ ν.rnDeriv volume x} := by
    dsimp [Y₀, d₀]; simp_rw [mul_one_div]
  have hY₀_pos : 0 < volume Y₀ := hY₀_eq ▸ hm₀_pos
  have hY₀_meas : MeasurableSet Y₀ :=
    hK_comp.measurableSet.inter (measurableSet_le measurable_const (ν.measurable_rnDeriv volume))
  have hae_rn := Besicovitch.ae_tendsto_rnDeriv ν volume
  let A_seq : ℕ → Set (ℝ × ℝ) := fun n =>
    Y₀ ∩ ⋂ (q : ℚ) (_ : 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / ((n : ℝ) + 1)),
      {x : ℝ × ℝ | ENNReal.ofReal ((3 / 2 : ℝ) * d₀ * (4 * (q : ℝ) ^ 2)) ≤
        ν (Metric.closedBall x (q : ℝ))}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A_seq n) := fun n =>
    hY₀_meas.inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      (isClosed_superlevel_closedBall_plane ν (q : ℝ) _).measurableSet)
  have hex_n : ∃ n : ℕ, 0 < volume (A_seq n) := by
    let G_tend := {x : ℝ × ℝ |
      Filter.Tendsto (fun r => ν (Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 (ν.rnDeriv volume x))}
    have hG_ae : volume G_tendᶜ = 0 := by rwa [ae_iff] at hae_rn
    have hYG_pos : 0 < volume (Y₀ ∩ G_tend) := by
      have hunion : Y₀ = (Y₀ ∩ G_tend) ∪ (Y₀ \ G_tend) := (Set.inter_union_sdiff _ _).symm
      have hdiff_zero : volume (Y₀ \ G_tend) = 0 :=
        le_antisymm ((measure_mono (fun _ hx => hx.2)).trans hG_ae.le) zero_le
      have hle : volume Y₀ ≤ volume (Y₀ ∩ G_tend) + volume (Y₀ \ G_tend) := by
        conv_lhs => rw [hunion]
        exact measure_union_le _ _
      rw [hdiff_zero, add_zero] at hle
      exact lt_of_lt_of_le hY₀_pos hle
    have hYG_sub : Y₀ ∩ G_tend ⊆ ⋃ n : ℕ, A_seq n := by
      rintro x ⟨hxY, hxG⟩
      have h32_lt : ENNReal.ofReal ((3 / 2 : ℝ) * d₀) < ν.rnDeriv volume x :=
        lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)) hxY.2
      have hev := hxG.eventually (Ioi_mem_nhds h32_lt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      refine Set.mem_iUnion.mpr ⟨n, hxY, Set.mem_iInter.mpr fun q => Set.mem_iInter.mpr fun hq => ?_⟩
      have hq_lt_δ : (q : ℝ) < δ := by
        have h1 : 1 / ((n : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hδ_pos).mp hn
          linarith
        exact lt_of_le_of_lt hq.2 h1
      have hratio : ENNReal.ofReal ((3 / 2 : ℝ) * d₀) <
          ν (Metric.closedBall x (q : ℝ)) / volume (Metric.closedBall x (q : ℝ)) :=
        hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hq.1]; exact hq_lt_δ) hq.1
      have hvol_q : volume (Metric.closedBall x (q : ℝ)) = ENNReal.ofReal (4 * (q : ℝ) ^ 2) :=
        volume_closedBall_plane x hq.1.le
      have hvol_ne0 : volume (Metric.closedBall x (q : ℝ)) ≠ 0 := by
        rw [hvol_q]; exact (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hq.1))).ne'
      have hvol_net : volume (Metric.closedBall x (q : ℝ)) ≠ ⊤ := by
        rw [hvol_q]; exact ENNReal.ofReal_ne_top
      have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hvol_ne0) (Or.inl hvol_net)).mp hratio
      have h32_nn : 0 ≤ (3 / 2 : ℝ) * d₀ := by positivity
      rw [hvol_q, ← ENNReal.ofReal_mul h32_nn] at hmul
      exact hmul.le
    by_contra hall0
    push Not at hall0
    have hzero : volume (⋃ n : ℕ, A_seq n) = 0 :=
      measure_iUnion_null fun n => le_antisymm (hall0 n) zero_le
    exact hYG_pos.ne' (le_antisymm ((measure_mono hYG_sub).trans hzero.le) zero_le)
  obtain ⟨n₀, hn₀_pos⟩ := hex_n
  obtain ⟨J, hJ_sub, hJ_comp, hJ_pos⟩ :=
    (hA_meas n₀).exists_lt_isCompact hn₀_pos
  let r₀ : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  refine ⟨J, d₀, r₀, hJ_comp, hJ_sub.trans (Set.inter_subset_left.trans fun x hx => hx.1),
    hJ_pos, hd₀_pos, hr₀_pos, ?_⟩
  intro x hxJ r ⟨hr_pos, hr_le⟩
  have hxA : x ∈ A_seq n₀ := hJ_sub hxJ
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show (9 / 10 : ℝ) * r < r by linarith)
  have hq_pos : 0 < (q : ℝ) := lt_trans (mul_pos (by norm_num) hr_pos) hq_lo
  have hq_le_r0 : (q : ℝ) ≤ 1 / ((n₀ : ℝ) + 1) := hq_hi.le.trans hr_le
  have hx_q : ENNReal.ofReal ((3 / 2 : ℝ) * d₀ * (4 * (q : ℝ) ^ 2)) ≤
      ν (Metric.closedBall x (q : ℝ)) := by
    have hmem := hxA.2
    rw [Set.mem_iInter] at hmem
    have hmem_q := hmem q
    rw [Set.mem_iInter] at hmem_q
    exact hmem_q ⟨hq_pos, hq_le_r0⟩
  calc
    ENNReal.ofReal d₀ * volume (Metric.closedBall x r)
      = ENNReal.ofReal (d₀ * (4 * r ^ 2)) := by
        rw [volume_closedBall_plane x hr_pos.le, ← ENNReal.ofReal_mul hd₀_pos.le]
    _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) * d₀ * (4 * (q : ℝ) ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : ((9 / 10 : ℝ) * r) ^ 2 ≤ (q : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq_lo.le 2
        nlinarith
    _ ≤ ν (Metric.closedBall x (q : ℝ)) := hx_q
    _ ≤ ν (Metric.closedBall x r) := measure_mono (Metric.closedBall_subset_closedBall hq_hi.le)

/-- Nonlinear sub-quadratic optical weight `A_p(t) = t / (1 + t)^{2 - p}` for `t ≥ 0` (`0` for
`t < 0`), from Y. Li, Lemma 3.2 (`1 < p ≤ 2`). -/
private lemma if_true_of {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  split_ifs
  rfl

private lemma if_false_of {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : ¬c) :
    (if c then a else b) = b := by
  split_ifs
  rfl

def screenWeightAp (p t : ℝ) : ℝ :=
  if 0 ≤ t then t / (1 + t) ^ (2 - p) else 0

/-- Companion quadratic-like energy weight `G_p(t) = t A_p(t)` (`t ≥ 0`). -/
def screenWeightGp (p t : ℝ) : ℝ :=
  if 0 ≤ t then t * screenWeightAp p t else 0

lemma screenWeightAp_nonneg (p t : ℝ) : 0 ≤ screenWeightAp p t := by
  unfold screenWeightAp
  split_ifs with ht
  · exact div_nonneg ht (Real.rpow_pos_of_pos (by linarith) _).le
  · exact le_rfl

lemma screenWeightGp_nonneg (p t : ℝ) : 0 ≤ screenWeightGp p t := by
  unfold screenWeightGp
  split_ifs with ht
  · exact mul_nonneg ht (screenWeightAp_nonneg p t)
  · exact le_rfl

lemma screenWeightAp_le_self {p t : ℝ} (hp : p ≤ 2) (ht : 0 ≤ t) :
    screenWeightAp p t ≤ t := by
  unfold screenWeightAp
  rw [if_true_of ht]
  refine div_le_self ht ?_
  exact Real.one_le_rpow (by linarith) (by linarith)

lemma screenWeightAp_le_rpow {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ht : 0 ≤ t) :
    screenWeightAp p t ≤ t ^ (p - 1) := by
  unfold screenWeightAp
  rw [if_true_of ht]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_div, Real.zero_rpow (by linarith)]
  · rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    calc
      t = t ^ ((p - 1) + (2 - p)) := by
          have h1 : (p - 1) + (2 - p) = (1 : ℝ) := by ring
          rw [h1, Real.rpow_one]
      _ = t ^ (p - 1) * t ^ (2 - p) := Real.rpow_add ht_pos _ _
      _ ≤ t ^ (p - 1) * (1 + t) ^ (2 - p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ht_pos.le (by linarith) (by linarith))
            (Real.rpow_nonneg ht_pos.le _)

/-- Pointwise dual-exponent bound `A_p(t)^{p/(p-1)} ≤ G_p(t)` for `1 < p ≤ 2` and `t ≥ 0`
(Li, eq. `(3.4)`). -/
lemma screenWeightAp_rpow_conj_le_Gp {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ht : 0 ≤ t) :
    (screenWeightAp p t) ^ (p / (p - 1)) ≤ screenWeightGp p t := by
  unfold screenWeightGp
  rw [if_true_of ht]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h0 : screenWeightAp p 0 = 0 := by simp [screenWeightAp]
    rw [h0, zero_mul, Real.zero_rpow (by positivity)]
  · have hAp_pos : 0 < screenWeightAp p t := by
      unfold screenWeightAp; rw [if_true_of ht]
      exact div_pos ht_pos (Real.rpow_pos_of_pos (by linarith) _)
    have hexp : p / (p - 1) = (1 / (p - 1)) + 1 := by
      have hne : p - 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hexp, Real.rpow_add hAp_pos, Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ hAp_pos.le
    calc
      (screenWeightAp p t) ^ (1 / (p - 1))
        ≤ (t ^ (p - 1)) ^ (1 / (p - 1)) :=
          Real.rpow_le_rpow hAp_pos.le (screenWeightAp_le_rpow hp1 hp2 ht) (by positivity)
      _ = t := by
          rw [← Real.rpow_mul ht_pos.le]
          have h1 : (p - 1) * (1 / (p - 1)) = 1 := by
            have hne : p - 1 ≠ 0 := by linarith
            field_simp [hne]
          rw [h1, Real.rpow_one]

/-- Monotonicity and `1`-Lipschitz property of `screenWeightAp p` on `ℝ` for `1 < p ≤ 2`
(Li, Lemma 3.2: `0 < A_p'(t) ≤ 1` for `t ≥ 0`). -/
lemma screenWeightAp_mono_and_lipschitz {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Monotone (screenWeightAp p) ∧ LipschitzWith 1 (screenWeightAp p) := by
  let g : ℝ → ℝ := fun t => t / (1 + t) ^ (2 - p)
  have hg_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt g ((1 + (p - 1) * t) / (1 + t) ^ (3 - p)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hd_den : HasDerivAt (fun s => (1 + s) ^ (2 - p)) ((2 - p) * (1 + t) ^ (1 - p)) t := by
      have hd1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := 2 - p) (Or.inl h1t.ne')
      refine hd1.congr_deriv ?_
      dsimp only [id]
      have hsub : 2 - p - 1 = 1 - p := by ring
      rw [hsub]; ring
    have hd_q := (hasDerivAt_id t).div hd_den (Real.rpow_pos_of_pos h1t _).ne'
    refine hd_q.congr_deriv ?_
    dsimp only [id]
    have hpow2 : ((1 + t) ^ (2 - p)) ^ 2 = (1 + t) ^ (4 - 2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
      congr 1; push_cast; ring
    have hnum : 1 * (1 + t) ^ (2 - p) - t * ((2 - p) * (1 + t) ^ (1 - p)) =
        (1 + (p - 1) * t) * (1 + t) ^ (1 - p) := by
      have hsplit : (1 + t) ^ (2 - p) = (1 + t) * (1 + t) ^ (1 - p) := by
        have he : 2 - p = 1 + (1 - p) := by ring
        rw [he, Real.rpow_add h1t, Real.rpow_one]
      rw [hsplit]; ring
    rw [hnum, hpow2, mul_div_assoc]
    congr 1
    rw [← Real.rpow_sub h1t]
    have he2 : 1 - p - (4 - 2 * p) = -(3 - p) := by ring
    rw [he2, Real.rpow_neg h1t.le]
  have hg_deriv_bounds : ∀ t ≥ (0 : ℝ),
      0 ≤ (1 + (p - 1) * t) / (1 + t) ^ (3 - p) ∧
      (1 + (p - 1) * t) / (1 + t) ^ (3 - p) ≤ 1 := by
    intro t ht
    have h1t : 1 ≤ 1 + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    refine ⟨div_nonneg (by nlinarith) (Real.rpow_pos_of_pos h1t_pos _).le, ?_⟩
    rw [div_le_one (Real.rpow_pos_of_pos h1t_pos _)]
    calc
      1 + (p - 1) * t ≤ 1 + 1 * t := by nlinarith
      _ = (1 + t) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ (1 + t) ^ (3 - p) := Real.rpow_le_rpow_of_exponent_le h1t (by linarith)
  have hmono : Monotone (screenWeightAp p) := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab
      have heq_a : screenWeightAp p a = g a := if_true_of ha
      have heq_b : screenWeightAp p b = g b := if_true_of hb
      rw [heq_a, heq_b]
      have hg_mono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hg_deriv t (interior_subset ht)).deriv]
            exact (hg_deriv_bounds t (interior_subset ht)).1)
      exact hg_mono ha hb hab
    · push Not at ha
      have ha0 : screenWeightAp p a = 0 := if_false_of (not_le.mpr ha)
      rw [ha0]; exact screenWeightAp_nonneg p b
  refine ⟨hmono, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  wlog hab : a ≤ b generalizing a b
  · have hswap := this b a (le_of_not_ge hab)
    simpa only [dist_comm] using hswap
  rw [dist_comm (screenWeightAp p a), dist_comm a b, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (hmono hab)),
    abs_of_nonneg (sub_nonneg.mpr hab), NNReal.coe_one, one_mul]
  have hlip_Ici : ∀ x y : ℝ, 0 ≤ x → x ≤ y → g y - g x ≤ y - x := by
    intro x y hx hxy
    let hfun : ℝ → ℝ := fun t => t - g t
    have hh_mono : MonotoneOn hfun (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (continuousAt_id.sub (hg_deriv t ht).continuousAt).continuousWithinAt)
        (fun t ht => (differentiableAt_id.sub
          (hg_deriv t (interior_subset ht)).differentiableAt).differentiableWithinAt)
        (fun t ht => by
          have hd : HasDerivAt hfun _ t := (hasDerivAt_id t).sub (hg_deriv t (interior_subset ht))
          rw [hd.deriv]; linarith [(hg_deriv_bounds t (interior_subset ht)).2])
    have hle := hh_mono hx (le_trans hx hxy) hxy
    dsimp [hfun] at hle; linarith
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := le_trans ha hab
    rw [show screenWeightAp p b = g b from if_true_of hb,
        show screenWeightAp p a = g a from if_true_of ha]
    exact hlip_Ici a b ha hab
  · push Not at ha
    rw [show screenWeightAp p a = 0 from if_false_of (not_le.mpr ha), sub_zero]
    by_cases hb : 0 ≤ b
    · calc
        screenWeightAp p b ≤ b := screenWeightAp_le_self hp2 hb
        _ ≤ b - a := by linarith
    · rw [show screenWeightAp p b = 0 from if_false_of hb]; linarith

/-- Monotonicity, doubling, and `t^p` coercivity of `screenWeightGp p` for `1 < p ≤ 2`
(Li, eq. `(3.4)`). -/
lemma screenWeightGp_properties {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Monotone (screenWeightGp p) ∧
    (∀ t ≥ 0, screenWeightGp p (2 * t) ≤ 4 * screenWeightGp p t) ∧
    (∀ t ≥ 0, (1 / 4 : ℝ) * screenWeightGp p t ≤ screenWeightGp p (t / 2)) ∧
    (∀ t ≥ 0, t ^ p ≤ 1 + 2 ^ (2 - p) * screenWeightGp p t) := by
  have hAp_mono := (screenWeightAp_mono_and_lipschitz hp1 hp2).1
  have hGp_mono : Monotone (screenWeightGp p) := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab
      unfold screenWeightGp
      rw [if_true_of ha, if_true_of hb]
      exact mul_le_mul hab (hAp_mono hab) (screenWeightAp_nonneg p a) hb
    · push Not at ha
      have ha0 : screenWeightGp p a = 0 := by unfold screenWeightGp; exact if_false_of (not_le.mpr ha)
      rw [ha0]; exact screenWeightGp_nonneg p b
  have hdouble : ∀ t ≥ 0, screenWeightGp p (2 * t) ≤ 4 * screenWeightGp p t := by
    intro t ht
    unfold screenWeightGp screenWeightAp
    rw [if_true_of (by linarith), if_true_of (by linarith), if_true_of ht, if_true_of ht]
    have h1 : (1 + t) ^ (2 - p) ≤ (1 + 2 * t) ^ (2 - p) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc
      2 * t * (2 * t / (1 + 2 * t) ^ (2 - p))
        = 4 * t ^ 2 / (1 + 2 * t) ^ (2 - p) := by ring
      _ ≤ 4 * t ^ 2 / (1 + t) ^ (2 - p) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) h1
      _ = 4 * (t * (t / (1 + t) ^ (2 - p))) := by ring
  have hhalf : ∀ t ≥ 0, (1 / 4 : ℝ) * screenWeightGp p t ≤ screenWeightGp p (t / 2) := by
    intro t ht
    have h := hdouble (t / 2) (by linarith)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h; linarith
  have hcoerc : ∀ t ≥ 0, t ^ p ≤ 1 + 2 ^ (2 - p) * screenWeightGp p t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have htp_le1 : t ^ p ≤ 1 := Real.rpow_le_one ht ht1 (by linarith)
      have hnn : 0 ≤ 2 ^ (2 - p) * screenWeightGp p t :=
        mul_nonneg (Real.rpow_nonneg zero_le_two _) (screenWeightGp_nonneg p t)
      linarith
    · push Not at ht1
      have ht_pos : 0 < t := lt_trans zero_lt_one ht1
      unfold screenWeightGp screenWeightAp
      rw [if_true_of ht, if_true_of ht]
      have h1t : 1 + t ≤ 2 * t := by linarith
      have hden : (1 + t) ^ (2 - p) ≤ (2 * t) ^ (2 - p) :=
        Real.rpow_le_rpow (by linarith) h1t (by linarith)
      have hsplit : (2 * t) ^ (2 - p) = 2 ^ (2 - p) * t ^ (2 - p) :=
        Real.mul_rpow zero_le_two ht
      have hquot : t ^ p ≤ 2 ^ (2 - p) * (t * (t / (1 + t) ^ (2 - p))) := by
        calc
          t ^ p = 2 ^ (2 - p) * (t ^ 2 / (2 ^ (2 - p) * t ^ (2 - p))) := by
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 - p) := Real.rpow_pos_of_pos (by norm_num) _
              field_simp [h2pos.ne', (Real.rpow_pos_of_pos ht_pos (2 - p)).ne']
              have hmul : t ^ p * t ^ (2 - p) = t ^ 2 := by
                rw [← Real.rpow_add ht_pos, show p + (2 - p) = (2 : ℝ) by ring,
                  show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              linarith
          _ = 2 ^ (2 - p) * (t ^ 2 / (2 * t) ^ (2 - p)) := by rw [hsplit]
          _ ≤ 2 ^ (2 - p) * (t ^ 2 / (1 + t) ^ (2 - p)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (sq_nonneg t)
                  (Real.rpow_pos_of_pos (by linarith) _) hden)
                (Real.rpow_nonneg zero_le_two _)
          _ = 2 ^ (2 - p) * (t * (t / (1 + t) ^ (2 - p))) := by ring
      linarith
  exact ⟨hGp_mono, hdouble, hhalf, hcoerc⟩

/-- Angular density cone on `ℝ × ℝ` over a compact density set `J` (Li, eq. `(3.1)`):
`φ(y) = sup_{x ∈ J} max(F₀(x) - S * dist x y, 0)` with slope `S = Λ * M`. -/
def angularCone2 (J : Set (ℝ × ℝ)) (S : ℝ) (F₀ : (ℝ × ℝ) → ℝ) (y : ℝ × ℝ) : ℝ :=
  ⨆ x : J, max (F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) y) 0

lemma angularCone2_properties
    {J : Set (ℝ × ℝ)} (_hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    {S : ℝ} (hS_pos : 0 < S) {F₀ : (ℝ × ℝ) → ℝ} {B_sup : ℝ}
    (hF₀_nn : ∀ y, 0 ≤ F₀ y)
    (hF₀_bdd : ∀ x ∈ J, F₀ x ≤ B_sup) :
    (∀ y, 0 ≤ angularCone2 J S F₀ y) ∧
    (∀ y, angularCone2 J S F₀ y ≤ max B_sup 0) ∧
    (∀ x ∈ J, F₀ x ≤ angularCone2 J S F₀ x) ∧
    (∀ (K_dom : Set (ℝ × ℝ)),
      (∀ x ∈ J, ∀ y ∈ K_dom, F₀ x - F₀ y ≤ S * dist x y) →
      ∀ y ∈ K_dom, angularCone2 J S F₀ y ≤ F₀ y) ∧
    (∀ x ∈ J, (∀ x' ∈ J, F₀ x' - F₀ x ≤ S * dist x' x) → angularCone2 J S F₀ x = F₀ x) ∧
    LipschitzWith (Real.toNNReal S) (angularCone2 J S F₀) := by
  have _ : Nonempty J := hJ_ne.to_subtype
  have hbdd_above : ∀ y : ℝ × ℝ,
      BddAbove (Set.range fun x : J => max (F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) y) 0) := by
    intro y
    refine ⟨max B_sup 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine max_le ?_ (le_max_right _ _)
    have h1 := hF₀_bdd x.1 x.2
    have h2 : 0 ≤ S * dist (x : ℝ × ℝ) y := mul_nonneg hS_pos.le dist_nonneg
    exact (sub_le_self _ h2).trans (h1.trans (le_max_left _ _))
  have hnn : ∀ y, 0 ≤ angularCone2 J S F₀ y := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hJ_ne
    exact le_trans (le_max_right _ _)
      (le_ciSup (hbdd_above y) (⟨x₀, hx₀⟩ : J))
  have hle_B : ∀ y, angularCone2 J S F₀ y ≤ max B_sup 0 := fun y =>
    ciSup_le fun x => max_le
      ((sub_le_self _ (mul_nonneg hS_pos.le dist_nonneg)).trans
        ((hF₀_bdd x.1 x.2).trans (le_max_left _ _)))
      (le_max_right _ _)
  have hge_on_J : ∀ x ∈ J, F₀ x ≤ angularCone2 J S F₀ x := by
    intro x hx
    calc
      F₀ x ≤ max (F₀ x - S * dist x x) 0 := by rw [dist_self, mul_zero, sub_zero]; exact le_max_left _ _
      _ ≤ angularCone2 J S F₀ x := le_ciSup (hbdd_above x) (⟨x, hx⟩ : J)
  have hle_F₀ : ∀ (K_dom : Set (ℝ × ℝ)),
      (∀ x ∈ J, ∀ y ∈ K_dom, F₀ x - F₀ y ≤ S * dist x y) →
      ∀ y ∈ K_dom, angularCone2 J S F₀ y ≤ F₀ y := by
    intro K_dom hlip y hy
    refine ciSup_le fun x => max_le ?_ (hF₀_nn y)
    linarith [hlip x.1 x.2 y hy]
  have heq_on_J' : ∀ x ∈ J,
      (∀ x' ∈ J, F₀ x' - F₀ x ≤ S * dist x' x) → angularCone2 J S F₀ x = F₀ x := by
    intro x hx hlip
    refine le_antisymm ?_ (hge_on_J x hx)
    exact hle_F₀ {x} (fun x' hx' y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hlip x' hx') x rfl
  have hlip_cone : LipschitzWith (Real.toNNReal S) (angularCone2 J S F₀) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    rw [Real.coe_toNNReal S hS_pos.le, Real.dist_eq, abs_le]
    have hstep : ∀ a b : ℝ × ℝ,
        angularCone2 J S F₀ a - angularCone2 J S F₀ b ≤ S * dist a b := by
      intro a b
      rw [sub_le_iff_le_add]
      refine ciSup_le fun x => ?_
      have htri : F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) a ≤
          max (F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) b) 0 + S * dist a b := by
        have hd := dist_triangle (x : ℝ × ℝ) a b
        have h1 : F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) b ≤
            max (F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) b) 0 := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_left hd hS_pos.le
        rw [mul_add] at hmul
        linarith
      have h0 : (0 : ℝ) ≤ max (F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) b) 0 + S * dist a b :=
        add_nonneg (le_max_right _ _) (mul_nonneg hS_pos.le dist_nonneg)
      calc
        max (F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) a) 0
          ≤ max (F₀ (x : ℝ × ℝ) - S * dist (x : ℝ × ℝ) b) 0 + S * dist a b := max_le htri h0
        _ ≤ angularCone2 J S F₀ b + S * dist a b :=
          add_le_add (le_ciSup (hbdd_above b) x) le_rfl
        _ = S * dist a b + angularCone2 J S F₀ b := add_comm _ _
    refine ⟨?_, hstep y₁ y₂⟩
    have h2 := hstep y₂ y₁
    rw [dist_comm y₂ y₁] at h2
    linarith
  exact ⟨hnn, hle_B, hge_on_J, hle_F₀, heq_on_J', hlip_cone⟩

/-- Joint continuity of `(V, y) ↦ angularCone2 J (Λ * M V) (F₀ V) y` on `I_V × (ℝ × ℝ)` whenever
`J` is nonempty compact, `(V, x) ↦ F₀ V x` is continuous on `I_V × J`, and `M` is continuous and
positive on `I_V` (Li, Lemma 3.1). -/
lemma continuousOn_angularCone2_joint
    {J : Set (ℝ × ℝ)} (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    {I_V : Set ℝ} {Λ : ℝ} (hΛ_pos : 0 < Λ)
    {M : ℝ → ℝ} (hM_cont : ContinuousOn M I_V) (hM_pos : ∀ V ∈ I_V, 0 < M V)
    {F₀ : ℝ → (ℝ × ℝ) → ℝ}
    (hF₀_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2) (I_V ×ˢ J)) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => angularCone2 J (Λ * M p.1) (F₀ p.1) p.2)
      (I_V ×ˢ Set.univ) := by
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ_comp
  have _ : Nonempty J := hJ_ne.to_subtype
  rw [continuousOn_iff]
  rintro ⟨V₀, y₀⟩ ⟨hV₀, _⟩ U_nbhd hU_open hmem_U
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨ε, hε_pos, hball_U⟩ := hU_open _ hmem_U
  let Φ_j : (ℝ × (ℝ × ℝ)) × J → ℝ := fun q =>
    max (F₀ q.1.1 (q.2 : ℝ × ℝ) - Λ * M q.1.1 * dist (q.2 : ℝ × ℝ) q.1.2) 0
  have hΦ_j_cont : ContinuousOn Φ_j ((I_V ×ˢ Set.univ) ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × J => F₀ q.1.1 (q.2 : ℝ × ℝ))
        ((I_V ×ˢ Set.univ) ×ˢ Set.univ) :=
      hF₀_cont.comp (continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun q hq => ⟨hq.1.1, q.2.2⟩)
    have h2 : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × J =>
        Λ * M q.1.1 * dist (q.2 : ℝ × ℝ) q.1.2) ((I_V ×ˢ Set.univ) ×ˢ Set.univ) :=
      ((continuousOn_const.mul (hM_cont.comp continuous_fst.fst.continuousOn fun q hq => hq.1.1)).mul
        (Continuous.dist (continuous_subtype_val.comp continuous_snd) continuous_fst.snd).continuousOn)
    exact continuous_max.comp_continuousOn ((h1.sub h2).prodMk continuousOn_const)
  have hpoint : ∀ x : J, ∃ (U_p : Set (ℝ × (ℝ × ℝ))) (W_x : Set J),
      IsOpen U_p ∧ (V₀, y₀) ∈ U_p ∧ IsOpen W_x ∧ x ∈ W_x ∧
      ∀ p ∈ U_p ∩ (I_V ×ˢ Set.univ), ∀ x' ∈ W_x,
        |Φ_j (p, x') - Φ_j ((V₀, y₀), x')| < ε / 2 := by
    intro x
    have hcont_at := continuousOn_iff.mp hΦ_j_cont ((V₀, y₀), x) ⟨⟨hV₀, trivial⟩, trivial⟩
    obtain ⟨O, hO_open, hO_mem, hO_sub⟩ := hcont_at
      (Metric.ball (Φ_j ((V₀, y₀), x)) (ε / 4)) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity))
    obtain ⟨U₁, W₁, hU₁_o, hW₁_o, hpU₁, hxW₁, hUW_sub⟩ := isOpen_prod_iff.mp hO_open (V₀, y₀) x hO_mem
    refine ⟨U₁, W₁, hU₁_o, hpU₁, hW₁_o, hxW₁, ?_⟩
    intro p hp x' hx'
    have h1 : Φ_j (p, x') ∈ Metric.ball (Φ_j ((V₀, y₀), x)) (ε / 4) :=
      hO_sub ⟨hUW_sub ⟨hp.1, hx'⟩, hp.2, trivial⟩
    have h2 : Φ_j ((V₀, y₀), x') ∈ Metric.ball (Φ_j ((V₀, y₀), x)) (ε / 4) :=
      hO_sub ⟨hUW_sub ⟨hpU₁, hx'⟩, ⟨hV₀, trivial⟩, trivial⟩
    rw [Metric.mem_ball, Real.dist_eq] at h1 h2
    have htri := abs_sub_le (Φ_j (p, x')) (Φ_j ((V₀, y₀), x)) (Φ_j ((V₀, y₀), x'))
    linarith [abs_sub_comm (Φ_j ((V₀, y₀), x)) (Φ_j ((V₀, y₀), x'))]
  choose U_p W_x hUp_o hUp_m hWx_o hWx_m hbound_px using hpoint
  obtain ⟨fin_J, hfin_cov⟩ := isCompact_univ.elim_finite_subcover W_x hWx_o
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hWx_m x⟩)
  let U_inter : Set (ℝ × (ℝ × ℝ)) := ⋂ x ∈ fin_J, U_p x
  have hU_inter_o : IsOpen U_inter := isOpen_biInter_finset fun i _ => hUp_o i
  have hU_inter_m : (V₀, y₀) ∈ U_inter := Set.mem_iInter₂.mpr fun x _ => hUp_m x
  refine ⟨U_inter, hU_inter_o, hU_inter_m, ?_⟩
  rintro p ⟨hpU, hp_dom⟩
  apply hball_U
  rw [Metric.mem_ball, Real.dist_eq]
  have hall_x : ∀ x' : J, |Φ_j (p, x') - Φ_j ((V₀, y₀), x')| ≤ ε / 2 := by
    intro x'
    obtain ⟨x_c, hx_c_mem, hx'_in⟩ := Set.mem_iUnion₂.mp (hfin_cov (Set.mem_univ x'))
    exact (hbound_px x_c p ⟨Set.mem_iInter₂.mp hpU x_c hx_c_mem, hp_dom⟩ x' hx'_in).le
  have hbdd_F : ∀ q ∈ I_V ×ˢ (Set.univ : Set (ℝ × ℝ)),
      BddAbove (Set.range fun x' : J => Φ_j (q, x')) := by
    intro q hq
    obtain ⟨x_max, _, hmax⟩ := hJ_comp.exists_isMaxOn hJ_ne
      (hF₀_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hq.1, hy⟩))
    refine ⟨max (F₀ q.1 x_max) 0, ?_⟩
    rintro _ ⟨x', rfl⟩
    dsimp [Φ_j]
    have hM_nn : 0 ≤ Λ * M q.1 * dist (x' : ℝ × ℝ) q.2 :=
      mul_nonneg (mul_nonneg hΛ_pos.le (hM_pos q.1 hq.1).le) dist_nonneg
    exact max_le ((sub_le_self _ hM_nn).trans ((isMaxOn_iff.mp hmax x'.1 x'.2).trans (le_max_left _ _)))
      (le_max_right _ _)
  have hsup_le1 : angularCone2 J (Λ * M p.1) (F₀ p.1) p.2 ≤
      angularCone2 J (Λ * M V₀) (F₀ V₀) y₀ + ε / 2 := by
    refine ciSup_le fun x' => ?_
    have h1 : Φ_j (p, x') ≤ Φ_j ((V₀, y₀), x') + ε / 2 := by
      linarith [(abs_le.mp (hall_x x')).2]
    exact h1.trans (add_le_add (le_ciSup (hbdd_F (V₀, y₀) ⟨hV₀, trivial⟩) x') le_rfl)
  have hsup_le2 : angularCone2 J (Λ * M V₀) (F₀ V₀) y₀ ≤
      angularCone2 J (Λ * M p.1) (F₀ p.1) p.2 + ε / 2 := by
    refine ciSup_le fun x' => ?_
    have h1 : Φ_j ((V₀, y₀), x') ≤ Φ_j (p, x') + ε / 2 := by
      linarith [(abs_le.mp (hall_x x')).1]
    exact h1.trans (add_le_add (le_ciSup (hbdd_F p hp_dom) x') le_rfl)
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Vitali–Li Sub-Quadratic Angular Cone Transfer Inequality (Li, Lemmas 3.1 & 3.2, eq. `(3.5)`):**
Fix `1 < p ≤ 2`, a finite Borel measure `ν` on `ℝ × ℝ`, and a nonempty compact subset `J ⊆ ℝ × ℝ`
satisfying `ENNReal.ofReal d₀ * volume (closedBall x r) ≤ ν (closedBall x r)` for all `x ∈ J` and
`r ∈ (0, r₀]`. If `F₀ : ℝ × ℝ → ℝ` is Borel measurable with `0 ≤ F₀ y ≤ c₀ * M` (`M ≥ 1`, `c₀ > 0`)
and satisfies `|F₀ x - F₀ y| ≤ c₀ * M * dist x y` whenever `x ∈ J` and `dist x y ≤ r₀`, then for
`Λ ≥ max (10 * c₀) (10 * c₀ / r₀)` and `φ := angularCone2 J (Λ * M) F₀`:
`∫ (A_p(φ y))^{p/(p-1)} dy ≤ ∫ G_p(φ y) dy ≤ (1600 / d₀) * ∫ F₀ y * A_p(φ y) dν(y)`. -/
theorem angularCone2_vitali_transfer_le
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {J : Set (ℝ × ℝ)} (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    {d₀ r₀ c₀ M Λ : ℝ}
    (hd₀_pos : 0 < d₀) (hr₀_pos : 0 < r₀) (hc₀_pos : 0 < c₀) (hM_ge1 : 1 ≤ M)
    (hΛ_10 : 10 * c₀ ≤ Λ) (hΛ_r0 : 10 * c₀ / r₀ ≤ Λ)
    (hdens : ∀ x ∈ J, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
      ENNReal.ofReal d₀ * volume (Metric.closedBall x r) ≤ ν (Metric.closedBall x r))
    {F₀ : (ℝ × ℝ) → ℝ}
    (hF₀_meas : Measurable F₀)
    (hF₀_nn : ∀ y, 0 ≤ F₀ y)
    (hF₀_bdd : ∀ y, F₀ y ≤ c₀ * M)
    (hF₀_lip_loc : ∀ x ∈ J, ∀ y ∈ Metric.closedBall x r₀,
      F₀ x - F₀ y ≤ c₀ * M * dist x y) :
    let φ := angularCone2 J (Λ * M) F₀
    HasCompactSupport φ ∧
    Integrable (fun y => (screenWeightAp p (φ y)) ^ (p / (p - 1))) volume ∧
    Integrable (fun y => screenWeightGp p (φ y)) volume ∧
    Integrable (fun y => F₀ y * screenWeightAp p (φ y)) ν ∧
    (∫ y : ℝ × ℝ, (screenWeightAp p (φ y)) ^ (p / (p - 1))) ≤
      (∫ y : ℝ × ℝ, screenWeightGp p (φ y)) ∧
    (∫ y : ℝ × ℝ, screenWeightGp p (φ y)) ≤
      (1600 / d₀) * (∫ y : ℝ × ℝ, F₀ y * screenWeightAp p (φ y) ∂ν) := by
  intro φ
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_10
  have hS_pos : 0 < Λ * M := mul_pos hΛ_pos hM_pos
  have _ : Nonempty J := hJ_ne.to_subtype
  obtain ⟨hφ_nn, hφ_le_B, hφ_ge_J, _, _, hφ_lip⟩ :=
    angularCone2_properties hJ_comp hJ_ne hS_pos hF₀_nn (fun x _ => hF₀_bdd x)
  have hφ_cont : Continuous φ := hφ_lip.continuous
  obtain ⟨hAp_mono, hAp_lip⟩ := screenWeightAp_mono_and_lipschitz hp1 hp2
  obtain ⟨hGp_mono, hGp_double, hGp_half, _⟩ := screenWeightGp_properties hp1 hp2
  let rad : (ℝ × ℝ) → ℝ := fun x => F₀ x / (Λ * M)
  have hrad_le_tenth : ∀ x ∈ J, rad x ≤ r₀ / 10 := by
    intro x _
    dsimp [rad]
    rw [div_le_iff₀ hS_pos]
    have h1 : F₀ x ≤ c₀ * M := hF₀_bdd x
    have h2 : 10 * c₀ ≤ Λ * r₀ := (div_le_iff₀ hr₀_pos).mp hΛ_r0
    nlinarith
  have hsupp_sub : Function.support φ ⊆ Metric.cthickening r₀ J := by
    intro y hy
    rw [Function.mem_support] at hy
    have hφ_pos : 0 < φ y := lt_of_le_of_ne (hφ_nn y) (Ne.symm hy)
    by_contra hnot
    have hall_le0 : φ y ≤ 0 := by
      refine ciSup_le fun x => max_le ?_ le_rfl
      have hdist_gt : r₀ < dist y (x : ℝ × ℝ) := by
        by_contra hle
        push Not at hle
        exact hnot (Metric.mem_cthickening_of_dist_le y (x : ℝ × ℝ) r₀ J x.2 hle)
      have hFx_le : F₀ (x : ℝ × ℝ) ≤ (r₀ / 10) * (Λ * M) :=
        (div_le_iff₀ hS_pos).mp (hrad_le_tenth x.1 x.2)
      rw [dist_comm]
      nlinarith
    linarith
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (hJ_comp.cthickening) hsupp_sub
  have hAp_cont : Continuous (fun y => screenWeightAp p (φ y)) :=
    hAp_lip.continuous.comp hφ_cont
  have hAp_cs : HasCompactSupport (fun y => screenWeightAp p (φ y)) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_cs fun y hy => ?_
    rw [Function.mem_support] at hy
    refine subset_tsupport φ ?_
    rw [Function.mem_support]
    intro h0; apply hy; simp [h0, screenWeightAp]
  have hAp_conj_cont : Continuous (fun y => (screenWeightAp p (φ y)) ^ (p / (p - 1))) :=
    hAp_cont.rpow_const fun _ => Or.inr (by positivity)
  have hAp_conj_cs : HasCompactSupport (fun y => (screenWeightAp p (φ y)) ^ (p / (p - 1))) := by
    refine HasCompactSupport.of_support_subset_isCompact hAp_cs fun y hy => ?_
    rw [Function.mem_support] at hy
    refine subset_tsupport _ ?_
    rw [Function.mem_support]
    intro h0; apply hy; rw [h0, Real.zero_rpow (by positivity)]
  have hint_conj : Integrable (fun y => (screenWeightAp p (φ y)) ^ (p / (p - 1))) volume :=
    hAp_conj_cont.integrable_of_hasCompactSupport hAp_conj_cs
  have hGp_cont : Continuous (fun y => screenWeightGp p (φ y)) := by
    have heq : (fun y => screenWeightGp p (φ y)) = fun y => φ y * screenWeightAp p (φ y) := by
      ext y; unfold screenWeightGp; rw [if_true_of (hφ_nn y)]
    rw [heq]; exact hφ_cont.mul hAp_cont
  have hGp_cs : HasCompactSupport (fun y => screenWeightGp p (φ y)) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_cs fun y hy => ?_
    rw [Function.mem_support] at hy
    refine subset_tsupport φ ?_
    rw [Function.mem_support]
    intro h0; apply hy; simp [h0, screenWeightGp]
  have hint_Gp : Integrable (fun y => screenWeightGp p (φ y)) volume :=
    hGp_cont.integrable_of_hasCompactSupport hGp_cs
  have hint_ν : Integrable (fun y => F₀ y * screenWeightAp p (φ y)) ν := by
    refine Integrable.of_bound ((hF₀_meas.mul hAp_cont.measurable).aestronglyMeasurable)
      ((c₀ * M) ^ 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF₀_nn y) (screenWeightAp_nonneg p (φ y)))]
    have hφ_le : φ y ≤ c₀ * M := by
      simpa [max_eq_left (by positivity : (0 : ℝ) ≤ c₀ * M)] using hφ_le_B y
    calc
      F₀ y * screenWeightAp p (φ y) ≤ (c₀ * M) * φ y :=
        mul_le_mul (hF₀_bdd y) (screenWeightAp_le_self hp2 (hφ_nn y))
          (screenWeightAp_nonneg p (φ y)) (by positivity)
      _ ≤ (c₀ * M) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hφ_le (by positivity)
  have hineq1 : (∫ y : ℝ × ℝ, (screenWeightAp p (φ y)) ^ (p / (p - 1))) ≤
      (∫ y : ℝ × ℝ, screenWeightGp p (φ y)) :=
    MeasureTheory.integral_mono hint_conj hint_Gp fun y =>
      screenWeightAp_rpow_conj_le_Gp hp1 hp2 (hφ_nn y)
  -- Vitali 5-fold covering on t_pos = {x ∈ J | 0 < F₀ x}
  let t_pos : Set (ℝ × ℝ) := {x ∈ J | 0 < F₀ x}
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t_pos id rad (r₀ / 10)
      (fun x hx => hrad_le_tenth x hx.1) 5 (by norm_num)
  have hu_rad_pos : ∀ b ∈ u, 0 < rad b := fun b hb => div_pos (hu_sub hb).2 hS_pos
  have hu_count : u.Countable :=
    (hu_disj.mono fun b => Metric.ball_subset_closedBall).countable_of_isOpen
      (fun _ _ => Metric.isOpen_ball) (fun b hb => Metric.nonempty_ball.mpr (hu_rad_pos b hb))
  -- Cover {y | 0 < φ y} by ⋃ b ∈ u, Metric.closedBall b (5 * rad b)
  have hpos_cov : {y : ℝ × ℝ | 0 < φ y} ⊆ ⋃ b ∈ u, Metric.closedBall b (5 * rad b) := by
    intro y hy
    dsimp [φ, angularCone2] at hy
    rw [lt_ciSup_iff (by
      refine ⟨max (c₀ * M) 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact max_le ((sub_le_self _ (mul_nonneg hS_pos.le dist_nonneg)).trans
        ((hF₀_bdd x.1).trans (le_max_left _ _))) (le_max_right _ _))] at hy
    obtain ⟨a, ha_pos⟩ := hy
    have hFa_gt : Λ * M * dist (a : ℝ × ℝ) y < F₀ (a : ℝ × ℝ) := by
      have hmax : 0 < F₀ (a : ℝ × ℝ) - Λ * M * dist (a : ℝ × ℝ) y := by
        by_contra hle; push Not at hle
        rw [max_eq_right hle] at ha_pos; exact lt_irrefl 0 ha_pos
      linarith
    have ha_t : (a : ℝ × ℝ) ∈ t_pos :=
      ⟨a.2, lt_of_le_of_lt (mul_nonneg hS_pos.le dist_nonneg) hFa_gt⟩
    have hy_in_a : y ∈ Metric.closedBall (a : ℝ × ℝ) (rad (a : ℝ × ℝ)) := by
      rw [Metric.mem_closedBall, dist_comm]
      exact ((lt_div_iff₀' hS_pos).mpr hFa_gt).le
    obtain ⟨b, hb_u, hab_sub⟩ := hu_cov (a : ℝ × ℝ) ha_t
    exact Set.mem_iUnion₂.mpr ⟨b, hb_u, hab_sub hy_in_a⟩
  -- Pointwise upper bound φ y ≤ 2 * F₀ b on Metric.closedBall b (5 * rad b)
  have hφ_le_5B : ∀ b ∈ u, ∀ y ∈ Metric.closedBall b (5 * rad b), φ y ≤ 2 * F₀ b := by
    intro b hb y hy
    have hb_J : b ∈ J := (hu_sub hb).1
    have hFb_pos : 0 < F₀ b := (hu_sub hb).2
    have hy_dist : dist y b ≤ 5 * rad b := Metric.mem_closedBall.mp hy
    have h5rad_le : 5 * rad b ≤ r₀ / 2 := by linarith [hrad_le_tenth b hb_J]
    refine ciSup_le fun a => max_le ?_ (by positivity)
    by_cases hab : dist (a : ℝ × ℝ) b ≤ r₀
    · have ha_in : b ∈ Metric.closedBall (a : ℝ × ℝ) r₀ := by
        rw [Metric.mem_closedBall, dist_comm]; exact hab
      have hlip_ab : F₀ (a : ℝ × ℝ) - F₀ b ≤ c₀ * M * dist (a : ℝ × ℝ) b :=
        hF₀_lip_loc a.1 a.2 b ha_in
      have htri : dist (a : ℝ × ℝ) b ≤ dist (a : ℝ × ℝ) y + dist y b := dist_triangle _ _ _
      have h1 : F₀ (a : ℝ × ℝ) - Λ * M * dist (a : ℝ × ℝ) y ≤
          F₀ b - (Λ - c₀) * M * dist (a : ℝ × ℝ) y + c₀ * M * (5 * rad b) := by
        have hm1 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ c₀ * M)
        have hm2 := mul_le_mul_of_nonneg_left hy_dist (by positivity : 0 ≤ c₀ * M)
        nlinarith
      have h2 : (Λ - c₀) * M * dist (a : ℝ × ℝ) y ≥ 0 :=
        mul_nonneg (mul_nonneg (by linarith) hM_pos.le) dist_nonneg
      have h3 : c₀ * M * (5 * rad b) ≤ F₀ b := by
        dsimp [rad]
        have hq : c₀ * M * (5 * (F₀ b / (Λ * M))) = (5 * c₀ / Λ) * F₀ b := by
          field_simp [hΛ_pos.ne', hM_pos.ne']
        rw [hq]
        have hle1 : 5 * c₀ / Λ ≤ 1 := (div_le_one hΛ_pos).mpr (by linarith)
        nlinarith
      linarith
    · push Not at hab
      have hdist_ay : r₀ / 2 < dist (a : ℝ × ℝ) y := by
        have htri := dist_triangle (a : ℝ × ℝ) y b
        linarith
      have hFa_le : F₀ (a : ℝ × ℝ) ≤ (r₀ / 10) * (Λ * M) :=
        (div_le_iff₀ hS_pos).mp (hrad_le_tenth a.1 a.2)
      have hmul : (Λ * M) * (r₀ / 2) < Λ * M * dist (a : ℝ × ℝ) y :=
        mul_lt_mul_of_pos_left hdist_ay hS_pos
      nlinarith
  -- Pointwise lower bound F₀ y ≥ φ y ≥ F₀ b / 2 on Metric.closedBall b (rad b / 2)
  have hφ_ge_halfB : ∀ b ∈ u, ∀ y ∈ Metric.closedBall b (rad b / 2),
      (1 / 4 : ℝ) * screenWeightGp p (F₀ b) ≤ F₀ y * screenWeightAp p (φ y) := by
    intro b hb y hy
    have hb_J : b ∈ J := (hu_sub hb).1
    have hFb_pos : 0 < F₀ b := (hu_sub hb).2
    have hy_dist : dist y b ≤ rad b / 2 := Metric.mem_closedBall.mp hy
    have hφ_lo : F₀ b / 2 ≤ φ y := by
      have hbdd : BddAbove (Set.range fun x : J =>
          max (F₀ (x : ℝ × ℝ) - Λ * M * dist (x : ℝ × ℝ) y) 0) := by
        refine ⟨max (c₀ * M) 0, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact max_le ((sub_le_self _ (mul_nonneg hS_pos.le dist_nonneg)).trans
          ((hF₀_bdd x.1).trans (le_max_left _ _))) (le_max_right _ _)
      calc
        F₀ b / 2 = F₀ b - Λ * M * (rad b / 2) := by
            dsimp [rad]; field_simp [hS_pos.ne']; ring
        _ ≤ F₀ b - Λ * M * dist b y := by
            rw [dist_comm]; nlinarith [mul_le_mul_of_nonneg_left hy_dist hS_pos.le]
        _ ≤ max (F₀ b - Λ * M * dist b y) 0 := le_max_left _ _
        _ ≤ φ y := le_ciSup hbdd (⟨b, hb_J⟩ : J)
    have hφ_le_F₀ : φ y ≤ F₀ y := by
      refine ciSup_le fun a => max_le ?_ (hF₀_nn y)
      by_cases hab : dist (a : ℝ × ℝ) y ≤ r₀
      · have hy_in_a : y ∈ Metric.closedBall (a : ℝ × ℝ) r₀ := by
          rw [Metric.mem_closedBall, dist_comm]; exact hab
        have hlip := hF₀_lip_loc a.1 a.2 y hy_in_a
        have hcΛ : c₀ * M * dist (a : ℝ × ℝ) y ≤ Λ * M * dist (a : ℝ × ℝ) y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM_pos.le) dist_nonneg
        linarith
      · push Not at hab
        have hFa_le : F₀ (a : ℝ × ℝ) ≤ (r₀ / 10) * (Λ * M) :=
          (div_le_iff₀ hS_pos).mp (hrad_le_tenth a.1 a.2)
        have hmul : (Λ * M) * r₀ < Λ * M * dist (a : ℝ × ℝ) y :=
          mul_lt_mul_of_pos_left hab hS_pos
        linarith [hF₀_nn y, mul_pos hS_pos hr₀_pos]
    calc
      (1 / 4 : ℝ) * screenWeightGp p (F₀ b)
        ≤ screenWeightGp p (F₀ b / 2) := hGp_half (F₀ b) hFb_pos.le
      _ = (F₀ b / 2) * screenWeightAp p (F₀ b / 2) := by
          unfold screenWeightGp; rw [if_true_of (by positivity)]
      _ ≤ φ y * screenWeightAp p (φ y) :=
          mul_le_mul hφ_lo (hAp_mono hφ_lo) (screenWeightAp_nonneg p _) (hφ_nn y)
      _ ≤ F₀ y * screenWeightAp p (φ y) :=
          mul_le_mul_of_nonneg_right hφ_le_F₀ (screenWeightAp_nonneg p _)
  -- Estimate via lintegral over countable Vitali subfamily u
  have hlint : ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume ≤
      ENNReal.ofReal (1600 / d₀) *
        ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν := by
    have hlhs_supp : ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume =
        ∫⁻ y in {y : ℝ × ℝ | 0 < φ y}, ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume := by
      have hopen_pos : IsOpen {y : ℝ × ℝ | 0 < φ y} := isOpen_lt continuous_const hφ_cont
      rw [← MeasureTheory.lintegral_indicator hopen_pos.measurableSet]
      refine MeasureTheory.lintegral_congr fun y => ?_
      by_cases hy : y ∈ {z : ℝ × ℝ | 0 < φ z}
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have hy0 : φ y = 0 := le_antisymm (le_of_not_gt hy) (hφ_nn y)
        simp [hy0, screenWeightGp]

    have hdisj_half' : u.PairwiseDisjoint (fun b => Metric.closedBall b (rad b / 2)) := by
      intro b₁ hb₁ b₂ hb₂ hne
      exact (hu_disj hb₁ hb₂ hne).mono
        (Metric.closedBall_subset_closedBall (by linarith [hu_rad_pos b₁ hb₁]))
        (Metric.closedBall_subset_closedBall (by linarith [hu_rad_pos b₂ hb₂]))
    calc
      ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume
        ≤ ∫⁻ y in (⋃ b ∈ u, Metric.closedBall b (5 * rad b)),
            ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume := by
          rw [hlhs_supp]; exact MeasureTheory.lintegral_mono_set hpos_cov
      _ ≤ ∑' b : u, ∫⁻ y in Metric.closedBall (b : ℝ × ℝ) (5 * rad (b : ℝ × ℝ)),
            ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume := by
          have : Countable u := hu_count.to_subtype
          rw [Set.biUnion_eq_iUnion]
          exact MeasureTheory.lintegral_iUnion_le _ _
      _ ≤ ∑' b : u, ENNReal.ofReal (1600 / d₀) *
            ∫⁻ y in Metric.closedBall (b : ℝ × ℝ) (rad (b : ℝ × ℝ) / 2),
              ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν := by
          refine ENNReal.tsum_le_tsum fun ⟨b, hb⟩ => ?_
          have hrad_b_pos : 0 < rad b := hu_rad_pos b hb
          have hFb_nn : 0 ≤ F₀ b := (hu_sub hb).2.le
          have h1 : ∫⁻ y in Metric.closedBall b (5 * rad b),
              ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume ≤
              ENNReal.ofReal (4 * screenWeightGp p (F₀ b)) *
                volume (Metric.closedBall b (5 * rad b)) := by
            calc
              ∫⁻ y in Metric.closedBall b (5 * rad b),
                  ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume
                ≤ ∫⁻ _y in Metric.closedBall b (5 * rad b),
                    ENNReal.ofReal (4 * screenWeightGp p (F₀ b)) ∂volume := by
                  refine MeasureTheory.setLIntegral_mono' Metric.isClosed_closedBall.measurableSet
                    fun y hy => ENNReal.ofReal_le_ofReal ?_
                  exact (hGp_mono (hφ_le_5B b hb y hy)).trans (hGp_double (F₀ b) hFb_nn)
              _ = ENNReal.ofReal (4 * screenWeightGp p (F₀ b)) *
                    volume (Metric.closedBall b (5 * rad b)) := by simp
          have h2 : ENNReal.ofReal ((1 / 4 : ℝ) * screenWeightGp p (F₀ b)) *
                ν (Metric.closedBall b (rad b / 2)) ≤
              ∫⁻ y in Metric.closedBall b (rad b / 2),
                ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν := by
            calc
              ENNReal.ofReal ((1 / 4 : ℝ) * screenWeightGp p (F₀ b)) *
                  ν (Metric.closedBall b (rad b / 2))
                = ∫⁻ _y in Metric.closedBall b (rad b / 2),
                    ENNReal.ofReal ((1 / 4 : ℝ) * screenWeightGp p (F₀ b)) ∂ν := by simp
              _ ≤ ∫⁻ y in Metric.closedBall b (rad b / 2),
                    ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν :=
                  MeasureTheory.setLIntegral_mono' Metric.isClosed_closedBall.measurableSet
                    fun y hy => ENNReal.ofReal_le_ofReal (hφ_ge_halfB b hb y hy)
          have hhalf_mem : rad b / 2 ∈ Set.Ioc (0 : ℝ) r₀ :=
            ⟨half_pos hrad_b_pos, by linarith [hrad_le_tenth b (hu_sub hb).1]⟩
          have hdens_b := hdens b (hu_sub hb).1 (rad b / 2) hhalf_mem
          rw [volume_closedBall_plane b (by positivity : 0 ≤ 5 * rad b)] at h1
          rw [volume_closedBall_plane b (half_pos hrad_b_pos).le] at hdens_b
          calc
            ∫⁻ y in Metric.closedBall b (5 * rad b),
                ENNReal.ofReal (screenWeightGp p (φ y)) ∂volume
              ≤ ENNReal.ofReal (4 * screenWeightGp p (F₀ b)) *
                  ENNReal.ofReal (4 * (5 * rad b) ^ 2) := h1
            _ = ENNReal.ofReal (1600 / d₀) *
                  (ENNReal.ofReal ((1 / 4 : ℝ) * screenWeightGp p (F₀ b)) *
                    (ENNReal.ofReal d₀ * ENNReal.ofReal (4 * (rad b / 2) ^ 2))) := by
                have hGp_nn : 0 ≤ screenWeightGp p (F₀ b) := screenWeightGp_nonneg p _
                rw [← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul hd₀_pos.le,
                    ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                field_simp [hd₀_pos.ne']
                ring
            _ ≤ ENNReal.ofReal (1600 / d₀) *
                  (ENNReal.ofReal ((1 / 4 : ℝ) * screenWeightGp p (F₀ b)) *
                    ν (Metric.closedBall b (rad b / 2))) :=
                by gcongr
            _ ≤ ENNReal.ofReal (1600 / d₀) *
                  ∫⁻ y in Metric.closedBall b (rad b / 2),
                    ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν :=
                by gcongr
      _ = ENNReal.ofReal (1600 / d₀) *
            ∑' b : u, ∫⁻ y in Metric.closedBall (b : ℝ × ℝ) (rad (b : ℝ × ℝ) / 2),
              ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1600 / d₀) *
            ∫⁻ y in (⋃ b ∈ u, Metric.closedBall b (rad b / 2)),
              ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν := by
          congr 1
          symm
          exact MeasureTheory.lintegral_biUnion hu_count
            (fun _ _ => Metric.isClosed_closedBall.measurableSet) hdisj_half' _
      _ ≤ ENNReal.ofReal (1600 / d₀) *
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (F₀ y * screenWeightAp p (φ y)) ∂ν := by
          have hsub_le := MeasureTheory.setLIntegral_le_lintegral
            (⋃ b ∈ u, Metric.closedBall b (rad b / 2))
            (fun y => ENNReal.ofReal (F₀ y * screenWeightAp p (φ y))) (μ := ν)
          gcongr
  -- Convert hlint back to Bochner integral inequality!
  have hofReal_lhs := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Gp
    (Filter.Eventually.of_forall fun y => screenWeightGp_nonneg p (φ y))
  have hofReal_rhs := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ν
    (Filter.Eventually.of_forall fun y => mul_nonneg (hF₀_nn y) (screenWeightAp_nonneg p (φ y)))
  have hnn_rhs : 0 ≤ ∫ y : ℝ × ℝ, F₀ y * screenWeightAp p (φ y) ∂ν :=
    MeasureTheory.integral_nonneg fun y => mul_nonneg (hF₀_nn y) (screenWeightAp_nonneg p (φ y))
  rw [← hofReal_lhs, ← hofReal_rhs, ← ENNReal.ofReal_mul (by positivity)] at hlint
  have hineq2 : (∫ y : ℝ × ℝ, screenWeightGp p (φ y)) ≤
      (1600 / d₀) * (∫ y : ℝ × ℝ, F₀ y * screenWeightAp p (φ y) ∂ν) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hnn_rhs)).mp hlint
  exact ⟨hφ_cs, hint_conj, hint_Gp, hint_ν, hineq1, hineq2⟩

section Section2_2A

private lemma pderiv4_add {f g : Vec4 → ℝ} {y : Vec4}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (c : Fin 4) :
    pderiv4 c (fun q => f q + g q) y = pderiv4 c f y + pderiv4 c g y := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, add_apply]

private lemma pderiv4_neg {f : Vec4 → ℝ} {y : Vec4}
    (hf : DifferentiableAt ℝ f y) (c : Fin 4) :
    pderiv4 c (fun q => -f q) y = -pderiv4 c f y := by
  unfold pderiv4
  rw [hf.hasFDerivAt.fun_neg.fderiv, neg_apply]

private lemma pderiv4_const_mul (k : ℝ) {f : Vec4 → ℝ} {y : Vec4}
    (hf : DifferentiableAt ℝ f y) (c : Fin 4) :
    pderiv4 c (fun q => k * f q) y = k * pderiv4 c f y := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.const_mul k).fderiv, smul_apply, smul_eq_mul]

private lemma pderiv4_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Vec4 → ℝ)
    {y : Vec4} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) (c : Fin 4) :
    pderiv4 c (fun q => ∑ i ∈ s, f i q) y = ∑ i ∈ s, pderiv4 c (f i) y := by
  unfold pderiv4
  have hfd : HasFDerivAt (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, fderiv ℝ (f i) y) y :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  rw [hfd.fderiv, sum_apply]

private lemma pderiv4_mul' {f g : Vec4 → ℝ} {y : Vec4}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (c : Fin 4) :
    pderiv4 c (fun q => f q * g q) y = pderiv4 c f y * g y + f y * pderiv4 c g y := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma vec4_eq_sum_basisVec4 (v : Vec4) :
    v = ∑ γ : Fin 4, (v γ) • basisVec4 γ := by
  ext α
  dsimp [basisVec4, EuclideanSpace.single]
  fin_cases α <;> simp [Fin.sum_univ_four]

lemma oneSidedDoubleNullMetricMat4_isSymm
    (Ω : ℝ) {γ : Matrix (Fin 2) (Fin 2) ℝ} (hγ : γ.IsSymm) (s : Fin 2 → ℝ) :
    (oneSidedDoubleNullMetricMat4 Ω γ s).IsSymm := by
  have hγ10 : γ 1 0 = γ 0 1 := by simpa using congrArg (fun M => M 0 1) hγ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two, hγ10]

lemma oneSidedDoubleNullMetricMat4_det
    (Ω : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    (oneSidedDoubleNullMetricMat4 Ω γ s).det = -4 * Ω ^ 4 * γ.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three, Matrix.det_fin_two]
  dsimp only [Fin.succAbove]
  simp [oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
  ring

lemma nearlyMinkowski_det_bounds4
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hnear : ∀ a b : Fin 4, |M a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ)) :
    (-3 / 2 : ℝ) ≤ M.det ∧ M.det ≤ (-1 / 2 : ℝ) := by
  let E : Fin 4 → Fin 4 → ℝ := fun a b => M a b - minkowskiInvMat4 a b
  have hM : ∀ a b : Fin 4, M a b = minkowskiInvMat4 a b + E a b := fun a b => by
    dsimp [E]; ring
  have hEb : ∀ a b : Fin 4, -(1 / 500 : ℝ) ≤ E a b ∧ E a b ≤ (1 / 500 : ℝ) :=
    fun a b => abs_le.mp (hnear a b)
  have hEntry : ∀ a b : Fin 4, |M a b| ≤ 2 := by
    intro a b
    have hm : |minkowskiInvMat4 a b| ≤ 1 := by
      fin_cases a <;> fin_cases b <;> simp [minkowskiInvMat4]
    have h1 := hnear a b
    linarith [abs_sub_abs_le_abs_sub (M a b) (minkowskiInvMat4 a b)]
  have hoff : ∀ a b : Fin 4, a ≠ b → |M a b| ≤ (1 / 500 : ℝ) := by
    intro a b hab
    have hm : minkowskiInvMat4 a b = 0 := by
      fin_cases a <;> fin_cases b <;> simp_all [minkowskiInvMat4]
    simpa [hm] using hnear a b
  have hdiag : (-11 / 10 : ℝ) ≤ (∏ i : Fin 4, M i i) ∧ (∏ i : Fin 4, M i i) ≤ (-9 / 10 : ℝ) := by
    simp only [Fin.prod_univ_four]
    have h0 := hEb 0 0; have h1 := hEb 1 1; have h2 := hEb 2 2; have h3 := hEb 3 3
    have hm00 : M 0 0 = -1 + E 0 0 := by rw [hM 0 0]; simp [minkowskiInvMat4]
    have hm11 : M 1 1 = 1 + E 1 1 := by rw [hM 1 1]; simp [minkowskiInvMat4]
    have hm22 : M 2 2 = 1 + E 2 2 := by rw [hM 2 2]; simp [minkowskiInvMat4]
    have hm33 : M 3 3 = 1 + E 3 3 := by rw [hM 3 3]; simp [minkowskiInvMat4]
    rw [hm00, hm11, hm22, hm33]
    have h12 : (499 / 500 : ℝ) ^ 2 ≤ (1 + E 1 1) * (1 + E 2 2) ∧
        (1 + E 1 1) * (1 + E 2 2) ≤ (501 / 500 : ℝ) ^ 2 := ⟨by nlinarith, by nlinarith⟩
    have h123 : (499 / 500 : ℝ) ^ 3 ≤ (1 + E 1 1) * (1 + E 2 2) * (1 + E 3 3) ∧
        (1 + E 1 1) * (1 + E 2 2) * (1 + E 3 3) ≤ (501 / 500 : ℝ) ^ 3 := ⟨by nlinarith, by nlinarith⟩
    exact ⟨by nlinarith, by nlinarith⟩
  rw [Matrix.det_apply']
  let m : Fin 4 → Fin 4 → ℝ := fun a b => M a b
  have hdiag' : (-11 / 10 : ℝ) ≤ (∏ i : Fin 4, m i i) ∧ (∏ i : Fin 4, m i i) ≤ (-9 / 10 : ℝ) := hdiag
  change (-3 / 2 : ℝ) ≤ (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, m (σ i) i) ∧
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, m (σ i) i) ≤ (-1 / 2 : ℝ)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin 4)))]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
  have hrest : |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, m (σ i) i| ≤ (184 / 500 : ℝ) := by
    calc
      |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, m (σ i) i|
        ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)),
            |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, m (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)), (8 / 500 : ℝ) := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
          have hex : ∃ i₀ : Fin 4, σ i₀ ≠ i₀ := by
            by_contra hall
            push Not at hall
            exact hne (Equiv.Perm.ext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hsign, one_mul, Finset.abs_prod]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have h1 : |m (σ i₀) i₀| ≤ (1 / 500 : ℝ) := hoff (σ i₀) i₀ hi₀
          have h3 : ∀ a b c : Fin 4, |m (σ a) a| * (|m (σ b) b| * |m (σ c) c|) ≤ 8 := by
            intro a b c
            have hbc : |m (σ b) b| * |m (σ c) c| ≤ 4 := by
              nlinarith [hEntry (σ b) b, hEntry (σ c) c, abs_nonneg (m (σ b) b), abs_nonneg (m (σ c) c)]
            nlinarith [hEntry (σ a) a, abs_nonneg (m (σ b) b), abs_nonneg (m (σ c) c),
              mul_nonneg (abs_nonneg (m (σ b) b)) (abs_nonneg (m (σ c) c))]
          have h2 : ∏ j ∈ Finset.univ.erase i₀, |m (σ j) j| ≤ 8 := by
            fin_cases i₀
            · change ∏ j ∈ Finset.univ.erase (0 : Fin 4), |m (σ j) j| ≤ 8
              have he : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
              rw [he]; simpa using h3 1 2 3
            · change ∏ j ∈ Finset.univ.erase (1 : Fin 4), |m (σ j) j| ≤ 8
              have he : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
              rw [he]; simpa using h3 0 2 3
            · change ∏ j ∈ Finset.univ.erase (2 : Fin 4), |m (σ j) j| ≤ 8
              have he : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
              rw [he]; simpa using h3 0 1 3
            · change ∏ j ∈ Finset.univ.erase (3 : Fin 4), |m (σ j) j| ≤ 8
              have he : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
              rw [he]; simpa using h3 0 1 2
          calc
            |m (σ i₀) i₀| * ∏ j ∈ Finset.univ.erase i₀, |m (σ j) j|
              ≤ (1 / 500 : ℝ) * 8 :=
                mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
            _ = (8 / 500 : ℝ) := by norm_num
      _ = (184 / 500 : ℝ) := by
          have hcard23 : (Finset.univ.erase (1 : Equiv.Perm (Fin 4))).card = 23 := by decide
          rw [Finset.sum_const, hcard23]; norm_num
  have hrest_b := abs_le.mp hrest
  exact ⟨by linarith [hdiag'.1, hrest_b.1], by linarith [hdiag'.2, hrest_b.2]⟩

lemma restSpace_vec_norm_le4
    {M : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    (hnear : ∀ a b : Fin 4, |M a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (horth : ∑ b : Fin 4, M 0 b * u b = 0) :
    (0 : ℝ) ≤ ∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * u b ∧
    ∑ a : Fin 4, (u a) ^ 2 ≤ 2 * (∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * u b) := by
  have hM00 : M 0 0 ≤ -499 / 500 := by
    have h := (abs_le.mp (hnear 0 0)).2
    have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    linarith
  have hM0i : ∀ i : Fin 4, i ≠ 0 → |M 0 i| ≤ 1 / 500 := by
    intro i hi
    have hm : minkowskiInvMat4 0 i = 0 := by fin_cases i <;> simp_all [minkowskiInvMat4]
    simpa [hm] using hnear 0 i
  have hu0_eq : -M 0 0 * u 0 = M 0 1 * u 1 + M 0 2 * u 2 + M 0 3 * u 3 := by
    simp only [Fin.sum_univ_four] at horth; linarith
  have hu0_abs : (499 / 500 : ℝ) * |u 0| ≤ (1 / 500 : ℝ) * (|u 1| + |u 2| + |u 3|) := by
    have hpos : (499 / 500 : ℝ) ≤ -M 0 0 := by linarith
    have q1 : |M 0 1 * u 1| ≤ (1 / 500 : ℝ) * |u 1| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM0i 1 (by decide)) (abs_nonneg _)
    have q2 : |M 0 2 * u 2| ≤ (1 / 500 : ℝ) * |u 2| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM0i 2 (by decide)) (abs_nonneg _)
    have q3 : |M 0 3 * u 3| ≤ (1 / 500 : ℝ) * |u 3| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM0i 3 (by decide)) (abs_nonneg _)
    calc
      (499 / 500 : ℝ) * |u 0| ≤ (-M 0 0) * |u 0| :=
        mul_le_mul_of_nonneg_right hpos (abs_nonneg _)
      _ = |(-M 0 0) * u 0| := by
          have hnn : 0 ≤ -M 0 0 := by linarith
          rw [abs_mul, abs_of_nonneg hnn]
      _ = |M 0 1 * u 1 + M 0 2 * u 2 + M 0 3 * u 3| := by rw [hu0_eq]
      _ ≤ |M 0 1 * u 1| + |M 0 2 * u 2| + |M 0 3 * u 3| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (1 / 500 : ℝ) * (|u 1| + |u 2| + |u 3|) := by linarith
  have hu0_sq : (u 0) ^ 2 ≤ (1 / 1000 : ℝ) * ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
    have h1 : |u 0| ≤ (1 / 100 : ℝ) * (|u 1| + |u 2| + |u 3|) := by
      linarith [abs_nonneg (u 1), abs_nonneg (u 2), abs_nonneg (u 3)]
    have h2 : (u 0) ^ 2 ≤ (1 / 10000 : ℝ) * (|u 1| + |u 2| + |u 3|) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq; linarith
    have hcs3 : (|u 1| + |u 2| + |u 3|) ^ 2 ≤ 3 * ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
      nlinarith [sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 1| - |u 3|), sq_nonneg (|u 2| - |u 3|),
        sq_abs (u 1), sq_abs (u 2), sq_abs (u 3)]
    linarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have hdiff : |(∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * u b) -
      (-(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)| ≤
      (4 / 500 : ℝ) * (∑ a : Fin 4, (u a) ^ 2) := by
    have hmink : ∑ a : Fin 4, ∑ b : Fin 4, minkowskiInvMat4 a b * u a * u b =
        -(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
      simp [Fin.sum_univ_four, minkowskiInvMat4]; ring
    rw [← hmink]
    have hsub : (∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * u b) -
        (∑ a : Fin 4, ∑ b : Fin 4, minkowskiInvMat4 a b * u a * u b) =
        ∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiInvMat4 a b) * u a * u b := by
      simp_rw [← Finset.sum_sub_distrib, sub_mul]
    rw [hsub]
    calc
      |∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiInvMat4 a b) * u a * u b|
        ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(M a b - minkowskiInvMat4 a b) * u a * u b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 500 : ℝ) * |u a| * |u b| := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hnear a b) (abs_nonneg _)) (abs_nonneg _)
      _ = (1 / 500 : ℝ) * (∑ a : Fin 4, |u a|) ^ 2 := by
          simp [Fin.sum_univ_four]; ring
      _ ≤ (4 / 500 : ℝ) * (∑ a : Fin 4, (u a) ^ 2) := by
          simp only [Fin.sum_univ_four]
          nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|),
            sq_nonneg (|u 0| - |u 3|), sq_nonneg (|u 1| - |u 2|),
            sq_nonneg (|u 1| - |u 3|), sq_nonneg (|u 2| - |u 3|),
            sq_abs (u 0), sq_abs (u 1), sq_abs (u 2), sq_abs (u 3)]
  have hlo := (abs_le.mp hdiff).1
  have hsum4 : ∑ a : Fin 4, (u a) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
    simp [Fin.sum_univ_four]
  have hsum_nn : 0 ≤ (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by positivity
  have hu0_nn : 0 ≤ (u 0) ^ 2 := sq_nonneg _
  rw [hsum4] at hlo ⊢
  exact ⟨by linarith, by linarith⟩

lemma null_vec_norm_le4
    {M : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    (hnear : ∀ a b : Fin 4, |M a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hnull : ∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * u b = 0) :
    ∑ a : Fin 4, (u a) ^ 2 ≤ 8 * (∑ b : Fin 4, M 0 b * u b) ^ 2 := by
  have hdiff : |(∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * u b) -
      (-(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)| ≤
      (4 / 500 : ℝ) * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
    have hmink : ∑ a : Fin 4, ∑ b : Fin 4, minkowskiInvMat4 a b * u a * u b =
        -(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
      simp [Fin.sum_univ_four, minkowskiInvMat4]; ring
    rw [← hmink]
    have hsub : (∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * u b) -
        (∑ a : Fin 4, ∑ b : Fin 4, minkowskiInvMat4 a b * u a * u b) =
        ∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiInvMat4 a b) * u a * u b := by
      simp_rw [← Finset.sum_sub_distrib, sub_mul]
    rw [hsub]
    calc
      |∑ a : Fin 4, ∑ b : Fin 4, (M a b - minkowskiInvMat4 a b) * u a * u b|
        ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(M a b - minkowskiInvMat4 a b) * u a * u b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 500 : ℝ) * |u a| * |u b| := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hnear a b) (abs_nonneg _)) (abs_nonneg _)
      _ = (1 / 500 : ℝ) * (∑ a : Fin 4, |u a|) ^ 2 := by
          simp [Fin.sum_univ_four]; ring
      _ ≤ (4 / 500 : ℝ) * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
          simp only [Fin.sum_univ_four]
          nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|),
            sq_nonneg (|u 0| - |u 3|), sq_nonneg (|u 1| - |u 2|),
            sq_nonneg (|u 1| - |u 3|), sq_nonneg (|u 2| - |u 3|),
            sq_abs (u 0), sq_abs (u 1), sq_abs (u 2), sq_abs (u 3)]
  rw [hnull, zero_sub, abs_neg] at hdiff
  have hd_hi := (abs_le.mp hdiff).2
  have hsp_le : (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 ≤ (3 / 2 : ℝ) * (u 0) ^ 2 := by
    linarith [sq_nonneg (u 0)]
  have htot_le : ∑ a : Fin 4, (u a) ^ 2 ≤ (5 / 2 : ℝ) * (u 0) ^ 2 := by
    have h4 : ∑ a : Fin 4, (u a) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
      simp [Fin.sum_univ_four]
    rw [h4]; linarith [sq_nonneg (u 0)]
  have hrow0 : |(∑ b : Fin 4, M 0 b * u b) - (-u 0)| ≤ (1 / 100 : ℝ) * |u 0| := by
    have heq : (∑ b : Fin 4, M 0 b * u b) - (-u 0) =
        ∑ b : Fin 4, (M 0 b - minkowskiInvMat4 0 b) * u b := by
      simp [Fin.sum_univ_four, minkowskiInvMat4]; ring
    rw [heq]
    have hsum_abs : (|u 0| + |u 1| + |u 2| + |u 3|) ^ 2 ≤ 10 * (u 0) ^ 2 := by
      have h1 : (|u 0| + |u 1| + |u 2| + |u 3|) ^ 2 ≤
          4 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
        nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|),
          sq_nonneg (|u 0| - |u 3|), sq_nonneg (|u 1| - |u 2|),
          sq_nonneg (|u 1| - |u 3|), sq_nonneg (|u 2| - |u 3|),
          sq_abs (u 0), sq_abs (u 1), sq_abs (u 2), sq_abs (u 3)]
      linarith
    have hsum_abs' : |u 0| + |u 1| + |u 2| + |u 3| ≤ 4 * |u 0| := by
      nlinarith [abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2), abs_nonneg (u 3), sq_abs (u 0)]
    calc
      |∑ b : Fin 4, (M 0 b - minkowskiInvMat4 0 b) * u b|
        ≤ ∑ b : Fin 4, |(M 0 b - minkowskiInvMat4 0 b) * u b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin 4, (1 / 500 : ℝ) * |u b| := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hnear 0 b) (abs_nonneg _)
      _ = (1 / 500 : ℝ) * (|u 0| + |u 1| + |u 2| + |u 3|) := by
          simp [Fin.sum_univ_four]; ring
      _ ≤ (1 / 100 : ℝ) * |u 0| := by linarith [abs_nonneg (u 0)]
  have h0_le_row : (3 / 4 : ℝ) * |u 0| ≤ |∑ b : Fin 4, M 0 b * u b| := by
    have htri := abs_sub_abs_le_abs_sub (-u 0) (∑ b : Fin 4, M 0 b * u b)
    rw [abs_sub_comm, abs_neg] at htri
    linarith [abs_nonneg (u 0)]
  have hu0_sq_le : (u 0) ^ 2 ≤ (16 / 9 : ℝ) * (∑ b : Fin 4, M 0 b * u b) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg (u 0))) h0_le_row 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    linarith [sq_nonneg (u 0), sq_nonneg (∑ b : Fin 4, M 0 b * u b)]
  linarith [sq_nonneg (u 0), sq_nonneg (∑ b : Fin 4, M 0 b * u b)]

lemma transition_metric_pullback4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    (hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀))
    (hU_in_H : ∀ y ∈ U_sub,
      (pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source) :
    let cp := pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def
    let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
    let Φ_inv : Vec4 → Vec4 := cp ∘ H.c_ch.symm
    IsOpen (Φ '' U_sub) ∧
    Φ '' U_sub ⊆ H.c_ch.target ∧
    Set.InjOn Φ U_sub ∧
    (∀ y ∈ U_sub, Φ_inv (Φ y) = y) ∧
    (∀ z ∈ Φ '' U_sub, Φ (Φ_inv z) = z) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub) ∧
    (∀ y ∈ U_sub, ∀ a b : Fin 4,
      cMetricInChart4 g_ext fc.c y a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun w => Φ w α) y *
            oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β *
            pderiv4 b (fun w => Φ w β) y) ∧
    (∀ y ∈ U_sub,
      0 < pderiv4 0 (fun w => Φ w 0) y ∧ 0 < pderiv4 0 (fun w => Φ w 1) y) := by
  intro cp Φ Φ_inv
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas hc0 fc.c fc.hc_atlas fc.x_def
  have hU_ball : U_sub ⊆ Metric.ball (0 : Vec4) fc.R₀ :=
    hU_sub_col.trans ((underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀)).trans fc.hK_ball)
  have hU_cp : U_sub ⊆ cp.target := fun y hy =>
    ⟨fc.hball_target (hU_ball hy), fc.hU_range (hU_sub_col hy)⟩
  have hU_in_H' : ∀ y ∈ U_sub, cp.symm y ∈ H.c_ch.source := hU_in_H
  have hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact H.c_ch.map_source (hU_in_H' y hy)
  have hleft : ∀ y ∈ U_sub, Φ_inv (Φ y) = y := by
    intro y hy
    change cp (H.c_ch.symm (H.c_ch (cp.symm y))) = y
    rw [H.c_ch.left_inv (hU_in_H' y hy), cp.right_inv (hU_cp hy)]
  have hinj : Set.InjOn Φ U_sub := fun y₁ hy₁ y₂ hy₂ h => by
    rw [← hleft y₁ hy₁, ← hleft y₂ hy₂, h]
  have hright : ∀ z ∈ Φ '' U_sub, Φ (Φ_inv z) = z := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hleft y hy]
  have hΦ_open : IsOpen (Φ '' U_sub) := by
    have heq : Φ '' U_sub = H.c_ch.target ∩ H.c_ch.symm ⁻¹' (cp.source ∩ cp ⁻¹' U_sub) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨H.c_ch.map_source (hU_in_H' y hy), ?_⟩
        change H.c_ch.symm (H.c_ch (cp.symm y)) ∈ cp.source ∩ cp ⁻¹' U_sub
        rw [H.c_ch.left_inv (hU_in_H' y hy)]
        exact ⟨cp.map_target (hU_cp hy), by simp only [Set.mem_preimage]; rw [cp.right_inv (hU_cp hy)]; exact hy⟩
      · rintro ⟨hz_t, hx_cp, hyU⟩
        refine ⟨cp (H.c_ch.symm z), hyU, ?_⟩
        change H.c_ch (cp.symm (cp (H.c_ch.symm z))) = z
        rw [cp.left_inv hx_cp, H.c_ch.right_inv hz_t]
    rw [heq]
    exact H.c_ch.continuousOn_symm.isOpen_inter_preimage H.c_ch.open_target
      (cp.continuousOn.isOpen_inter_preimage cp.open_source hU_open)
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub := by
    intro y hy
    have hcm : ContMDiffAt I₄ I₄ ∞ Φ y :=
      (contMDiffAt_of_mem_maximalAtlas H.hc_ch_atlas (hU_in_H' y hy)).comp y
        (contMDiffAt_symm_of_mem_maximalAtlas hcp (hU_cp hy))
    exact (contMDiffAt_iff_contDiffAt.mp hcm).contDiffWithinAt
  have hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub) := by
    rintro _ ⟨y, hy, rfl⟩
    have hz_t : Φ y ∈ H.c_ch.target := H.c_ch.map_source (hU_in_H' y hy)
    have hx_cp : H.c_ch.symm (Φ y) ∈ cp.source := by
      change H.c_ch.symm (H.c_ch (cp.symm y)) ∈ cp.source
      rw [H.c_ch.left_inv (hU_in_H' y hy)]; exact cp.map_target (hU_cp hy)
    have hcm : ContMDiffAt I₄ I₄ ∞ Φ_inv (Φ y) :=
      (contMDiffAt_of_mem_maximalAtlas hcp hx_cp).comp (Φ y)
        (contMDiffAt_symm_of_mem_maximalAtlas H.hc_ch_atlas hz_t)
    exact (contMDiffAt_iff_contDiffAt.mp hcm).contDiffWithinAt
  have hpush_pderiv : ∀ y ∈ U_sub, ∀ a α : Fin 4,
      (mvfderiv I₄ H.c_ch (cp.symm y)
        (AtlasChart.field cp (basisVec4 a) (cp.symm y))) α =
      pderiv4 a (fun w => Φ w α) y := by
    intro y hy a α
    let x := cp.symm y
    have hx_cp : x ∈ cp.source := cp.map_target (hU_cp hy)
    have hcx : cp x = y := cp.right_inv (hU_cp hy)
    have hx_H : x ∈ H.c_ch.source := hU_in_H' y hy
    let π_α : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj α
    have hrate := AtlasChart.rate cp hcp hx_cp (fun q => H.c_ch q α) (basisVec4 a)
    change mfderiv I₄ 𝓘(ℝ, ℝ) (π_α ∘ H.c_ch) x (AtlasChart.field cp (basisVec4 a) x) =
      fderiv ℝ (fun w => Φ w α) (cp x) (basisVec4 a) at hrate
    rw [hcx] at hrate
    have hcomp := mfderiv_comp x ((π_α.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas H.hc_ch_atlas hx_H).mdifferentiableAt (by simp))
    have hcomp_app :
        mfderiv I₄ 𝓘(ℝ, ℝ) (π_α ∘ H.c_ch) x (AtlasChart.field cp (basisVec4 a) x) =
        mfderiv I₄ 𝓘(ℝ, ℝ) π_α (H.c_ch x)
          (mfderiv I₄ I₄ H.c_ch x (AtlasChart.field cp (basisVec4 a) x)) := by
      rw [hcomp]; rfl
    rw [hcomp_app, mfderiv_eq_fderiv, π_α.fderiv] at hrate
    exact hrate
  have hpull_metric : ∀ y ∈ U_sub, ∀ a b : Fin 4,
      cMetricInChart4 g_ext fc.c y a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun w => Φ w α) y *
            oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β *
            pderiv4 b (fun w => Φ w β) y := by
    intro y hy a b
    rw [cMetricInChart4_eq_metricInChart4_pullback hc0 fc.c fc.hc_atlas fc.x_def (hU_cp hy)]
    dsimp [metricInChart4]
    let x := cp.symm y
    have hx_H : x ∈ H.c_ch.source := hU_in_H' y hy
    have hz_H : H.c_ch x ∈ H.c_ch.target := H.c_ch.map_source hx_H
    have hpair_H : ∀ α β : Fin 4,
        g.form x (AtlasChart.field H.c_ch (basisVec4 α) x)
          (AtlasChart.field H.c_ch (basisVec4 β) x) =
        oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y)) α β := by
      intro α β
      have hm := H.hmetric_eq (H.c_ch x) hz_H α β
      dsimp [metricInChart4] at hm
      rw [H.c_ch.left_inv hx_H] at hm
      exact hm
    change g.form x (AtlasChart.field cp (basisVec4 a) x) (AtlasChart.field cp (basisVec4 b) x) = _
    conv_lhs =>
      rw [H.tangent_decomp4 hx_H (AtlasChart.field cp (basisVec4 a) x),
          H.tangent_decomp4 hx_H (AtlasChart.field cp (basisVec4 b) x)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hpair_H]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    dsimp only [x]
    rw [hpush_pderiv y hy a α, hpush_pderiv y hy b β]
    ring
  have hpos_time : ∀ y ∈ U_sub,
      0 < pderiv4 0 (fun w => Φ w 0) y ∧ 0 < pderiv4 0 (fun w => Φ w 1) y := by
    intro y hy
    have hy_cp : y ∈ cp.target := hU_cp hy
    let x := cp.symm y
    have hx_cp : x ∈ cp.source := cp.map_target hy_cp
    have hx_H : x ∈ H.c_ch.source := hU_in_H' y hy
    have hιx : ι x = fc.c.symm y := pullbackChart4_symm_ι hc0 fc.c fc.hc_atlas fc.x_def hy_cp
    have hc_ιx : fc.c (ι x) = y := by rw [hιx, fc.c.right_inv hy_cp.1]
    have hι_src : ι x ∈ fc.c.source := by rw [hιx]; exact fc.c.map_target hy_cp.1
    have htime : g.form x (AtlasChart.field cp (basisVec4 0) x)
        (AtlasChart.field cp (basisVec4 0) x) < 0 := by
      have heq : g.form x (AtlasChart.field cp (basisVec4 0) x)
          (AtlasChart.field cp (basisVec4 0) x) = cMetricInChart4 g_ext fc.c y 0 0 := by
        rw [cMetricInChart4_eq_metricInChart4_pullback hc0 fc.c fc.hc_atlas fc.x_def hy_cp]
        rfl
      rw [heq]
      have h0 := (abs_le.mp (fc.hM_near y (hU_ball hy) 0 0)).2
      have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
      linarith
    have hfut : g.form x (T.vec x) (AtlasChart.field cp (basisVec4 0) x) < 0 := by
      have hpush := mfderiv_ι_field_pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def hx_cp (basisVec4 0)
      rw [← hc0.isometry x, hpush]
      exact fc.hT_collar x hι_src (by rw [hc_ιx]; exact hU_sub_col hy)
    have hfn := H.hfuture_null x hx_H (AtlasChart.field cp (basisVec4 0) x) htime hfut
    rwa [hpush_pderiv y hy 0 0, hpush_pderiv y hy 0 1] at hfn
  exact ⟨hΦ_open, hΦ_targ, hinj, hleft, hright, hΦ_smooth, hΦ_inv_smooth, hpull_metric, hpos_time⟩

lemma koszul_pullback_identity4
    {U V_G : Set Vec4} (hU_open : IsOpen U) (hVG_open : IsOpen V_G)
    {Φ : Vec4 → Vec4} (hΦ_c2 : ContDiffOn ℝ 2 Φ U) (hΦ_maps : Set.MapsTo Φ U V_G)
    {G g_mat : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG_c1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => G z α β) V_G)
    (hG_symm : ∀ z ∈ V_G, (G z).IsSymm)
    (hg_eq : ∀ y ∈ U, ∀ a b : Fin 4,
      g_mat y a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) y * G (Φ y) α β * pderiv4 b (fun w => Φ w β) y)
    {y : Vec4} (hy : y ∈ U) (u w : Fin 4 → ℝ) :
    let u_ch : Fin 4 → ℝ := fun α => ∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * u μ
    let w_ch : Fin 4 → ℝ := fun γ => ∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w ν
    let v : Fin 4 → ℝ := fun β => pderiv4 0 (fun q => Φ q β) y
    2 * (∑ α : Fin 4, ∑ γ : Fin 4,
          (∑ μ : Fin 4, u μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
            G (Φ y) α γ * w_ch γ) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        u_ch α * v β * w_ch γ *
          (pderiv4 α (fun z => G z γ β) (Φ y) +
            pderiv4 β (fun z => G z α γ) (Φ y) -
            pderiv4 γ (fun z => G z α β) (Φ y))) =
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      u μ * w ν *
        (pderiv4 μ (fun q => g_mat q 0 ν) y +
          pderiv4 0 (fun q => g_mat q μ ν) y -
          pderiv4 ν (fun q => g_mat q μ 0) y) := by
  intro u_ch w_ch v
  have hΦ_at : ContDiffAt ℝ 2 Φ y := hΦ_c2.contDiffAt (hU_open.mem_nhds hy)
  have hΦα_at : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun q => Φ q α) y := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffAt.comp y hΦ_at
  have hJ_diff : ∀ a α : Fin 4, DifferentiableAt ℝ (fun q => pderiv4 a (fun r => Φ r α) q) y :=
    fun a α => (contDiffAt_pderiv4 (n := 1) a (hΦα_at α) (by norm_num)).differentiableAt one_ne_zero
  have hJ_comm : ∀ c a α : Fin 4,
      pderiv4 c (fun q => pderiv4 a (fun r => Φ r α) q) y =
      pderiv4 a (fun q => pderiv4 c (fun r => Φ r α) q) y := by
    intro c a α
    have hsym := (hΦα_at α).isSymmSndFDerivAt (by simp)
    unfold pderiv4
    have h1 : fderiv ℝ (fun q => fderiv ℝ (fun r => Φ r α) q (basisVec4 a)) y (basisVec4 c) =
        fderiv ℝ (fderiv ℝ (fun r => Φ r α)) y (basisVec4 c) (basisVec4 a) := by
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun r => Φ r α)) y :=
        ((hΦα_at α).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      change fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ (basisVec4 a) ∘
        fderiv ℝ (fun r => Φ r α)) y (basisVec4 c) = _
      rw [((ContinuousLinearMap.apply ℝ ℝ (basisVec4 a)).hasFDerivAt.comp y
        hfd_diff.hasFDerivAt).fderiv]; rfl
    have h2 : fderiv ℝ (fun q => fderiv ℝ (fun r => Φ r α) q (basisVec4 c)) y (basisVec4 a) =
        fderiv ℝ (fderiv ℝ (fun r => Φ r α)) y (basisVec4 a) (basisVec4 c) := by
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun r => Φ r α)) y :=
        ((hΦα_at α).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      change fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ (basisVec4 c) ∘
        fderiv ℝ (fun r => Φ r α)) y (basisVec4 a) = _
      rw [((ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).hasFDerivAt.comp y
        hfd_diff.hasFDerivAt).fderiv]; rfl
    rw [h1, h2, hsym.eq]
  have hz_VG : Φ y ∈ V_G := hΦ_maps hy
  have hG_sym : ∀ α β : Fin 4, G (Φ y) β α = G (Φ y) α β := fun α β => by
    simpa using congrArg (fun M => M α β) (hG_symm (Φ y) hz_VG)
  have hdG_sym : ∀ γ α β : Fin 4,
      pderiv4 γ (fun z => G z β α) (Φ y) = pderiv4 γ (fun z => G z α β) (Φ y) := by
    intro γ α β
    have hev : (fun z => G z β α) =ᶠ[𝓝 (Φ y)] (fun z => G z α β) := by
      filter_upwards [hVG_open.mem_nhds hz_VG] with z hz
      simpa using congrArg (fun M => M α β) (hG_symm z hz)
    exact pderiv4_eq_of_eventuallyEq hev γ
  let G_comp : Fin 4 → Fin 4 → Vec4 → ℝ := fun α β q => G (Φ q) α β
  have hG_chain : ∀ c α β : Fin 4,
      DifferentiableAt ℝ (G_comp α β) y ∧
      pderiv4 c (G_comp α β) y =
        ∑ γ : Fin 4, pderiv4 c (fun q => Φ q γ) y * pderiv4 γ (fun z => G z α β) (Φ y) := by
    intro c α β
    have hG_diff : DifferentiableAt ℝ (fun z => G z α β) (Φ y) :=
      ((hG_c1 α β).contDiffAt (hVG_open.mem_nhds hz_VG)).differentiableAt one_ne_zero
    have hΦ_diff : DifferentiableAt ℝ Φ y := hΦ_at.differentiableAt (by norm_num)
    refine ⟨hG_diff.comp y hΦ_diff, ?_⟩
    change fderiv ℝ ((fun z => G z α β) ∘ Φ) y (basisVec4 c) = _
    rw [fderiv_comp y hG_diff hΦ_diff, ContinuousLinearMap.comp_apply]
    have hdecomp : fderiv ℝ Φ y (basisVec4 c) =
        ∑ γ : Fin 4, (fderiv ℝ (fun q => Φ q γ) y (basisVec4 c)) • basisVec4 γ := by
      conv_lhs => rw [vec4_eq_sum_basisVec4 (fderiv ℝ Φ y (basisVec4 c))]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) γ).hasFDerivAt.comp y hΦ_diff.hasFDerivAt).fderiv
      have hproj : (fderiv ℝ Φ y (basisVec4 c)) γ =
          fderiv ℝ (fun q => Φ q γ) y (basisVec4 c) := by
        change (EuclideanSpace.proj (𝕜 := ℝ) γ) (fderiv ℝ Φ y (basisVec4 c)) = _
        rw [← ContinuousLinearMap.comp_apply, ← hp]; rfl
      rw [hproj]
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun γ _ => by rw [map_smul, smul_eq_mul]; rfl
  let G₀ : Fin 4 → Fin 4 → ℝ := fun α β => G (Φ y) α β
  have hG₀_sym : ∀ α β : Fin 4, G₀ β α = G₀ α β := hG_sym
  let J_fn : Fin 4 → Fin 4 → Vec4 → ℝ := fun a α q => pderiv4 a (fun r => Φ r α) q
  have hJ_fn_d : ∀ a α : Fin 4, DifferentiableAt ℝ (J_fn a α) y := hJ_diff
  let J : Fin 4 → Fin 4 → ℝ := fun a α => pderiv4 a (fun r => Φ r α) y
  let dJ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a α =>
    pderiv4 c (fun q => pderiv4 a (fun r => Φ r α) q) y
  let dG : Fin 4 → Fin 4 → Fin 4 → ℝ := fun γ α β => pderiv4 γ (fun z => G z α β) (Φ y)
  have hdg : ∀ c a b : Fin 4,
      pderiv4 c (fun q => g_mat q a b) y =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (dJ c a α * G₀ α β * J b β +
            J a α * (∑ γ : Fin 4, J c γ * dG γ α β) * J b β +
            J a α * G₀ α β * dJ c b β) := by
    intro c a b
    have hev : (fun q => g_mat q a b) =ᶠ[𝓝 y] fun q =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          (J_fn a α q * G_comp α β q) * J_fn b β q := by
      filter_upwards [hU_open.mem_nhds hy] with q hq
      exact hg_eq q hq a b
    rw [pderiv4_eq_of_eventuallyEq hev c]
    rw [pderiv4_finset_sum Finset.univ _ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hJ_fn_d a α).fun_mul (hG_chain c α β).1).fun_mul (hJ_fn_d b β)) c]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_finset_sum Finset.univ _ (fun β _ =>
      ((hJ_fn_d a α).fun_mul (hG_chain c α β).1).fun_mul (hJ_fn_d b β)) c]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul' ((hJ_fn_d a α).fun_mul (hG_chain c α β).1) (hJ_fn_d b β) c,
        pderiv4_mul' (hJ_fn_d a α) (hG_chain c α β).1 c,
        (hG_chain c α β).2]
    dsimp [J, dJ, dG, J_fn, G_comp, G₀]; ring
  change 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, u μ * dJ μ 0 α) * G₀ α γ * w_ch γ) +
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      u_ch α * v β * w_ch γ * (dG α γ β + dG β α γ - dG γ α β)) =
    ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν *
      (pderiv4 μ (fun q => g_mat q 0 ν) y +
        pderiv4 0 (fun q => g_mat q μ ν) y -
        pderiv4 ν (fun q => g_mat q μ 0) y)
  simp_rw [hdg]
  have hrhs_split :
      (∑ μ : Fin 4, ∑ ν : Fin 4, u μ * w ν *
        ((∑ α : Fin 4, ∑ β : Fin 4,
            (dJ μ 0 α * G₀ α β * J ν β +
              J 0 α * (∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β +
              J 0 α * G₀ α β * dJ μ ν β)) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            (dJ 0 μ α * G₀ α β * J ν β +
              J μ α * (∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β +
              J μ α * G₀ α β * dJ 0 ν β)) -
          (∑ α : Fin 4, ∑ β : Fin 4,
            (dJ ν μ α * G₀ α β * J 0 β +
              J μ α * (∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β +
              J μ α * G₀ α β * dJ ν 0 β)))) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        u μ * w ν * (dJ μ 0 α * G₀ α β * J ν β + dJ 0 μ α * G₀ α β * J ν β +
          J 0 α * G₀ α β * dJ μ ν β - dJ ν μ α * G₀ α β * J 0 β +
          J μ α * G₀ α β * dJ 0 ν β - J μ α * G₀ α β * dJ ν 0 β)) +
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, u μ * w ν * J 0 α * J μ γ * J ν β * dG γ α β) +
         (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, u μ * w ν * J μ α * J 0 γ * J ν β * dG γ α β) -
         (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, u μ * w ν * J μ α * J ν γ * J 0 β * dG γ α β))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hinner : ∀ α β : Fin 4,
        u μ * w ν *
          ((dJ μ 0 α * G₀ α β * J ν β +
              J 0 α * (∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β +
              J 0 α * G₀ α β * dJ μ ν β) +
            (dJ 0 μ α * G₀ α β * J ν β +
              J μ α * (∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β +
              J μ α * G₀ α β * dJ 0 ν β) -
            (dJ ν μ α * G₀ α β * J 0 β +
              J μ α * (∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β +
              J μ α * G₀ α β * dJ ν 0 β)) =
        u μ * w ν * (dJ μ 0 α * G₀ α β * J ν β + dJ 0 μ α * G₀ α β * J ν β +
          J 0 α * G₀ α β * dJ μ ν β - dJ ν μ α * G₀ α β * J 0 β +
          J μ α * G₀ α β * dJ 0 ν β - J μ α * G₀ α β * dJ ν 0 β) +
        ((∑ γ : Fin 4, u μ * w ν * J 0 α * J μ γ * J ν β * dG γ α β) +
         (∑ γ : Fin 4, u μ * w ν * J μ α * J 0 γ * J ν β * dG γ α β) -
         (∑ γ : Fin 4, u μ * w ν * J μ α * J ν γ * J 0 β * dG γ α β)) := by
      intro α β
      have s1 : u μ * w ν * (J 0 α * (∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β) =
          ∑ γ : Fin 4, u μ * w ν * J 0 α * J μ γ * J ν β * dG γ α β := by
        have h1 : u μ * w ν * (J 0 α * (∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β) =
            (u μ * w ν * J 0 α * J ν β) * ∑ γ : Fin 4, J μ γ * dG γ α β := by ring
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => by ring
      have s2 : u μ * w ν * (J μ α * (∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β) =
          ∑ γ : Fin 4, u μ * w ν * J μ α * J 0 γ * J ν β * dG γ α β := by
        have h1 : u μ * w ν * (J μ α * (∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β) =
            (u μ * w ν * J μ α * J ν β) * ∑ γ : Fin 4, J 0 γ * dG γ α β := by ring
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => by ring
      have s3 : u μ * w ν * (J μ α * (∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β) =
          ∑ γ : Fin 4, u μ * w ν * J μ α * J ν γ * J 0 β * dG γ α β := by
        have h1 : u μ * w ν * (J μ α * (∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β) =
            (u μ * w ν * J μ α * J 0 β) * ∑ γ : Fin 4, J ν γ * dG γ α β := by ring
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => by ring
      linarith
    have hcomb :
        (∑ α : Fin 4, ∑ β : Fin 4,
            (dJ μ 0 α * G₀ α β * J ν β + (J 0 α * ∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β +
              J 0 α * G₀ α β * dJ μ ν β)) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            (dJ 0 μ α * G₀ α β * J ν β + (J μ α * ∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β +
              J μ α * G₀ α β * dJ 0 ν β)) -
          (∑ α : Fin 4, ∑ β : Fin 4,
            (dJ ν μ α * G₀ α β * J 0 β + (J μ α * ∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β +
              J μ α * G₀ α β * dJ ν 0 β)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          ((dJ μ 0 α * G₀ α β * J ν β + (J 0 α * ∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β +
              J 0 α * G₀ α β * dJ μ ν β) +
            (dJ 0 μ α * G₀ α β * J ν β + (J μ α * ∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β +
              J μ α * G₀ α β * dJ 0 ν β) -
            (dJ ν μ α * G₀ α β * J 0 β + (J μ α * ∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β +
              J μ α * G₀ α β * dJ ν 0 β)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hcomb, Finset.mul_sum]
    have hmul_in : ∀ α : Fin 4,
        u μ * w ν * ∑ β : Fin 4,
          ((dJ μ 0 α * G₀ α β * J ν β + (J 0 α * ∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β +
              J 0 α * G₀ α β * dJ μ ν β) +
            (dJ 0 μ α * G₀ α β * J ν β + (J μ α * ∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β +
              J μ α * G₀ α β * dJ 0 ν β) -
            (dJ ν μ α * G₀ α β * J 0 β + (J μ α * ∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β +
              J μ α * G₀ α β * dJ ν 0 β)) =
        ∑ β : Fin 4, u μ * w ν *
          ((dJ μ 0 α * G₀ α β * J ν β + (J 0 α * ∑ γ : Fin 4, J μ γ * dG γ α β) * J ν β +
              J 0 α * G₀ α β * dJ μ ν β) +
            (dJ 0 μ α * G₀ α β * J ν β + (J μ α * ∑ γ : Fin 4, J 0 γ * dG γ α β) * J ν β +
              J μ α * G₀ α β * dJ 0 ν β) -
            (dJ ν μ α * G₀ α β * J 0 β + (J μ α * ∑ γ : Fin 4, J ν γ * dG γ α β) * J 0 β +
              J μ α * G₀ α β * dJ ν 0 β)) := fun α => Finset.mul_sum _ _ _
    simp_rw [hmul_in, hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hrhs_split]
  congr 1
  · have hdJ_comm : ∀ c a α : Fin 4, dJ c a α = dJ a c α := hJ_comm
    have hcancel_J : ∀ μ ν : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          u μ * w ν * (dJ μ 0 α * G₀ α β * J ν β + dJ 0 μ α * G₀ α β * J ν β +
            J 0 α * G₀ α β * dJ μ ν β - dJ ν μ α * G₀ α β * J 0 β +
            J μ α * G₀ α β * dJ 0 ν β - J μ α * G₀ α β * dJ ν 0 β)) =
        2 * ∑ α : Fin 4, ∑ γ : Fin 4, (u μ * dJ μ 0 α) * G₀ α γ * (J ν γ * w ν) := by
      intro μ ν
      have hswap : (∑ α : Fin 4, ∑ β : Fin 4, u μ * w ν * (J 0 α * G₀ α β * dJ μ ν β)) =
          ∑ α : Fin 4, ∑ β : Fin 4, u μ * w ν * (dJ ν μ α * G₀ α β * J 0 β) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hdJ_comm μ ν α, hG₀_sym α β]; ring
      have heq_each : ∀ α β : Fin 4,
          u μ * w ν * (dJ μ 0 α * G₀ α β * J ν β + dJ 0 μ α * G₀ α β * J ν β +
            J 0 α * G₀ α β * dJ μ ν β - dJ ν μ α * G₀ α β * J 0 β +
            J μ α * G₀ α β * dJ 0 ν β - J μ α * G₀ α β * dJ ν 0 β) =
          2 * ((u μ * dJ μ 0 α) * G₀ α β * (J ν β * w ν)) +
            u μ * w ν * (J 0 α * G₀ α β * dJ μ ν β) -
            u μ * w ν * (dJ ν μ α * G₀ α β * J 0 β) := by
        intro α β
        rw [hdJ_comm 0 μ α, hdJ_comm 0 ν β]; ring
      simp_rw [heq_each, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap,
        add_sub_cancel_right, ← Finset.mul_sum]
    simp_rw [hcancel_J, ← Finset.mul_sum]
    congr 1
    -- Reorder LHS: ∑ α, ∑ γ, (∑ μ) * G * (∑ ν) = ∑ μ, ∑ ν, ∑ α, ∑ γ
    have hpull4 : ∀ α γ : Fin 4,
        (∑ μ : Fin 4, u μ * dJ μ 0 α) * G₀ α γ * w_ch γ =
        ∑ μ : Fin 4, ∑ ν : Fin 4, (u μ * dJ μ 0 α) * G₀ α γ * (J ν γ * w ν) := by
      intro α γ
      dsimp only [w_ch, J]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
    change (∑ α : Fin 4, ∑ γ : Fin 4, (∑ μ : Fin 4, u μ * dJ μ 0 α) * G₀ α γ * w_ch γ) = _
    simp_rw [hpull4]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · have hdG_sym' : ∀ γ α β : Fin 4, dG γ β α = dG γ α β := hdG_sym
    have hreindex : ∀ μ ν : Fin 4,
        ((∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, u μ * w ν * J 0 α * J μ γ * J ν β * dG γ α β) +
         (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, u μ * w ν * J μ α * J 0 γ * J ν β * dG γ α β) -
         (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, u μ * w ν * J μ α * J ν γ * J 0 β * dG γ α β)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          (J μ α * u μ) * J 0 β * (J ν γ * w ν) * (dG α γ β + dG β α γ - dG γ α β) := by
      intro μ ν
      -- Term 1: swap inner (β, γ), then outer (α, γ) so old (γ, α, β) -> new (α, β, γ)!
      have hT1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          u μ * w ν * J 0 α * J μ γ * J ν β * dG γ α β) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            (J μ α * u μ) * J 0 β * (J ν γ * w ν) * dG α γ β := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun γ _ => by rw [hdG_sym' α β γ]; ring
      have hT2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          u μ * w ν * J μ α * J 0 γ * J ν β * dG γ α β) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            (J μ α * u μ) * J 0 β * (J ν γ * w ν) * dG β α γ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
      have hT3 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          u μ * w ν * J μ α * J ν γ * J 0 β * dG γ α β) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            (J μ α * u μ) * J 0 β * (J ν γ * w ν) * dG γ α β := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun γ _ => by ring
      rw [hT1, hT2, hT3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [hreindex]
    change (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, J μ α * u μ) * J 0 β * (∑ ν : Fin 4, J ν γ * w ν) *
          (dG α γ β + dG β α γ - dG γ α β)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        (J μ α * u μ) * J 0 β * (J ν γ * w ν) * (dG α γ β + dG β α γ - dG γ α β)
    have hpull_μ : ∀ α β γ : Fin 4,
        (∑ μ : Fin 4, J μ α * u μ) * J 0 β * (∑ ν : Fin 4, J ν γ * w ν) *
          (dG α γ β + dG β α γ - dG γ α β) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (J μ α * u μ) * J 0 β * (J ν γ * w ν) * (dG α γ β + dG β α γ - dG γ α β) := by
      intro α β γ
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have h1 : J μ α * u μ * J 0 β * (∑ ν : Fin 4, J ν γ * w ν) *
          (dG α γ β + dG β α γ - dG γ α β) =
          (∑ ν : Fin 4, J ν γ * w ν) *
            (J μ α * u μ * J 0 β * (dG α γ β + dG β α γ - dG γ α β)) := by ring
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hpull_μ]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]

lemma pderiv_V_doubleNull_quad4
    {V_G : Set Vec4} (hVG_open : IsOpen V_G)
    {Ω_ch : Vec4 → ℝ} {γ_ch : Vec4 → Matrix (Fin 2) (Fin 2) ℝ} {b_shift : Vec4 → Fin 2 → ℝ}
    (hΩ : ContDiffOn ℝ 1 Ω_ch V_G)
    (hγ : ∀ a b : Fin 2, ContDiffOn ℝ 1 (fun z => γ_ch z a b) V_G)
    (hb : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => b_shift z a) V_G)
    (hγ_sym : ∀ z ∈ V_G, (γ_ch z).IsSymm)
    {z : Vec4} (hz : z ∈ V_G) (v : Fin 4 → ℝ) :
    let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
      oneSidedDoubleNullMetricMat4 (Ω_ch q) (γ_ch q) (b_shift q)
    let w_scr : Fin 2 → ℝ := fun a => v (if a = 0 then 2 else 3) - b_shift z a * v 0
    (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G q α β) z) =
      -8 * Ω_ch z * pderiv4 1 Ω_ch z * v 0 * v 1 +
      (∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => γ_ch q a b) z * w_scr a * w_scr b) -
      2 * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
        γ_ch z a b * pderiv4 1 (fun q => b_shift q a) z * w_scr b) := by
  intro G w_scr
  have hΩ_d : DifferentiableAt ℝ Ω_ch z := (hΩ.contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  let γf : Fin 2 → Fin 2 → Vec4 → ℝ := fun a b q => γ_ch q a b
  let bf : Fin 2 → Vec4 → ℝ := fun a q => b_shift q a
  have hγ_d : ∀ a b : Fin 2, DifferentiableAt ℝ (γf a b) z := fun a b =>
    ((hγ a b).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hb_d : ∀ a : Fin 2, DifferentiableAt ℝ (bf a) z := fun a =>
    ((hb a).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hγ10 : γ_ch z 1 0 = γ_ch z 0 1 := by simpa using congrArg (fun M => M 0 1) (hγ_sym z hz)
  have hdγ10 : pderiv4 1 (fun q => γ_ch q 1 0) z = pderiv4 1 (fun q => γ_ch q 0 1) z := by
    have hev : (fun q => γ_ch q 1 0) =ᶠ[𝓝 z] (fun q => γ_ch q 0 1) := by
      filter_upwards [hVG_open.mem_nhds hz] with q hq
      simpa using congrArg (fun M => M 0 1) (hγ_sym q hq)
    exact pderiv4_eq_of_eventuallyEq hev 1
  have hdΩ2 : pderiv4 1 (fun q => -2 * (Ω_ch q) ^ 2) z = -4 * Ω_ch z * pderiv4 1 Ω_ch z := by
    have heq : (fun q => -2 * (Ω_ch q) ^ 2) = fun q => (-2 * Ω_ch q) * Ω_ch q := by ext q; ring
    rw [heq, pderiv4_mul' (hΩ_d.const_mul (-2)) hΩ_d 1, pderiv4_const_mul (-2) hΩ_d 1]; ring
  have hd00 : pderiv4 1 (fun q => G q 0 0) z =
      pderiv4 1 (fun q => γ_ch q 0 0) z * (b_shift z 0) ^ 2 +
      pderiv4 1 (fun q => γ_ch q 0 1) z * (b_shift z 0 * b_shift z 1) +
      pderiv4 1 (fun q => γ_ch q 1 0) z * (b_shift z 1 * b_shift z 0) +
      pderiv4 1 (fun q => γ_ch q 1 1) z * (b_shift z 1) ^ 2 +
      2 * γ_ch z 0 0 * b_shift z 0 * pderiv4 1 (fun q => b_shift q 0) z +
      2 * γ_ch z 0 1 * (pderiv4 1 (fun q => b_shift q 0) z * b_shift z 1 +
        b_shift z 0 * pderiv4 1 (fun q => b_shift q 1) z) +
      2 * γ_ch z 1 1 * b_shift z 1 * pderiv4 1 (fun q => b_shift q 1) z := by
    have heq : (fun q => G q 0 0) = fun q =>
        ((γf 0 0 q * bf 0 q) * bf 0 q + (γf 0 1 q * bf 0 q) * bf 1 q) +
        ((γf 1 0 q * bf 1 q) * bf 0 q + (γf 1 1 q * bf 1 q) * bf 1 q) := by
      ext q; simp [G, γf, bf, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]
    have d00 := hγ_d 0 0; have d01 := hγ_d 0 1; have d10 := hγ_d 1 0; have d11 := hγ_d 1 1
    have db0 := hb_d 0; have db1 := hb_d 1
    rw [pderiv4_add (((d00.fun_mul db0).fun_mul db0).fun_add ((d01.fun_mul db0).fun_mul db1))
          (((d10.fun_mul db1).fun_mul db0).fun_add ((d11.fun_mul db1).fun_mul db1)) 1,
        pderiv4_add ((d00.fun_mul db0).fun_mul db0) ((d01.fun_mul db0).fun_mul db1) 1,
        pderiv4_add ((d10.fun_mul db1).fun_mul db0) ((d11.fun_mul db1).fun_mul db1) 1,
        pderiv4_mul' (d00.fun_mul db0) db0 1, pderiv4_mul' d00 db0 1,
        pderiv4_mul' (d01.fun_mul db0) db1 1, pderiv4_mul' d01 db0 1,
        pderiv4_mul' (d10.fun_mul db1) db0 1, pderiv4_mul' d10 db1 1,
        pderiv4_mul' (d11.fun_mul db1) db1 1, pderiv4_mul' d11 db1 1]
    dsimp only [γf, bf]; rw [hγ10]; ring
  have hd02 : pderiv4 1 (fun q => G q 0 2) z =
      -(pderiv4 1 (fun q => γ_ch q 0 0) z * b_shift z 0 +
        γ_ch z 0 0 * pderiv4 1 (fun q => b_shift q 0) z +
        pderiv4 1 (fun q => γ_ch q 1 0) z * b_shift z 1 +
        γ_ch z 1 0 * pderiv4 1 (fun q => b_shift q 1) z) := by
    have heq : (fun q => G q 0 2) = fun q =>
        -(γf 0 0 q * bf 0 q + γf 1 0 q * bf 1 q) := by
      ext q; simp [G, γf, bf, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]; ring
    rw [heq, pderiv4_neg (((hγ_d 0 0).fun_mul (hb_d 0)).fun_add ((hγ_d 1 0).fun_mul (hb_d 1))) 1,
        pderiv4_add ((hγ_d 0 0).fun_mul (hb_d 0)) ((hγ_d 1 0).fun_mul (hb_d 1)) 1,
        pderiv4_mul' (hγ_d 0 0) (hb_d 0) 1, pderiv4_mul' (hγ_d 1 0) (hb_d 1) 1]
    dsimp only [γf, bf]; ring
  have hd20 : pderiv4 1 (fun q => G q 2 0) z = pderiv4 1 (fun q => G q 0 2) z := by
    have heq : (fun q => G q 2 0) =ᶠ[𝓝 z] (fun q => G q 0 2) := by
      filter_upwards [hVG_open.mem_nhds hz] with q hq
      simpa [G] using congrArg (fun M => M 0 2)
        (oneSidedDoubleNullMetricMat4_isSymm (Ω_ch q) (hγ_sym q hq) (b_shift q))
    exact pderiv4_eq_of_eventuallyEq heq 1
  have hd03 : pderiv4 1 (fun q => G q 0 3) z =
      -(pderiv4 1 (fun q => γ_ch q 0 1) z * b_shift z 0 +
        γ_ch z 0 1 * pderiv4 1 (fun q => b_shift q 0) z +
        pderiv4 1 (fun q => γ_ch q 1 1) z * b_shift z 1 +
        γ_ch z 1 1 * pderiv4 1 (fun q => b_shift q 1) z) := by
    have heq : (fun q => G q 0 3) = fun q =>
        -(γf 0 1 q * bf 0 q + γf 1 1 q * bf 1 q) := by
      ext q; simp [G, γf, bf, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]; ring
    rw [heq, pderiv4_neg (((hγ_d 0 1).fun_mul (hb_d 0)).fun_add ((hγ_d 1 1).fun_mul (hb_d 1))) 1,
        pderiv4_add ((hγ_d 0 1).fun_mul (hb_d 0)) ((hγ_d 1 1).fun_mul (hb_d 1)) 1,
        pderiv4_mul' (hγ_d 0 1) (hb_d 0) 1, pderiv4_mul' (hγ_d 1 1) (hb_d 1) 1]
    dsimp only [γf, bf]; ring
  have hd30 : pderiv4 1 (fun q => G q 3 0) z = pderiv4 1 (fun q => G q 0 3) z := by
    have heq : (fun q => G q 3 0) =ᶠ[𝓝 z] (fun q => G q 0 3) := by
      filter_upwards [hVG_open.mem_nhds hz] with q hq
      simpa [G] using congrArg (fun M => M 0 3)
        (oneSidedDoubleNullMetricMat4_isSymm (Ω_ch q) (hγ_sym q hq) (b_shift q))
    exact pderiv4_eq_of_eventuallyEq heq 1
  have hd01 : pderiv4 1 (fun q => G q 0 1) z = -4 * Ω_ch z * pderiv4 1 Ω_ch z := by
    have heq : (fun q => G q 0 1) = fun q => -2 * (Ω_ch q) ^ 2 := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq, hdΩ2]
  have hd10 : pderiv4 1 (fun q => G q 1 0) z = -4 * Ω_ch z * pderiv4 1 Ω_ch z := by
    have heq : (fun q => G q 1 0) = fun q => -2 * (Ω_ch q) ^ 2 := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq, hdΩ2]
  have hd11 : pderiv4 1 (fun q => G q 1 1) z = 0 := by
    have heq : (fun q => G q 1 1) = fun _ => (0 : ℝ) := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]; unfold pderiv4; simp
  have hd12 : pderiv4 1 (fun q => G q 1 2) z = 0 := by
    have heq : (fun q => G q 1 2) = fun _ => (0 : ℝ) := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]; unfold pderiv4; simp
  have hd21 : pderiv4 1 (fun q => G q 2 1) z = 0 := by
    have heq : (fun q => G q 2 1) = fun _ => (0 : ℝ) := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]; unfold pderiv4; simp
  have hd13 : pderiv4 1 (fun q => G q 1 3) z = 0 := by
    have heq : (fun q => G q 1 3) = fun _ => (0 : ℝ) := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]; unfold pderiv4; simp
  have hd31 : pderiv4 1 (fun q => G q 3 1) z = 0 := by
    have heq : (fun q => G q 3 1) = fun _ => (0 : ℝ) := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]; unfold pderiv4; simp
  have hd22 : pderiv4 1 (fun q => G q 2 2) z = pderiv4 1 (fun q => γ_ch q 0 0) z := by
    have heq : (fun q => G q 2 2) = fun q => γ_ch q 0 0 := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]
  have hd23 : pderiv4 1 (fun q => G q 2 3) z = pderiv4 1 (fun q => γ_ch q 0 1) z := by
    have heq : (fun q => G q 2 3) = fun q => γ_ch q 0 1 := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]
  have hd32 : pderiv4 1 (fun q => G q 3 2) z = pderiv4 1 (fun q => γ_ch q 1 0) z := by
    have heq : (fun q => G q 3 2) = fun q => γ_ch q 1 0 := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]
  have hd33 : pderiv4 1 (fun q => G q 3 3) z = pderiv4 1 (fun q => γ_ch q 1 1) z := by
    have heq : (fun q => G q 3 3) = fun q => γ_ch q 1 1 := by
      ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    rw [heq]
  let γ0 : Fin 2 → Fin 2 → ℝ := fun a b => γ_ch z a b
  let d1γ : Fin 2 → Fin 2 → ℝ := fun a b => pderiv4 1 (fun q => γ_ch q a b) z
  simp only [Fin.sum_univ_four, Fin.sum_univ_two,
    hd20, hd30, hd00, hd01, hd02, hd03, hd10, hd11, hd12, hd13, hd21, hd22, hd23, hd31, hd32, hd33]
  dsimp only [w_scr]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero]
  change _ = -8 * Ω_ch z * pderiv4 1 Ω_ch z * v 0 * v 1 +
    ((d1γ 0 0 * _ * _ + d1γ 0 1 * _ * _) + (d1γ 1 0 * _ * _ + d1γ 1 1 * _ * _)) -
    2 * v 0 * ((γ0 0 0 * _ * _ + γ0 0 1 * _ * _) + (γ0 1 0 * _ * _ + γ0 1 1 * _ * _))
  have hγ10' : γ0 1 0 = γ0 0 1 := hγ10
  have hdγ10' : d1γ 1 0 = d1γ 0 1 := hdγ10
  dsimp only [γ0, d1γ] at *
  rw [hγ10, hdγ10]
  ring

lemma pderiv_P_doubleNull_quad4
    {V_G : Set Vec4} (hVG_open : IsOpen V_G)
    {Ω_ch : Vec4 → ℝ} {γ_ch : Vec4 → Matrix (Fin 2) (Fin 2) ℝ} {b_shift : Vec4 → Fin 2 → ℝ}
    (hΩ : ContDiffOn ℝ 1 Ω_ch V_G)
    (hγ : ∀ a b : Fin 2, ContDiffOn ℝ 1 (fun z => γ_ch z a b) V_G)
    (hb : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => b_shift z a) V_G)
    (hγ_sym : ∀ z ∈ V_G, (γ_ch z).IsSymm)
    {z : Vec4} (hz : z ∈ V_G) (v : Fin 4 → ℝ) :
    let G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
      oneSidedDoubleNullMetricMat4 (Ω_ch q) (γ_ch q) (b_shift q)
    let P_vec : Fin 4 → ℝ := ![1, 0, b_shift z 0, b_shift z 1]
    let dP : (Vec4 → ℝ) → ℝ := fun f =>
      pderiv4 0 f z + b_shift z 0 * pderiv4 2 f z + b_shift z 1 * pderiv4 3 f z
    let w_scr : Fin 2 → ℝ := fun a => v (if a = 0 then 2 else 3) - b_shift z a * v 0
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        v α * v β * P_vec γ * pderiv4 γ (fun q => G q α β) z) +
      2 * (∑ B : Fin 2,
        (∑ α : Fin 4, v α * G z α (if B = 0 then 2 else 3)) *
        (∑ γ : Fin 4, v γ * pderiv4 γ (fun q => b_shift q B) z)) =
      -8 * Ω_ch z * dP Ω_ch * v 0 * v 1 +
      (∑ a : Fin 2, ∑ b : Fin 2, dP (fun q => γ_ch q a b) * w_scr a * w_scr b) +
      2 * (∑ a : Fin 2, ∑ b : Fin 2, γ_ch z a b * w_scr a *
        (v 1 * pderiv4 1 (fun q => b_shift q b) z +
          w_scr 0 * pderiv4 2 (fun q => b_shift q b) z +
          w_scr 1 * pderiv4 3 (fun q => b_shift q b) z)) := by
  intro G P_vec dP w_scr
  have hΩ_d : DifferentiableAt ℝ Ω_ch z := (hΩ.contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  let γf : Fin 2 → Fin 2 → Vec4 → ℝ := fun a b q => γ_ch q a b
  let bf : Fin 2 → Vec4 → ℝ := fun a q => b_shift q a
  have hγ_d : ∀ a b : Fin 2, DifferentiableAt ℝ (γf a b) z := fun a b =>
    ((hγ a b).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hb_d : ∀ a : Fin 2, DifferentiableAt ℝ (bf a) z := fun a =>
    ((hb a).contDiffAt (hVG_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hγ10 : γ_ch z 1 0 = γ_ch z 0 1 := by simpa using congrArg (fun M => M 0 1) (hγ_sym z hz)
  have hdγ_sym : ∀ c : Fin 4, pderiv4 c (fun q => γ_ch q 1 0) z = pderiv4 c (fun q => γ_ch q 0 1) z := by
    intro c
    have hev : (fun q => γ_ch q 1 0) =ᶠ[𝓝 z] (fun q => γ_ch q 0 1) := by
      filter_upwards [hVG_open.mem_nhds hz] with q hq
      simpa using congrArg (fun M => M 0 1) (hγ_sym q hq)
    exact pderiv4_eq_of_eventuallyEq hev c
  have hdG_entry : ∀ c : Fin 4,
      pderiv4 c (fun q => G q 0 0) z =
        pderiv4 c (fun q => γ_ch q 0 0) z * (b_shift z 0) ^ 2 +
        pderiv4 c (fun q => γ_ch q 0 1) z * (b_shift z 0 * b_shift z 1) +
        pderiv4 c (fun q => γ_ch q 1 0) z * (b_shift z 1 * b_shift z 0) +
        pderiv4 c (fun q => γ_ch q 1 1) z * (b_shift z 1) ^ 2 +
        2 * γ_ch z 0 0 * b_shift z 0 * pderiv4 c (fun q => b_shift q 0) z +
        2 * γ_ch z 0 1 * (pderiv4 c (fun q => b_shift q 0) z * b_shift z 1 +
          b_shift z 0 * pderiv4 c (fun q => b_shift q 1) z) +
        2 * γ_ch z 1 1 * b_shift z 1 * pderiv4 c (fun q => b_shift q 1) z ∧
      pderiv4 c (fun q => G q 0 1) z = -4 * Ω_ch z * pderiv4 c Ω_ch z ∧
      pderiv4 c (fun q => G q 1 0) z = -4 * Ω_ch z * pderiv4 c Ω_ch z ∧
      pderiv4 c (fun q => G q 0 2) z =
        -(pderiv4 c (fun q => γ_ch q 0 0) z * b_shift z 0 +
          γ_ch z 0 0 * pderiv4 c (fun q => b_shift q 0) z +
          pderiv4 c (fun q => γ_ch q 1 0) z * b_shift z 1 +
          γ_ch z 1 0 * pderiv4 c (fun q => b_shift q 1) z) ∧
      pderiv4 c (fun q => G q 2 0) z = pderiv4 c (fun q => G q 0 2) z ∧
      pderiv4 c (fun q => G q 0 3) z =
        -(pderiv4 c (fun q => γ_ch q 0 1) z * b_shift z 0 +
          γ_ch z 0 1 * pderiv4 c (fun q => b_shift q 0) z +
          pderiv4 c (fun q => γ_ch q 1 1) z * b_shift z 1 +
          γ_ch z 1 1 * pderiv4 c (fun q => b_shift q 1) z) ∧
      pderiv4 c (fun q => G q 3 0) z = pderiv4 c (fun q => G q 0 3) z ∧
      pderiv4 c (fun q => G q 1 1) z = 0 ∧
      pderiv4 c (fun q => G q 1 2) z = 0 ∧
      pderiv4 c (fun q => G q 2 1) z = 0 ∧
      pderiv4 c (fun q => G q 1 3) z = 0 ∧
      pderiv4 c (fun q => G q 3 1) z = 0 ∧
      pderiv4 c (fun q => G q 2 2) z = pderiv4 c (fun q => γ_ch q 0 0) z ∧
      pderiv4 c (fun q => G q 2 3) z = pderiv4 c (fun q => γ_ch q 0 1) z ∧
      pderiv4 c (fun q => G q 3 2) z = pderiv4 c (fun q => γ_ch q 1 0) z ∧
      pderiv4 c (fun q => G q 3 3) z = pderiv4 c (fun q => γ_ch q 1 1) z := by
    intro c
    have hdΩ2 : pderiv4 c (fun q => -2 * (Ω_ch q) ^ 2) z = -4 * Ω_ch z * pderiv4 c Ω_ch z := by
      have heq : (fun q => -2 * (Ω_ch q) ^ 2) = fun q => (-2 * Ω_ch q) * Ω_ch q := by ext q; ring
      rw [heq, pderiv4_mul' (hΩ_d.const_mul (-2)) hΩ_d c, pderiv4_const_mul (-2) hΩ_d c]; ring
    have d00 := hγ_d 0 0; have d01 := hγ_d 0 1; have d10 := hγ_d 1 0; have d11 := hγ_d 1 1
    have db0 := hb_d 0; have db1 := hb_d 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have heq : (fun q => G q 0 0) = fun q =>
          ((γf 0 0 q * bf 0 q) * bf 0 q + (γf 0 1 q * bf 0 q) * bf 1 q) +
          ((γf 1 0 q * bf 1 q) * bf 0 q + (γf 1 1 q * bf 1 q) * bf 1 q) := by
        ext q; simp [G, γf, bf, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq,
          pderiv4_add (((d00.fun_mul db0).fun_mul db0).fun_add ((d01.fun_mul db0).fun_mul db1))
            (((d10.fun_mul db1).fun_mul db0).fun_add ((d11.fun_mul db1).fun_mul db1)) c,
          pderiv4_add ((d00.fun_mul db0).fun_mul db0) ((d01.fun_mul db0).fun_mul db1) c,
          pderiv4_add ((d10.fun_mul db1).fun_mul db0) ((d11.fun_mul db1).fun_mul db1) c,
          pderiv4_mul' (d00.fun_mul db0) db0 c, pderiv4_mul' d00 db0 c,
          pderiv4_mul' (d01.fun_mul db0) db1 c, pderiv4_mul' d01 db0 c,
          pderiv4_mul' (d10.fun_mul db1) db0 c, pderiv4_mul' d10 db1 c,
          pderiv4_mul' (d11.fun_mul db1) db1 c, pderiv4_mul' d11 db1 c]
      dsimp only [γf, bf]; rw [hγ10]; ring
    · have heq : (fun q => G q 0 1) = fun q => -2 * (Ω_ch q) ^ 2 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq, hdΩ2]
    · have heq : (fun q => G q 1 0) = fun q => -2 * (Ω_ch q) ^ 2 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq, hdΩ2]
    · have heq : (fun q => G q 0 2) = fun q =>
          -(γf 0 0 q * bf 0 q + γf 1 0 q * bf 1 q) := by
        ext q; simp [G, γf, bf, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]; ring
      rw [heq, pderiv4_neg ((d00.fun_mul db0).fun_add (d10.fun_mul db1)) c,
          pderiv4_add (d00.fun_mul db0) (d10.fun_mul db1) c,
          pderiv4_mul' d00 db0 c, pderiv4_mul' d10 db1 c]
      dsimp only [γf, bf]; ring
    · have heq : (fun q => G q 2 0) =ᶠ[𝓝 z] (fun q => G q 0 2) := by
        filter_upwards [hVG_open.mem_nhds hz] with q hq
        simpa [G] using congrArg (fun M => M 0 2)
          (oneSidedDoubleNullMetricMat4_isSymm (Ω_ch q) (hγ_sym q hq) (b_shift q))
      exact pderiv4_eq_of_eventuallyEq heq c
    · have heq : (fun q => G q 0 3) = fun q =>
          -(γf 0 1 q * bf 0 q + γf 1 1 q * bf 1 q) := by
        ext q; simp [G, γf, bf, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]; ring
      rw [heq, pderiv4_neg ((d01.fun_mul db0).fun_add (d11.fun_mul db1)) c,
          pderiv4_add (d01.fun_mul db0) (d11.fun_mul db1) c,
          pderiv4_mul' d01 db0 c, pderiv4_mul' d11 db1 c]
      dsimp only [γf, bf]; ring
    · have heq : (fun q => G q 3 0) =ᶠ[𝓝 z] (fun q => G q 0 3) := by
        filter_upwards [hVG_open.mem_nhds hz] with q hq
        simpa [G] using congrArg (fun M => M 0 3)
          (oneSidedDoubleNullMetricMat4_isSymm (Ω_ch q) (hγ_sym q hq) (b_shift q))
      exact pderiv4_eq_of_eventuallyEq heq c
    · have heq : (fun q => G q 1 1) = fun _ => (0 : ℝ) := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; unfold pderiv4; simp
    · have heq : (fun q => G q 1 2) = fun _ => (0 : ℝ) := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; unfold pderiv4; simp
    · have heq : (fun q => G q 2 1) = fun _ => (0 : ℝ) := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; unfold pderiv4; simp
    · have heq : (fun q => G q 1 3) = fun _ => (0 : ℝ) := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; unfold pderiv4; simp
    · have heq : (fun q => G q 3 1) = fun _ => (0 : ℝ) := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; unfold pderiv4; simp
    · have heq : (fun q => G q 2 2) = fun q => γ_ch q 0 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]
    · have heq : (fun q => G q 2 3) = fun q => γ_ch q 0 1 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]
    · have heq : (fun q => G q 3 2) = fun q => γ_ch q 1 0 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]
    · have heq : (fun q => G q 3 3) = fun q => γ_ch q 1 1 := by
        ext q; simp [G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]
  have hG_23 :
      (∑ α : Fin 4, v α * G z α 2) = γ_ch z 0 0 * w_scr 0 + γ_ch z 0 1 * w_scr 1 ∧
      (∑ α : Fin 4, v α * G z α 3) = γ_ch z 0 1 * w_scr 0 + γ_ch z 1 1 * w_scr 1 := by
    refine ⟨?_, ?_⟩ <;>
    · simp only [Fin.sum_univ_four, G, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two, Matrix.of_apply]
      dsimp only [w_scr]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [hγ10]
      ring
  rcases hdG_entry 0 with ⟨e0_00, e0_01, e0_10, e0_02, e0_20, e0_03, e0_30, e0_11, e0_12, e0_21, e0_13, e0_31, e0_22, e0_23, e0_32, e0_33⟩
  rcases hdG_entry 2 with ⟨e2_00, e2_01, e2_10, e2_02, e2_20, e2_03, e2_30, e2_11, e2_12, e2_21, e2_13, e2_31, e2_22, e2_23, e2_32, e2_33⟩
  rcases hdG_entry 3 with ⟨e3_00, e3_01, e3_10, e3_02, e3_20, e3_03, e3_30, e3_11, e3_12, e3_21, e3_13, e3_31, e3_22, e3_23, e3_32, e3_33⟩
  have hswap_γ : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      v α * v β * P_vec γ * pderiv4 γ (fun q => G q α β) z) =
      ∑ γ : Fin 4, P_vec γ * (∑ α : Fin 4, ∑ β : Fin 4,
        v α * v β * pderiv4 γ (fun q => G q α β) z) := by
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hswap_γ]
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
  rw [hG_23.1, hG_23.2]
  simp only [Fin.sum_univ_four, P_vec, dP,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, one_mul, add_zero,
    e0_20, e0_30, e0_00, e0_01, e0_02, e0_03, e0_10, e0_11, e0_12, e0_13, e0_21, e0_22, e0_23, e0_31, e0_32, e0_33,
    e2_20, e2_30, e2_00, e2_01, e2_02, e2_03, e2_10, e2_11, e2_12, e2_13, e2_21, e2_22, e2_23, e2_31, e2_32, e2_33,
    e3_20, e3_30, e3_00, e3_01, e3_02, e3_03, e3_10, e3_11, e3_12, e3_13, e3_21, e3_22, e3_23, e3_31, e3_32, e3_33]
  dsimp only [w_scr]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero]
  rw [hγ10, hdγ_sym 0, hdγ_sym 2, hdγ_sym 3]
  ring

lemma pderiv4_comp_inv_eq_delta4
    {U V_G : Set Vec4} (hU_open : IsOpen U) (hVG_open : IsOpen V_G)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_c1 : ContDiffOn ℝ 1 Φ U) (hΦ_inv_c1 : ContDiffOn ℝ 1 Φ_inv V_G)
    (hmaps : Set.MapsTo Φ U V_G)
    (hleft : ∀ q ∈ U, Φ_inv (Φ q) = q)
    {y : Vec4} (hy : y ∈ U) (γ β : Fin 4) :
    (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * pderiv4 β (fun z => Φ_inv z ν) (Φ y)) =
      if γ = β then 1 else 0 := by
  have hy_VG : Φ y ∈ V_G := hmaps hy
  have hΦ_d : DifferentiableAt ℝ Φ y :=
    (hΦ_c1.contDiffAt (hU_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hΦ_inv_d : DifferentiableAt ℝ Φ_inv (Φ y) :=
    (hΦ_inv_c1.contDiffAt (hVG_open.mem_nhds hy_VG)).differentiableAt one_ne_zero
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun γ ν => pderiv4 ν (fun q => Φ q γ) y
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun ν β => pderiv4 β (fun z => Φ_inv z ν) (Φ y)
  have hBA : B * A = 1 := by
    ext ν μ
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hev : (fun q => Φ_inv (Φ q) ν) =ᶠ[𝓝 y] fun q => q ν := by
      filter_upwards [hU_open.mem_nhds hy] with q hq
      rw [hleft q hq]
    have hlhs : pderiv4 μ (fun q => Φ_inv (Φ q) ν) y = if ν = μ then 1 else 0 := by
      rw [pderiv4_eq_of_eventuallyEq hev μ]
      unfold pderiv4
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) ν) y (basisVec4 μ) = _
      rw [(EuclideanSpace.proj (𝕜 := ℝ) ν).fderiv]
      simp [basisVec4]
    rw [← hlhs]
    symm
    have hν_d : DifferentiableAt ℝ (fun z => Φ_inv z ν) (Φ y) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) ν).differentiableAt).comp (Φ y) hΦ_inv_d
    change fderiv ℝ ((fun z => Φ_inv z ν) ∘ Φ) y (basisVec4 μ) = _
    rw [fderiv_comp y hν_d hΦ_d, ContinuousLinearMap.comp_apply]
    have hdecomp : fderiv ℝ Φ y (basisVec4 μ) =
        ∑ α : Fin 4, (pderiv4 μ (fun q => Φ q α) y) • basisVec4 α := by
      conv_lhs => rw [vec4_eq_sum_basisVec4 (fderiv ℝ Φ y (basisVec4 μ))]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp y hΦ_d.hasFDerivAt).fderiv
      have hproj : (fderiv ℝ Φ y (basisVec4 μ)) α = pderiv4 μ (fun q => Φ q α) y := by
        change (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ y (basisVec4 μ)) = _
        rw [← ContinuousLinearMap.comp_apply, ← hp]; rfl
      rw [hproj]
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun α _ => by
      dsimp [A, B]; rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  have hentry := congrArg (fun M => M γ β) hAB
  simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using hentry


private lemma basisVec4_zero_apply (μ : Fin 4) :
    basisVec4 0 μ = if μ = 0 then 1 else 0 := by
  dsimp [basisVec4, EuclideanSpace.single]
  fin_cases μ <;> simp

private lemma fin2_abs_mul_le_sq_add (w : Fin 2 → ℝ) (a c : Fin 2) :
    |w a| * |w c| ≤ (w 0) ^ 2 + (w 1) ^ 2 := by
  fin_cases a <;> fin_cases c
  · change |w 0| * |w 0| ≤ (w 0) ^ 2 + (w 1) ^ 2
    nlinarith only [sq_abs (w 0), sq_nonneg (w 1)]
  · change |w 0| * |w 1| ≤ (w 0) ^ 2 + (w 1) ^ 2
    nlinarith only [sq_nonneg (|w 0| - |w 1|), sq_abs (w 0), sq_abs (w 1)]
  · change |w 1| * |w 0| ≤ (w 0) ^ 2 + (w 1) ^ 2
    nlinarith only [sq_nonneg (|w 0| - |w 1|), sq_abs (w 0), sq_abs (w 1)]
  · change |w 1| * |w 1| ≤ (w 0) ^ 2 + (w 1) ^ 2
    nlinarith only [sq_abs (w 1), sq_nonneg (w 0)]

private def doubleNullRayConst4 (C_K Ω_hi Ω_lo γ_hi γ_lo : ℝ) : ℝ :=
  64 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2

private lemma doubleNullRayConst4_bounds
    {C_K Ω_hi Ω_lo γ_hi γ_lo : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K) :
    0 < doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo ∧
    (Real.sqrt γ_lo)⁻¹ ≤ 1 + γ_lo⁻¹ ∧
    2 * C_K * Ω_lo⁻¹ + 4 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ ≤
      doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo ∧
    16 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹) ≤
      doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo ∧
    4 * γ_hi * C_K * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) * (Ω_lo⁻¹) ^ 2 ≤
      32 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2 ∧
    2 * (1 + C_K) ^ 2 * Ω_lo⁻¹ + 4 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ ≤
      32 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2 := by
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hΩ_inv_pos : 0 < Ω_lo⁻¹ := inv_pos.mpr hΩ_lo_pos
  have hγ_inv_pos : 0 < γ_lo⁻¹ := inv_pos.mpr hγ_lo_pos
  have hpos : 0 < doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo := by
    dsimp [doubleNullRayConst4]; positivity
  have hsqrt_inv : (Real.sqrt γ_lo)⁻¹ ≤ 1 + γ_lo⁻¹ := by
    by_cases h1 : 1 ≤ γ_lo
    · calc (Real.sqrt γ_lo)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)
        _ ≤ 1 + γ_lo⁻¹ := le_add_of_nonneg_right hγ_inv_pos.le
    · push Not at h1
      have hlt : γ_lo ≤ Real.sqrt γ_lo := by
        conv_lhs => rw [← Real.sqrt_sq hγ_lo_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith only [hγ_lo_pos, h1])
      calc (Real.sqrt γ_lo)⁻¹ ≤ γ_lo⁻¹ := inv_anti₀ hγ_lo_pos hlt
        _ ≤ 1 + γ_lo⁻¹ := le_add_of_nonneg_left zero_le_one
  let A := 1 + C_K
  let B := 1 + Ω_hi + Ω_lo⁻¹
  let D := 1 + γ_hi + γ_lo⁻¹
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hCK_A2 : C_K ≤ A ^ 2 := by dsimp [A]; nlinarith only [hC_K_nn]
  have hO1 : Ω_lo⁻¹ ≤ B ^ 4 :=
    le_trans (by dsimp [B]; linarith : Ω_lo⁻¹ ≤ B) (by simpa using pow_le_pow_right₀ hB1 (by norm_num : 1 ≤ 4))
  have hO2 : Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 ≤ B ^ 4 := by
    have h1 : Ω_hi * Ω_lo⁻¹ ≤ B ^ 2 := by dsimp [B]; nlinarith only [hΩ_hi_pos, hΩ_inv_pos]
    calc Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 = (Ω_hi * Ω_lo⁻¹) ^ 2 := by ring
      _ ≤ (B ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = B ^ 4 := by ring
  have hO3 : Ω_hi * (Ω_lo⁻¹) ^ 2 ≤ B ^ 4 := by
    have h1 : Ω_hi ≤ B := by dsimp [B]; linarith
    have h2 : (Ω_lo⁻¹) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hΩ_inv_pos.le (by dsimp [B]; linarith) 2
    calc Ω_hi * (Ω_lo⁻¹) ^ 2 ≤ B * B ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B ^ 3 := by ring
      _ ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hO4 : (Ω_hi + Ω_hi ^ 2) * (Ω_lo⁻¹) ^ 2 ≤ B ^ 4 := by
    have h1 : Ω_hi + Ω_hi ^ 2 ≤ B ^ 2 := by dsimp [B]; nlinarith only [hΩ_hi_pos, hΩ_inv_pos]
    have h2 : (Ω_lo⁻¹) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hΩ_inv_pos.le (by dsimp [B]; linarith) 2
    calc (Ω_hi + Ω_hi ^ 2) * (Ω_lo⁻¹) ^ 2 ≤ B ^ 2 * B ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B ^ 4 := by ring
  have hG1 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD1
  have hG2 : γ_lo⁻¹ ≤ D ^ 2 :=
    le_trans (by dsimp [D]; linarith : γ_lo⁻¹ ≤ D) (by simpa using pow_le_pow_right₀ hD1 (by norm_num : 1 ≤ 2))
  have hG3 : γ_hi * (1 + γ_lo⁻¹) ≤ D ^ 2 := by
    dsimp [D]; nlinarith only [hγ_hi_pos, hγ_inv_pos]
  have p1 : C_K * Ω_lo⁻¹ ≤ A ^ 2 * B ^ 4 * D ^ 2 := by
    calc C_K * Ω_lo⁻¹ = C_K * Ω_lo⁻¹ * 1 := by ring
      _ ≤ A ^ 2 * B ^ 4 * D ^ 2 :=
        mul_le_mul (mul_le_mul hCK_A2 hO1 (by positivity) (by positivity)) hG1 zero_le_one (by positivity)
  have p2 : C_K * (Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2) * γ_lo⁻¹ ≤ A ^ 2 * B ^ 4 * D ^ 2 :=
    mul_le_mul (mul_le_mul hCK_A2 hO2 (by positivity) (by positivity)) hG2 (by positivity) (by positivity)
  have p3 : C_K * (Ω_hi * (Ω_lo⁻¹) ^ 2) * (γ_hi * (1 + γ_lo⁻¹)) ≤ A ^ 2 * B ^ 4 * D ^ 2 :=
    mul_le_mul (mul_le_mul hCK_A2 hO3 (by positivity) (by positivity)) hG3 (by positivity) (by positivity)
  have p4 : C_K * ((Ω_hi + Ω_hi ^ 2) * (Ω_lo⁻¹) ^ 2) * (γ_hi * (1 + γ_lo⁻¹)) ≤ A ^ 2 * B ^ 4 * D ^ 2 :=
    mul_le_mul (mul_le_mul hCK_A2 hO4 (by positivity) (by positivity)) hG3 (by positivity) (by positivity)
  have q1 : Ω_lo⁻¹ ≤ B ^ 4 * D ^ 2 := by
    calc Ω_lo⁻¹ = Ω_lo⁻¹ * 1 := by ring
      _ ≤ B ^ 4 * D ^ 2 := mul_le_mul hO1 hG1 zero_le_one (by positivity)
  have q2 : Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ ≤ B ^ 4 * D ^ 2 :=
    mul_le_mul hO2 hG2 (by positivity) (by positivity)
  refine ⟨hpos, hsqrt_inv, ?_, ?_, ?_, ?_⟩
  · change 2 * C_K * Ω_lo⁻¹ + 4 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ ≤ 64 * A ^ 2 * B ^ 4 * D ^ 2
    have hnn : 0 ≤ A ^ 2 * B ^ 4 * D ^ 2 := by positivity
    linarith only [p1, p2, hnn]
  · change 16 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹) ≤ 64 * A ^ 2 * B ^ 4 * D ^ 2
    have hnn : 0 ≤ A ^ 2 * B ^ 4 * D ^ 2 := by positivity
    linarith only [p3, hnn]
  · change 4 * γ_hi * C_K * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) * (Ω_lo⁻¹) ^ 2 ≤
      32 * A ^ 2 * B ^ 4 * D ^ 2
    have hsub1 : Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹ ≤ 8 * (Ω_hi + Ω_hi ^ 2) * (1 + γ_lo⁻¹) := by
      nlinarith only [hΩ_hi_pos, hγ_inv_pos]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub1 (by positivity : 0 ≤ 4 * γ_hi * C_K))
      (by positivity : 0 ≤ (Ω_lo⁻¹) ^ 2)
    linarith only [hm, p4]
  · change 2 * A ^ 2 * Ω_lo⁻¹ + 4 * A ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ ≤
      32 * A ^ 2 * B ^ 4 * D ^ 2
    have m1 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ A ^ 2)
    have m2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ A ^ 2)
    have hnn : 0 ≤ A ^ 2 * (B ^ 4 * D ^ 2) := by positivity
    linarith only [m1, m2, hnn]

private def chartMetricDerivSum4 (g_chart : Sym2Field4) (y : Vec4) : ℝ :=
  ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 σ (fun z => g_chart z μ ν) y|

private lemma chartMetricDerivSum4_nonneg (g_chart : Sym2Field4) (y : Vec4) :
    0 ≤ chartMetricDerivSum4 g_chart y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma chartMetricDerivSum4_row0_bounds (g_chart : Sym2Field4) (y : Vec4) :
    (∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q 0 ν) y|) ≤ chartMetricDerivSum4 g_chart y ∧
    (∑ σ : Fin 4, |pderiv4 σ (fun q => g_chart q 0 0) y|) ≤ chartMetricDerivSum4 g_chart y := by
  dsimp [chartMetricDerivSum4]
  refine ⟨?_, ?_⟩
  · have hA : (∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q 0 ν) y|) ≤
        ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q μ ν) y| :=
      Finset.single_le_sum
        (f := fun μ : Fin 4 => ∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q μ ν) y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    exact hA.trans (Finset.single_le_sum
      (f := fun σ : Fin 4 => ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 σ (fun q => g_chart q μ ν) y|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ 0))
  · refine Finset.sum_le_sum fun σ _ => ?_
    have hA : |pderiv4 σ (fun q => g_chart q 0 0) y| ≤
        ∑ ν : Fin 4, |pderiv4 σ (fun q => g_chart q 0 ν) y| :=
      Finset.single_le_sum
        (f := fun ν : Fin 4 => |pderiv4 σ (fun q => g_chart q 0 ν) y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    exact hA.trans (Finset.single_le_sum
      (f := fun μ : Fin 4 => ∑ ν : Fin 4, |pderiv4 σ (fun q => g_chart q μ ν) y|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 0))

private lemma oneSidedDoubleNullMetricMat4_contDiffOn_c1
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (α β : Fin 4) :
    ContDiffOn ℝ 1
      (fun z => oneSidedDoubleNullMetricMat4 (H.Ω_ch z) (H.γ_ch z) (H.b_shift z) α β)
      H.c_ch.target := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΩ1 := H.hΩ_smooth.of_le hle1
  have hγ1 := fun a b => (H.hγ_smooth a b).of_le hle1
  have hb1 := fun a => (H.hb_smooth a).of_le hle1
  have hθ_c1 : ∀ (A : Fin 2) (i : Fin 4),
      ContDiffOn ℝ 1 (fun z =>
        (if A = 0 then ![-H.b_shift z 0, 0, 1, 0] else ![-H.b_shift z 1, 0, 0, 1] : Fin 4 → ℝ) i)
        H.c_ch.target := by
    intro A i; fin_cases A <;> fin_cases i <;> simp
    · exact (hb1 0).neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hb1 1).neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
  dsimp [oneSidedDoubleNullMetricMat4]
  refine ContDiffOn.add ((contDiffOn_const.mul (hΩ1.pow 2)).mul contDiffOn_const) ?_
  exact ContDiffOn.sum fun A _ => ContDiffOn.sum fun B _ =>
    ((hγ1 A B).mul (hθ_c1 A α)).mul (hθ_c1 B β)

private lemma doubleNull_causal_screen_bounds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {z : Vec4} (hz_t : z ∈ H.c_ch.target)
    {Ω_lo Ω_hi γ_lo γ_hi : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_b : Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2))
    {v : Fin 4 → ℝ} (hv0_pos : 0 < v 0) (hv1_pos : 0 < v 1)
    (hg00_neg : -4 * (H.Ω_ch z) ^ 2 * v 0 * v 1 +
      (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b *
        (v (if a = 0 then 2 else 3) - H.b_shift z a * v 0) *
        (v (if b = 0 then 2 else 3) - H.b_shift z b * v 0)) < 0) :
    let w_scr : Fin 2 → ℝ := fun a => v (if a = 0 then 2 else 3) - H.b_shift z a * v 0
    (w_scr 0) ^ 2 + (w_scr 1) ^ 2 ≤ (4 * Ω_hi ^ 2 / γ_lo) * v 0 * v 1 ∧
    (∀ a : Fin 2, |w_scr a| ≤ (Ω_hi / Real.sqrt γ_lo) * (v 0 + v 1)) ∧
    (∀ a b : Fin 2, |H.γ_ch z a b| ≤ 2 * γ_hi) := by
  intro w_scr
  have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_pos hΩ_b.1
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_pos hΩ_b.2
  have hγ_w_le : ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * w_scr a * w_scr b ≤
      4 * (H.Ω_ch z) ^ 2 * v 0 * v 1 := by linarith
  have hw_sq_le : (w_scr 0) ^ 2 + (w_scr 1) ^ 2 ≤ (4 * Ω_hi ^ 2 / γ_lo) * v 0 * v 1 := by
    have hlo := (hγ_b w_scr).1
    have hΩ_sq : (H.Ω_ch z) ^ 2 ≤ Ω_hi ^ 2 := pow_le_pow_left₀ hΩ_pos.le hΩ_b.2 2
    have h1 : γ_lo * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) ≤ 4 * Ω_hi ^ 2 * v 0 * v 1 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΩ_sq (by norm_num : (0 : ℝ) ≤ 4))
        (mul_nonneg hv0_pos.le hv1_pos.le)
      linarith only [hlo, hγ_w_le, hm]
    rw [show (4 * Ω_hi ^ 2 / γ_lo) * v 0 * v 1 = (4 * Ω_hi ^ 2 * v 0 * v 1) / γ_lo by ring,
      le_div_iff₀ hγ_lo_pos]
    linarith only [h1]
  have hw_abs_le : ∀ a : Fin 2, |w_scr a| ≤ (Ω_hi / Real.sqrt γ_lo) * (v 0 + v 1) := by
    intro a
    have ha_sq : (w_scr a) ^ 2 ≤ (w_scr 0) ^ 2 + (w_scr 1) ^ 2 := by
      fin_cases a <;> [exact le_add_of_nonneg_right (sq_nonneg _);
        exact le_add_of_nonneg_left (sq_nonneg _)]
    have ham : 4 * v 0 * v 1 ≤ (v 0 + v 1) ^ 2 := by nlinarith only [sq_nonneg (v 0 - v 1)]
    refine abs_le_of_sq_le4 (by positivity) ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hγ_lo_pos.le]
    calc (w_scr a) ^ 2 ≤ (4 * Ω_hi ^ 2 / γ_lo) * v 0 * v 1 := ha_sq.trans hw_sq_le
      _ = (Ω_hi ^ 2 / γ_lo) * (4 * v 0 * v 1) := by ring
      _ ≤ (Ω_hi ^ 2 / γ_lo) * (v 0 + v 1) ^ 2 :=
          mul_le_mul_of_nonneg_left ham (div_nonneg (sq_nonneg _) hγ_lo_pos.le)
  have hγ_entry_le : ∀ a b : Fin 2, |H.γ_ch z a b| ≤ 2 * γ_hi := by
    intro a b
    have he0 := (hγ_b ![1, 0]).2
    have he1 := (hγ_b ![0, 1]).2
    have he11 := (hγ_b ![1, 1]).2
    have he1m := (hγ_b ![1, -1]).2
    have hsym10 : H.γ_ch z 1 0 = H.γ_ch z 0 1 := by
      simpa using congrArg (fun M => M 0 1) (H.hγ_symm z hz_t)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he0 he1 he11 he1m
    rw [hsym10] at he11 he1m
    have h00_nn := (hγ_b ![1, 0]).1
    have h11_nn := (hγ_b ![0, 1]).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h00_nn h11_nn
    fin_cases a <;> fin_cases b <;> dsimp <;> rw [abs_le] <;>
      exact ⟨by linarith [hγ_lo_pos], by linarith [hγ_lo_pos]⟩
  exact ⟨hw_sq_le, hw_abs_le, hγ_entry_le⟩

private lemma pderiv0_bbar_doubleNull_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hg_symm : ∀ q μ ν, g_chart q μ ν = g_chart q ν μ)
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    {y : Vec4} (hyU : y ∈ U_sub)
    (hz1 : (Φ y) 1 ∈ Set.Ioo (-H.V_0) 0)
    (hΩ_b : Ω_lo ≤ H.Ω_ch (Φ y) ∧ H.Ω_ch (Φ y) ≤ Ω_hi)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2))
    (hdb_b : (∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) (Φ y)| +
        |pderiv4 2 (fun w => H.b_shift w a) (Φ y)| +
        |pderiv4 3 (fun w => H.b_shift w a) (Φ y)|)) ≤ C_K)
    (hd1_b : |pderiv4 1 H.Ω_ch (Φ y)| +
        screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (Φ y)) ≤ C_K * H.M_V (Φ y 1)) :
    let bbar_fn : Vec4 → ℝ := fun q => 2 * (H.Ω_ch (Φ q)) ^ 2 * pderiv4 0 (fun w => Φ w 0) q
    |pderiv4 0 bbar_fn y| / bbar_fn y ≤
      doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo * H.M_V (Φ y 1) * pderiv4 0 (fun w => Φ w 1) y +
        doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo *
          (pderiv4 0 (fun w => Φ w 0) y + pderiv4 0 (fun w => Φ w 1) y) +
        5 * chartMetricDerivSum4 g_chart y := by
  intro bbar_fn
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let G_DN : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
    oneSidedDoubleNullMetricMat4 (H.Ω_ch q) (H.γ_ch q) (H.b_shift q)
  have hz_t : Φ y ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
  let v : Fin 4 → ℝ := fun β => pderiv4 0 (fun w => Φ w β) y
  let w_scr : Fin 2 → ℝ := fun a => v (if a = 0 then 2 else 3) - H.b_shift (Φ y) a * v 0
  have hv0_pos : 0 < v 0 := (hpos_time y hyU).1
  have hv1_pos : 0 < v 1 := (hpos_time y hyU).2
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hΩ_pos : 0 < H.Ω_ch (Φ y) := lt_of_lt_of_le hΩ_lo_pos hΩ_b.1
  have hbbar_pos : 0 < bbar_fn y :=
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hΩ_pos)) hv0_pos
  have hg00_lt : g_chart y 0 0 < 0 := by
    have h0 := (abs_le.mp (hM_near 0 0 y hyU)).2
    have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    linarith
  have hg00_eq : g_chart y 0 0 =
      -4 * (H.Ω_ch (Φ y)) ^ 2 * v 0 * v 1 +
        ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_scr a * w_scr b := by
    rw [hpull_metric y hyU 0 0]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, oneSidedDoubleNullMetricMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue, one_ne_zero]
    dsimp only [v, w_scr]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    ring
  obtain ⟨hw_sq_le, hw_abs_le, hγ_entry_le⟩ :=
    doubleNull_causal_screen_bounds4 H hz_t hΩ_lo_pos hΩ_b hγ_lo_pos hγ_b hv0_pos hv1_pos
      (hg00_eq ▸ hg00_lt)
  let w_V : Fin 4 → ℝ := fun ν => pderiv4 1 (fun q => Φ_inv q ν) (Φ y)
  have hw_V_push : ∀ γ : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν) = if γ = 1 then 1 else 0 :=
    fun γ => pderiv4_comp_inv_eq_delta4 hU_open hΦ_open (hΦ_smooth.of_le hle1)
      (hΦ_inv_smooth.of_le hle1) (fun q hq => ⟨q, hq, rfl⟩) hΦ_left hyU γ 1
  have hw_V_null : ∑ a : Fin 4, ∑ b : Fin 4, g_chart y a b * w_V a * w_V b = 0 := by
    simp_rw [hpull_metric y hyU]
    have hrew : (∑ a : Fin 4, ∑ b : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun q => Φ q α) y * G_DN (Φ y) α β * pderiv4 b (fun q => Φ q β) y) *
        w_V a * w_V b) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ a : Fin 4, pderiv4 a (fun q => Φ q α) y * w_V a) * G_DN (Φ y) α β *
        (∑ b : Fin 4, pderiv4 b (fun q => Φ q β) y * w_V b) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, hw_V_push, G_DN, oneSidedDoubleNullMetricMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, Fin.isValue, one_ne_zero]
    ring
  have hw_V_row0 : ∑ b : Fin 4, g_chart y 0 b * w_V b = -bbar_fn y := by
    simp_rw [hpull_metric y hyU]
    have hrew : (∑ b : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 0 (fun q => Φ q α) y * G_DN (Φ y) α β * pderiv4 b (fun q => Φ q β) y) * w_V b) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        v α * G_DN (Φ y) α β * (∑ b : Fin 4, pderiv4 b (fun q => Φ q β) y * w_V b) := by
      simp only [Fin.sum_univ_four, v]; ring
    rw [hrew]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, hw_V_push, G_DN, oneSidedDoubleNullMetricMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, Fin.isValue, one_ne_zero]
    dsimp only [bbar_fn, v]
    ring
  have hw_V_norm : ∀ ν : Fin 4, |w_V ν| ≤ 3 * bbar_fn y := by
    intro ν
    have hsq_all := null_vec_norm_le4 (fun a b => hM_near a b y hyU) hw_V_null
    rw [hw_V_row0, neg_sq] at hsq_all
    have hν_sq : (w_V ν) ^ 2 ≤ (3 * bbar_fn y) ^ 2 := by
      have h1 : (w_V ν) ^ 2 ≤ ∑ a : Fin 4, (w_V a) ^ 2 :=
        Finset.single_le_sum (f := fun a : Fin 4 => (w_V a) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
      nlinarith only [h1, hsq_all]
    exact abs_le_of_sq_le4 (mul_nonneg (by norm_num) hbbar_pos.le) hν_sq
  have hG_DN_symm : ∀ q ∈ H.c_ch.target, (G_DN q).IsSymm := fun q hq =>
    oneSidedDoubleNullMetricMat4_isSymm (H.Ω_ch q) (H.hγ_symm q hq) (H.b_shift q)
  have hkosz_V := koszul_pullback_identity4 (G := G_DN) hU_open H.c_ch.open_target
    (hΦ_smooth.of_le hle2) (fun q hq => hΦ_targ ⟨q, hq, rfl⟩)
    (oneSidedDoubleNullMetricMat4_contDiffOn_c1 H) hG_DN_symm
    (fun q hq a b => hpull_metric q hq a b) hyU (basisVec4 0) w_V
  have hu_ch_pt : ∀ α : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) = v α := fun α => by
    simp [ basisVec4_zero_apply, v]
  have hdbbar_eq : -2 * pderiv4 0 bbar_fn y =
      (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y)) +
      (∑ ν : Fin 4, w_V ν *
        (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)) := by
    have hΩ_at : DifferentiableAt ℝ H.Ω_ch (Φ y) :=
      ((H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ y := hΦ_smooth.contDiffAt (hU_open.mem_nhds hyU)
    have hΦ0_c2 : ContDiffAt ℝ 2 (fun r => Φ r 0) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff (n := 2)).contDiffAt.comp y (hΦ_at.of_le hle2)
    have hΦ0_d : DifferentiableAt ℝ (fun q => pderiv4 0 (fun r => Φ r 0) q) y :=
      (contDiffAt_pderiv4 (n := 1) 0 hΦ0_c2 (by norm_num)).differentiableAt one_ne_zero
    have hΦ_d : DifferentiableAt ℝ Φ y := (hΦ_at.of_le hle1).differentiableAt one_ne_zero
    have hΩΦ_d : DifferentiableAt ℝ (fun q => H.Ω_ch (Φ q)) y := hΩ_at.comp y hΦ_d
    have hΩΦ_p0 : pderiv4 0 (fun q => H.Ω_ch (Φ q)) y =
        ∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y) := by
      change fderiv ℝ (H.Ω_ch ∘ Φ) y (basisVec4 0) = _
      rw [fderiv_comp y hΩ_at hΦ_d, ContinuousLinearMap.comp_apply]
      have hdec : fderiv ℝ Φ y (basisVec4 0) = ∑ α : Fin 4, (v α) • basisVec4 α := by
        conv_lhs => rw [vec4_eq_sum_basisVec4 (fderiv ℝ Φ y (basisVec4 0))]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hp := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp y hΦ_d.hasFDerivAt).fderiv
        have hpr : (fderiv ℝ Φ y (basisVec4 0)) α = v α := by
          change (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ y (basisVec4 0)) = _
          rw [← ContinuousLinearMap.comp_apply, ← hp]; rfl
        rw [hpr]
      rw [hdec, map_sum]; refine Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]; rfl
    have hdbbar_val : pderiv4 0 bbar_fn y =
        4 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 0 +
          2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 0) q) y := by
      have heq : bbar_fn = fun q => ((2 * H.Ω_ch (Φ q)) * H.Ω_ch (Φ q)) *
          pderiv4 0 (fun r => Φ r 0) q := by ext q; dsimp [bbar_fn]; ring
      rw [heq, pderiv4_mul' ((hΩΦ_d.const_mul 2).fun_mul hΩΦ_d) hΦ0_d 0,
          pderiv4_mul' (hΩΦ_d.const_mul 2) hΩΦ_d 0]
      have h2 : pderiv4 0 (fun q => 2 * H.Ω_ch (Φ q)) y = 2 * pderiv4 0 (fun q => H.Ω_ch (Φ q)) y := by
        unfold pderiv4; rw [(hΩΦ_d.hasFDerivAt.const_mul (2 : ℝ)).fderiv]; simp
      rw [h2, hΩΦ_p0]; dsimp [v]; ring
    have hG_col1 : ∀ α : Fin 4,
        pderiv4 α (fun q => G_DN q 1 0) (Φ y) = -4 * H.Ω_ch (Φ y) * pderiv4 α H.Ω_ch (Φ y) ∧
        pderiv4 α (fun q => G_DN q 0 1) (Φ y) = -4 * H.Ω_ch (Φ y) * pderiv4 α H.Ω_ch (Φ y) ∧
        (∀ β : Fin 4, β ≠ 0 → pderiv4 α (fun q => G_DN q 1 β) (Φ y) = 0) ∧
        (∀ β : Fin 4, β ≠ 0 → pderiv4 α (fun q => G_DN q β 1) (Φ y) = 0) := by
      intro α
      have hdΩ2 : pderiv4 α (fun q => -2 * (H.Ω_ch q) ^ 2) (Φ y) =
          -4 * H.Ω_ch (Φ y) * pderiv4 α H.Ω_ch (Φ y) := by
        have heq : (fun q => -2 * (H.Ω_ch q) ^ 2) = fun q => (-2 * H.Ω_ch q) * H.Ω_ch q := by ext q; ring
        rw [heq, pderiv4_mul' (hΩ_at.const_mul (-2)) hΩ_at α]
        unfold pderiv4; rw [(hΩ_at.hasFDerivAt.const_mul (-2 : ℝ)).fderiv]; simp; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · have heq : (fun q => G_DN q 1 0) = fun q => -2 * (H.Ω_ch q) ^ 2 := by
          ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
        rw [heq, hdΩ2]
      · have heq : (fun q => G_DN q 0 1) = fun q => -2 * (H.Ω_ch q) ^ 2 := by
          ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
        rw [heq, hdΩ2]
      · intro β hβ
        have heq : (fun q => G_DN q 1 β) = fun _ => (0 : ℝ) := by
          fin_cases β
          · exact (hβ rfl).elim
          all_goals ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
        rw [heq]; unfold pderiv4; simp
      · intro β hβ
        have heq : (fun q => G_DN q β 1) = fun _ => (0 : ℝ) := by
          fin_cases β
          · exact (hβ rfl).elim
          all_goals ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
        rw [heq]; unfold pderiv4; simp
    have hG_entry1 : G_DN (Φ y) 0 1 = -2 * (H.Ω_ch (Φ y)) ^ 2 ∧ G_DN (Φ y) 1 1 = 0 ∧
        G_DN (Φ y) 2 1 = 0 ∧ G_DN (Φ y) 3 1 = 0 := by
      simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
    have hlhs1 : 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
          G_DN (Φ y) α γ * (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν)) =
        -4 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 0) q) y := by
      simp_rw [hw_V_push]
      simp [Fin.sum_univ_four, basisVec4_zero_apply, hG_entry1.1, hG_entry1.2.1, hG_entry1.2.2.1,
        hG_entry1.2.2.2]; ring
    have hlhs2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) * v β *
          (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν) *
          (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
            pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
        -8 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 0 -
          (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y)) := by
      simp_rw [hu_ch_pt, hw_V_push]
      have hstep : ∀ α β : Fin 4,
          (∑ γ : Fin 4, v α * v β * (if γ = 1 then 1 else 0) *
            (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
              pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
          v α * v β * (pderiv4 α (fun q => G_DN q 1 β) (Φ y) + pderiv4 β (fun q => G_DN q α 1) (Φ y)) -
            v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y) := by
        intro α β; simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq, Fin.isValue]; ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      congr 1
      simp only [Fin.sum_univ_four,
        (hG_col1 _).1, (hG_col1 _).2.1,
        (hG_col1 _).2.2.1 1 (by decide), (hG_col1 _).2.2.1 2 (by decide), (hG_col1 _).2.2.1 3 (by decide),
        (hG_col1 _).2.2.2 2 (by decide), (hG_col1 _).2.2.2 3 (by decide)]
      ring
    have hrhs_V : (∑ μ : Fin 4, ∑ ν : Fin 4,
        basisVec4 0 μ * w_V ν *
          (pderiv4 μ (fun q => g_chart q 0 ν) y + pderiv4 0 (fun q => g_chart q μ ν) y -
            pderiv4 ν (fun q => g_chart q μ 0) y)) =
        ∑ ν : Fin 4, w_V ν *
          (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y) := by
      have hsym0 : ∀ ν : Fin 4, (fun q => g_chart q ν 0) = (fun q => g_chart q 0 ν) :=
        fun ν => funext fun q => hg_symm q ν 0
      simp [Fin.sum_univ_four, basisVec4_zero_apply, hsym0]; ring
    have hk : 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
          G_DN (Φ y) α γ * (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν)) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) * v β *
          (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν) *
          (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
            pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        basisVec4 0 μ * w_V ν *
          (pderiv4 μ (fun q => g_chart q 0 ν) y + pderiv4 0 (fun q => g_chart q μ ν) y -
            pderiv4 ν (fun q => g_chart q μ 0) y) := hkosz_V
    rw [hlhs1, hlhs2, hrhs_V] at hk
    rw [hdbbar_val]
    have hcomb : -2 * (4 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 0 +
        2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 0) q) y) =
      -4 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 0) q) y +
        (-8 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 0) := by ring
    linarith only [hk, hcomb]
  let C_ray1 := doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo
  let G_dg := chartMetricDerivSum4 g_chart
  obtain ⟨_, hsqrt_inv, hC1_ge, hC2_ge, _, _⟩ :=
    doubleNullRayConst4_bounds hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
  have hquadV := pderiv_V_doubleNull_quad4 H.c_ch.open_target
    (H.hΩ_smooth.of_le hle1) (fun a b => (H.hγ_smooth a b).of_le hle1)
    (fun a => (H.hb_smooth a).of_le hle1) H.hγ_symm hz_t v
  have hdg_V : |∑ ν : Fin 4, w_V ν *
      (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)| ≤
      10 * bbar_fn y * G_dg y := by
    obtain ⟨hs1, hs2⟩ := chartMetricDerivSum4_row0_bounds g_chart y
    calc
      |∑ ν : Fin 4, w_V ν *
          (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)|
        ≤ ∑ ν : Fin 4, |w_V ν| *
            (2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| + |pderiv4 ν (fun q => g_chart q 0 0) y|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := abs_sub (2 * pderiv4 0 (fun q => g_chart q 0 ν) y)
            (pderiv4 ν (fun q => g_chart q 0 0) y)
          have h2 : |2 * pderiv4 0 (fun q => g_chart q 0 ν) y| =
              2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| := by rw [abs_mul, abs_of_pos zero_lt_two]
          linarith only [h1, h2]
      _ ≤ ∑ ν : Fin 4, (3 * bbar_fn y) *
            (2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| + |pderiv4 ν (fun q => g_chart q 0 0) y|) :=
          Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_right (hw_V_norm ν) (by positivity)
      _ = 3 * bbar_fn y * (2 * (∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q 0 ν) y|) +
            (∑ ν : Fin 4, |pderiv4 ν (fun q => g_chart q 0 0) y|)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * bbar_fn y * (2 * G_dg y + G_dg y) :=
          mul_le_mul_of_nonneg_left (by linarith only [hs1, hs2]) (by positivity)
      _ ≤ 10 * bbar_fn y * G_dg y := by
          have : 0 ≤ bbar_fn y * G_dg y := mul_nonneg hbbar_pos.le (chartMetricDerivSum4_nonneg g_chart y)
          linarith only [this]
  have hquadV_abs : |∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y)| ≤
      2 * bbar_fn y * (C_ray1 * H.M_V (Φ y 1) * v 1 + C_ray1 * (v 0 + v 1)) := by
    change (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y)) =
      -8 * H.Ω_ch (Φ y) * pderiv4 1 H.Ω_ch (Φ y) * v 0 * v 1 +
      (∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) * w_scr a * w_scr b) -
      2 * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
        H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b) at hquadV
    rw [hquadV]
    have hdΩ1 : |pderiv4 1 H.Ω_ch (Φ y)| ≤ C_K * H.M_V (Φ y 1) := by
      have hnn : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (Φ y)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith only [hd1_b, hnn]
    have hdγ1 : ∀ a b : Fin 2, |pderiv4 1 (fun q => H.γ_ch q a b) (Φ y)| ≤ C_K * H.M_V (Φ y 1) := by
      intro a b
      have hle : |pderiv4 1 (fun q => H.γ_ch q a b) (Φ y)| ≤
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (Φ y)) := by
        dsimp [screenMatAbsSum2, pderivScreenMat4]
        exact (Finset.single_le_sum
          (f := fun c : Fin 2 => |pderiv4 1 (fun q => H.γ_ch q a c) (Φ y)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
          (Finset.single_le_sum
            (f := fun r : Fin 2 => ∑ c : Fin 2, |pderiv4 1 (fun q => H.γ_ch q r c) (Φ y)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
      have hnn := abs_nonneg (pderiv4 1 H.Ω_ch (Φ y))
      linarith only [hd1_b, hle, hnn]
    have hdb1 : ∀ a : Fin 2, |pderiv4 1 (fun q => H.b_shift q a) (Φ y)| ≤ C_K := by
      intro a
      have h := hdb_b
      simp only [Fin.sum_univ_two] at h
      have a20 := abs_nonneg (pderiv4 2 (fun w => H.b_shift w 0) (Φ y))
      have a30 := abs_nonneg (pderiv4 3 (fun w => H.b_shift w 0) (Φ y))
      have a10 := abs_nonneg (pderiv4 1 (fun w => H.b_shift w 0) (Φ y))
      have a21 := abs_nonneg (pderiv4 2 (fun w => H.b_shift w 1) (Φ y))
      have a31 := abs_nonneg (pderiv4 3 (fun w => H.b_shift w 1) (Φ y))
      have a11 := abs_nonneg (pderiv4 1 (fun w => H.b_shift w 1) (Φ y))
      fin_cases a
      · change |pderiv4 1 (fun w => H.b_shift w 0) (Φ y)| ≤ C_K
        linarith only [h, a20, a30, a11, a21, a31]
      · change |pderiv4 1 (fun w => H.b_shift w 1) (Φ y)| ≤ C_K
        linarith only [h, a10, a20, a30, a21, a31]
    have hbbar_eq : bbar_fn y = 2 * (H.Ω_ch (Φ y)) ^ 2 * v 0 := rfl
    have hMV_pos : 0 < H.M_V (Φ y 1) := lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one (Φ y 1) hz1)
    have hΩ_ge1 : (1 : ℝ) ≤ H.Ω_ch (Φ y) * Ω_lo⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hΩ_lo_pos]; exact hΩ_b.1
    have hΩ_sq_ge : (1 : ℝ) ≤ (H.Ω_ch (Φ y)) ^ 2 * (Ω_lo⁻¹) ^ 2 := by
      rw [← mul_pow]; exact one_le_pow₀ hΩ_ge1
    have hT1 : |-8 * H.Ω_ch (Φ y) * pderiv4 1 H.Ω_ch (Φ y) * v 0 * v 1| ≤
        2 * bbar_fn y * (2 * C_K * Ω_lo⁻¹ * H.M_V (Φ y 1) * v 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      simp only [show |(-8 : ℝ)| = 8 by norm_num, abs_of_pos hΩ_pos, abs_of_pos hv0_pos,
        abs_of_pos hv1_pos, hbbar_eq]
      have h1 : |pderiv4 1 H.Ω_ch (Φ y)| ≤ C_K * H.M_V (Φ y 1) * (H.Ω_ch (Φ y) * Ω_lo⁻¹) :=
        calc |pderiv4 1 H.Ω_ch (Φ y)| ≤ C_K * H.M_V (Φ y 1) * 1 := by linarith only [hdΩ1]
          _ ≤ C_K * H.M_V (Φ y 1) * (H.Ω_ch (Φ y) * Ω_lo⁻¹) :=
              mul_le_mul_of_nonneg_left hΩ_ge1 (mul_nonneg hC_K_nn hMV_pos.le)
      calc 8 * H.Ω_ch (Φ y) * |pderiv4 1 H.Ω_ch (Φ y)| * v 0 * v 1
          ≤ 8 * H.Ω_ch (Φ y) * (C_K * H.M_V (Φ y 1) * (H.Ω_ch (Φ y) * Ω_lo⁻¹)) * v 0 * v 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (by positivity)) hv0_pos.le) hv1_pos.le
        _ = 2 * (2 * (H.Ω_ch (Φ y)) ^ 2 * v 0) * (2 * C_K * Ω_lo⁻¹ * H.M_V (Φ y 1) * v 1) := by ring
    have hT2 : |∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) *
        w_scr a * w_scr b| ≤
        2 * bbar_fn y * (4 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 1) := by
      have hcs_w : (|w_scr 0| + |w_scr 1|) ^ 2 ≤ 2 * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) := by
        nlinarith only [sq_nonneg (|w_scr 0| - |w_scr 1|), sq_abs (w_scr 0), sq_abs (w_scr 1)]
      have h1 : |∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) *
          w_scr a * w_scr b| ≤ 2 * C_K * H.M_V (Φ y 1) * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) := by
        calc |∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) * w_scr a * w_scr b|
            ≤ ∑ a : Fin 2, ∑ b : Fin 2, |pderiv4 1 (fun q => H.γ_ch q a b) (Φ y)| * |w_scr a| * |w_scr b| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              rw [abs_mul, abs_mul]
          _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, (C_K * H.M_V (Φ y 1)) * |w_scr a| * |w_scr b| :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdγ1 a b) (abs_nonneg _))
                  (abs_nonneg _)
          _ = C_K * H.M_V (Φ y 1) * (|w_scr 0| + |w_scr 1|) ^ 2 := by
              simp [Fin.sum_univ_two]; ring
          _ ≤ 2 * C_K * H.M_V (Φ y 1) * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) := by
              have hm := mul_le_mul_of_nonneg_left hcs_w (mul_nonneg hC_K_nn hMV_pos.le)
              linarith only [hm]
      have h2 : 2 * C_K * H.M_V (Φ y 1) * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) ≤
          8 * C_K * Ω_hi ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 0 * v 1 := by
        have hm := mul_le_mul_of_nonneg_left hw_sq_le (by positivity : 0 ≤ 2 * C_K * H.M_V (Φ y 1))
        calc 2 * C_K * H.M_V (Φ y 1) * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2)
            ≤ 2 * C_K * H.M_V (Φ y 1) * ((4 * Ω_hi ^ 2 / γ_lo) * v 0 * v 1) := hm
          _ = 8 * C_K * Ω_hi ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 0 * v 1 := by
              rw [div_eq_mul_inv]; ring
      rw [hbbar_eq]
      calc |∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) * w_scr a * w_scr b|
          ≤ 8 * C_K * Ω_hi ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 0 * v 1 * 1 := by linarith only [h1, h2]
        _ ≤ 8 * C_K * Ω_hi ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 0 * v 1 *
              ((H.Ω_ch (Φ y)) ^ 2 * (Ω_lo⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left hΩ_sq_ge (by positivity)
        _ = 2 * (2 * (H.Ω_ch (Φ y)) ^ 2 * v 0) *
              (2 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 1) := by ring
        _ ≤ 2 * (2 * (H.Ω_ch (Φ y)) ^ 2 * v 0) *
              (4 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 1) := by
            have hnn : 0 ≤ 2 * (2 * (H.Ω_ch (Φ y)) ^ 2 * v 0) *
                (2 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 1) := by positivity
            linarith only [hnn]
    have hT3 : |2 * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
        H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)| ≤
        2 * bbar_fn y * (16 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹) * (v 0 + v 1)) := by
      have hsum_in : |∑ a : Fin 2, ∑ b : Fin 2,
          H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b| ≤
          8 * γ_hi * C_K * Ω_hi * (1 + γ_lo⁻¹) * (v 0 + v 1) := by
        calc |∑ a : Fin 2, ∑ b : Fin 2,
            H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b|
            ≤ ∑ a : Fin 2, ∑ b : Fin 2,
                |H.γ_ch (Φ y) a b| * |pderiv4 1 (fun q => H.b_shift q a) (Φ y)| * |w_scr b| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              rw [abs_mul, abs_mul]
          _ ≤ ∑ _a : Fin 2, ∑ _b : Fin 2,
                (2 * γ_hi) * C_K * (Ω_hi * (1 + γ_lo⁻¹) * (v 0 + v 1)) := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              have hw_b : |w_scr b| ≤ Ω_hi * (1 + γ_lo⁻¹) * (v 0 + v 1) := by
                calc |w_scr b| ≤ (Ω_hi * (Real.sqrt γ_lo)⁻¹) * (v 0 + v 1) := by
                      simpa [div_eq_mul_inv] using hw_abs_le b
                  _ ≤ (Ω_hi * (1 + γ_lo⁻¹)) * (v 0 + v 1) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hsqrt_inv (lt_of_lt_of_le hΩ_lo_pos hΩ_lh).le)
                        (by positivity)
              exact mul_le_mul (mul_le_mul (hγ_entry_le a b) (hdb1 a) (abs_nonneg _)
                (by positivity)) hw_b (abs_nonneg _) (by positivity)
          _ = 8 * γ_hi * C_K * Ω_hi * (1 + γ_lo⁻¹) * (v 0 + v 1) := by
              simp; ring
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hv0_pos, hbbar_eq]
      calc 2 * v 0 * |∑ a : Fin 2, ∑ b : Fin 2,
            H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b|
          ≤ 2 * v 0 * (8 * γ_hi * C_K * Ω_hi * (1 + γ_lo⁻¹) * (v 0 + v 1)) * 1 := by
            have hm := mul_le_mul_of_nonneg_left hsum_in (by positivity : 0 ≤ 2 * v 0)
            linarith only [hm]
        _ ≤ 2 * v 0 * (8 * γ_hi * C_K * Ω_hi * (1 + γ_lo⁻¹) * (v 0 + v 1)) *
              ((H.Ω_ch (Φ y)) ^ 2 * (Ω_lo⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left hΩ_sq_ge (by positivity)
        _ = 2 * (2 * (H.Ω_ch (Φ y)) ^ 2 * v 0) *
              (4 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹) * (v 0 + v 1)) := by ring
        _ ≤ 2 * (2 * (H.Ω_ch (Φ y)) ^ 2 * v 0) *
              (16 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹) * (v 0 + v 1)) := by
            have hnn : 0 ≤ 2 * (2 * (H.Ω_ch (Φ y)) ^ 2 * v 0) *
                (4 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹) * (v 0 + v 1)) := by
              positivity
            linarith only [hnn]
    have htri_all : |-8 * H.Ω_ch (Φ y) * pderiv4 1 H.Ω_ch (Φ y) * v 0 * v 1 +
        (∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) * w_scr a * w_scr b) -
        2 * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
          H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)| ≤
        |-8 * H.Ω_ch (Φ y) * pderiv4 1 H.Ω_ch (Φ y) * v 0 * v 1| +
        |∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) * w_scr a * w_scr b| +
        |2 * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
          H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hmul1 : 2 * bbar_fn y *
        ((2 * C_K * Ω_lo⁻¹ + 4 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹) * (H.M_V (Φ y 1) * v 1)) ≤
        2 * bbar_fn y * (C_ray1 * (H.M_V (Φ y 1) * v 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hC1_ge (mul_nonneg hMV_pos.le hv1_pos.le))
        (by positivity)
    have hmul2 : 2 * bbar_fn y *
        ((16 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹)) * (v 0 + v 1)) ≤
        2 * bbar_fn y * (C_ray1 * (v 0 + v 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hC2_ge (add_nonneg hv0_pos.le hv1_pos.le))
        (by positivity)
    have heq1 : 2 * bbar_fn y * (2 * C_K * Ω_lo⁻¹ * H.M_V (Φ y 1) * v 1) +
        2 * bbar_fn y * (4 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * H.M_V (Φ y 1) * v 1) =
      2 * bbar_fn y * ((2 * C_K * Ω_lo⁻¹ + 4 * C_K * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹) *
        (H.M_V (Φ y 1) * v 1)) := by ring
    have heq2 : 2 * bbar_fn y * (C_ray1 * (H.M_V (Φ y 1) * v 1)) =
      2 * bbar_fn y * (C_ray1 * H.M_V (Φ y 1) * v 1) := by ring
    have heq3 : 2 * bbar_fn y * (16 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹) * (v 0 + v 1)) =
      2 * bbar_fn y * ((16 * γ_hi * C_K * Ω_hi * (Ω_lo⁻¹) ^ 2 * (1 + γ_lo⁻¹)) * (v 0 + v 1)) := by ring
    have heq4 : 2 * bbar_fn y * (C_ray1 * H.M_V (Φ y 1) * v 1) + 2 * bbar_fn y * (C_ray1 * (v 0 + v 1)) =
      2 * bbar_fn y * (C_ray1 * H.M_V (Φ y 1) * v 1 + C_ray1 * (v 0 + v 1)) := by ring
    linarith only [htri_all, hT1, hT2, hT3, hmul1, hmul2, heq1, heq2, heq3, heq4]
  have habs_2 : 2 * |pderiv4 0 bbar_fn y| ≤
      2 * bbar_fn y * (C_ray1 * H.M_V (Φ y 1) * v 1 + C_ray1 * (v 0 + v 1) + 5 * G_dg y) := by
    have h1 : |-2 * pderiv4 0 bbar_fn y| = 2 * |pderiv4 0 bbar_fn y| := by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    rw [← h1, hdbbar_eq]
    have htri := abs_add_le
      (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y))
      (∑ ν : Fin 4, w_V ν *
        (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y))
    have heq_r : 2 * bbar_fn y * (C_ray1 * H.M_V (Φ y 1) * v 1 + C_ray1 * (v 0 + v 1)) +
        10 * bbar_fn y * G_dg y =
      2 * bbar_fn y * (C_ray1 * H.M_V (Φ y 1) * v 1 + C_ray1 * (v 0 + v 1) + 5 * G_dg y) := by ring
    linarith only [htri, hquadV_abs, hdg_V, heq_r]
  rw [div_le_iff₀ hbbar_pos]
  linarith only [habs_2]


private lemma doubleNull_P_quad_abs_le4
    {Ω_val Ω_lo Ω_hi γ_lo γ_hi C_K v0 v1 dP_Ω : ℝ}
    {w_scr : Fin 2 → ℝ} {γ_val dP_γ : Fin 2 → Fin 2 → ℝ}
    {db1 db2 db3 : Fin 2 → ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hv0_pos : 0 < v0) (hv1_pos : 0 < v1)
    (hΩ_b : Ω_lo ≤ Ω_val ∧ Ω_val ≤ Ω_hi)
    (hw_sq_le : (w_scr 0) ^ 2 + (w_scr 1) ^ 2 ≤ (4 * Ω_hi ^ 2 / γ_lo) * v0 * v1)
    (hw_abs_le : ∀ a : Fin 2, |w_scr a| ≤ (Ω_hi / Real.sqrt γ_lo) * (v0 + v1))
    (hγ_entry_le : ∀ a b : Fin 2, |γ_val a b| ≤ 2 * γ_hi)
    (hdP_Ω : |dP_Ω| ≤ (1 + C_K) ^ 2)
    (hdP_γ : ∀ a b : Fin 2, |dP_γ a b| ≤ (1 + C_K) ^ 2)
    (hdb_123 : ∀ b : Fin 2, |db1 b| ≤ C_K ∧ |db2 b| ≤ C_K ∧ |db3 b| ≤ C_K) :
    |-8 * Ω_val * dP_Ω * v0 * v1 +
      (∑ a : Fin 2, ∑ b : Fin 2, dP_γ a b * w_scr a * w_scr b) +
      2 * (∑ a : Fin 2, ∑ b : Fin 2, γ_val a b * w_scr a *
        (v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b))| ≤
      2 * (2 * Ω_val ^ 2 * v1) *
        (doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo * (v0 + v1)) := by
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hΩ_pos : 0 < Ω_val := lt_of_lt_of_le hΩ_lo_pos hΩ_b.1
  obtain ⟨_, hsqrt_inv, _, _, hcoef_le, hP12_coef⟩ :=
    doubleNullRayConst4_bounds hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
  have hΩ_ge1 : (1 : ℝ) ≤ Ω_val * Ω_lo⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hΩ_lo_pos]; exact hΩ_b.1
  have hΩ_sq_ge : (1 : ℝ) ≤ Ω_val ^ 2 * (Ω_lo⁻¹) ^ 2 := by
    rw [← mul_pow]; exact one_le_pow₀ hΩ_ge1
  have hP1 : |-8 * Ω_val * dP_Ω * v0 * v1| ≤
      2 * (2 * Ω_val ^ 2 * v1) * (2 * (1 + C_K) ^ 2 * Ω_lo⁻¹ * (v0 + v1)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    simp only [show |(-8 : ℝ)| = 8 by norm_num, abs_of_pos hΩ_pos, abs_of_pos hv0_pos,
      abs_of_pos hv1_pos]
    have h1 : |dP_Ω| ≤ (1 + C_K) ^ 2 * (Ω_val * Ω_lo⁻¹) :=
      calc |dP_Ω| ≤ (1 + C_K) ^ 2 * 1 := by linarith only [hdP_Ω]
        _ ≤ (1 + C_K) ^ 2 * (Ω_val * Ω_lo⁻¹) :=
            mul_le_mul_of_nonneg_left hΩ_ge1 (by positivity)
    calc 8 * Ω_val * |dP_Ω| * v0 * v1
        ≤ 8 * Ω_val * ((1 + C_K) ^ 2 * (Ω_val * Ω_lo⁻¹)) * v0 * v1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by positivity)) hv0_pos.le) hv1_pos.le
      _ = 2 * (2 * Ω_val ^ 2 * v1) * (2 * (1 + C_K) ^ 2 * Ω_lo⁻¹ * v0) := by ring
      _ ≤ 2 * (2 * Ω_val ^ 2 * v1) * (2 * (1 + C_K) ^ 2 * Ω_lo⁻¹ * (v0 + v1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv1_pos.le) (by positivity))
            (by positivity)
  have hP2 : |∑ a : Fin 2, ∑ b : Fin 2, dP_γ a b * w_scr a * w_scr b| ≤
      2 * (2 * Ω_val ^ 2 * v1) *
        (4 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * (v0 + v1)) := by
    have hcs_w : (|w_scr 0| + |w_scr 1|) ^ 2 ≤ 2 * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) := by
      nlinarith only [sq_nonneg (|w_scr 0| - |w_scr 1|), sq_abs (w_scr 0), sq_abs (w_scr 1)]
    have h1 : |∑ a : Fin 2, ∑ b : Fin 2, dP_γ a b * w_scr a * w_scr b| ≤
        2 * (1 + C_K) ^ 2 * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) := by
      calc |∑ a : Fin 2, ∑ b : Fin 2, dP_γ a b * w_scr a * w_scr b|
          ≤ ∑ a : Fin 2, ∑ b : Fin 2, |dP_γ a b| * |w_scr a| * |w_scr b| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul, abs_mul]
        _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ((1 + C_K) ^ 2) * |w_scr a| * |w_scr b| :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hdP_γ a b) (abs_nonneg _)) (abs_nonneg _)
        _ = (1 + C_K) ^ 2 * (|w_scr 0| + |w_scr 1|) ^ 2 := by simp [Fin.sum_univ_two]; ring
        _ ≤ 2 * (1 + C_K) ^ 2 * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) :=
            (mul_le_mul_of_nonneg_left hcs_w (by positivity)).trans_eq (by ring)
    have h2 : 2 * (1 + C_K) ^ 2 * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2) ≤
        8 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 := by
      calc 2 * (1 + C_K) ^ 2 * ((w_scr 0) ^ 2 + (w_scr 1) ^ 2)
          ≤ 2 * (1 + C_K) ^ 2 * ((4 * Ω_hi ^ 2 / γ_lo) * v0 * v1) :=
            mul_le_mul_of_nonneg_left hw_sq_le (by positivity)
        _ = 8 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 := by
            rw [div_eq_mul_inv]; ring
    calc |∑ a : Fin 2, ∑ b : Fin 2, dP_γ a b * w_scr a * w_scr b|
        ≤ 8 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 * 1 := by linarith only [h1, h2]
      _ ≤ 8 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 * (Ω_val ^ 2 * (Ω_lo⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hΩ_sq_ge (by positivity)
      _ = 2 * (2 * Ω_val ^ 2 * v1) *
            (2 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * v0) := by ring
      _ ≤ 2 * (2 * Ω_val ^ 2 * v1) *
            (4 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * (v0 + v1)) := by
          have hnn1 : 0 ≤ (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * v0 := by positivity
          have hnn2 : 0 ≤ (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * v1 := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith only [hnn1, hnn2]) (by positivity)
  have hP3 : |2 * (∑ a : Fin 2, ∑ b : Fin 2, γ_val a b * w_scr a *
      (v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b))| ≤
      2 * (2 * Ω_val ^ 2 * v1) *
        (32 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2 * (v0 + v1)) := by
    have hw_b : ∀ a : Fin 2, |w_scr a| ≤ Ω_hi * (1 + γ_lo⁻¹) * (v0 + v1) := fun a => by
      calc |w_scr a| ≤ (Ω_hi * (Real.sqrt γ_lo)⁻¹) * (v0 + v1) := by
            simpa [div_eq_mul_inv] using hw_abs_le a
        _ ≤ (Ω_hi * (1 + γ_lo⁻¹)) * (v0 + v1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_inv hΩ_hi_pos.le) (by positivity)
    have hw_prod : ∀ a c : Fin 2, |w_scr a| * |w_scr c| ≤ 4 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 := by
      intro a c
      calc |w_scr a| * |w_scr c|
          ≤ (w_scr 0) ^ 2 + (w_scr 1) ^ 2 := fin2_abs_mul_le_sq_add w_scr a c
        _ ≤ (4 * Ω_hi ^ 2 / γ_lo) * v0 * v1 := hw_sq_le
        _ = 4 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 := by rw [div_eq_mul_inv]
    have heach : ∀ a b : Fin 2,
        |γ_val a b * w_scr a * (v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b)| ≤
        (2 * γ_hi * C_K) * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) * (v0 + v1) * v1 := by
      intro a b
      rw [abs_mul, abs_mul]
      obtain ⟨h1b, h2b, h3b⟩ := hdb_123 b
      have htri : |v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b| ≤
          v1 * C_K + |w_scr 0| * C_K + |w_scr 1| * C_K := by
        have t := (abs_add_le (v1 * db1 b + w_scr 0 * db2 b) (w_scr 1 * db3 b)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hv1_pos] at t
        have m1 := mul_le_mul_of_nonneg_left h1b hv1_pos.le
        have m2 := mul_le_mul_of_nonneg_left h2b (abs_nonneg (w_scr 0))
        have m3 := mul_le_mul_of_nonneg_left h3b (abs_nonneg (w_scr 1))
        linarith only [t, m1, m2, m3]
      calc |γ_val a b| * |w_scr a| * |v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b|
          ≤ (2 * γ_hi) * |w_scr a| * (v1 * C_K + |w_scr 0| * C_K + |w_scr 1| * C_K) :=
            mul_le_mul (mul_le_mul (hγ_entry_le a b) le_rfl (abs_nonneg _) (by positivity))
              htri (abs_nonneg _) (by positivity)
        _ = (2 * γ_hi * C_K) * (|w_scr a| * v1 + |w_scr a| * |w_scr 0| + |w_scr a| * |w_scr 1|) := by
            ring
        _ ≤ (2 * γ_hi * C_K) *
              (Ω_hi * (1 + γ_lo⁻¹) * (v0 + v1) * v1 +
                4 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 +
                4 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have m0 := mul_le_mul_of_nonneg_right (hw_b a) hv1_pos.le
            have p0 := hw_prod a 0; have p1 := hw_prod a 1
            linarith only [m0, p0, p1]
        _ ≤ (2 * γ_hi * C_K) * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) * (v0 + v1) * v1 := by
            have hnn : 0 ≤ (2 * γ_hi * C_K) * (8 * Ω_hi ^ 2 * γ_lo⁻¹) * v1 * v1 := by positivity
            have hid : (2 * γ_hi * C_K) * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) *
                (v0 + v1) * v1 =
              (2 * γ_hi * C_K) *
                (Ω_hi * (1 + γ_lo⁻¹) * (v0 + v1) * v1 +
                  4 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1 +
                  4 * Ω_hi ^ 2 * γ_lo⁻¹ * v0 * v1) +
                (2 * γ_hi * C_K) * (8 * Ω_hi ^ 2 * γ_lo⁻¹) * v1 * v1 := by ring
            linarith only [hnn, hid]
    have hsum4 : |2 * (∑ a : Fin 2, ∑ b : Fin 2, γ_val a b * w_scr a *
        (v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b))| ≤
        16 * γ_hi * C_K * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) * (v0 + v1) * v1 := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      have hs : |∑ a : Fin 2, ∑ b : Fin 2, γ_val a b * w_scr a *
          (v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b)| ≤
          ∑ _a : Fin 2, ∑ _b : Fin 2,
            (2 * γ_hi * C_K) * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) * (v0 + v1) * v1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => heach a b)
      rw [Finset.sum_const, Finset.sum_const] at hs
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
      linarith only [hs]
    calc |2 * (∑ a : Fin 2, ∑ b : Fin 2, γ_val a b * w_scr a *
          (v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b))|
        ≤ 16 * γ_hi * C_K * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) * (v0 + v1) * v1 * 1 := by
          linarith only [hsum4]
      _ ≤ 16 * γ_hi * C_K * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) *
            (v0 + v1) * v1 * (Ω_val ^ 2 * (Ω_lo⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hΩ_sq_ge (by positivity)
      _ = 2 * (2 * Ω_val ^ 2 * v1) *
            ((4 * γ_hi * C_K * (Ω_hi * (1 + γ_lo⁻¹) + 8 * Ω_hi ^ 2 * γ_lo⁻¹) *
              (Ω_lo⁻¹) ^ 2) * (v0 + v1)) := by ring
      _ ≤ 2 * (2 * Ω_val ^ 2 * v1) *
            (32 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2 *
              (v0 + v1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoef_le (by positivity)) (by positivity)
  have htri_P := (abs_add_le
      (-8 * Ω_val * dP_Ω * v0 * v1 + (∑ a : Fin 2, ∑ b : Fin 2, dP_γ a b * w_scr a * w_scr b))
      (2 * (∑ a : Fin 2, ∑ b : Fin 2, γ_val a b * w_scr a *
        (v1 * db1 b + w_scr 0 * db2 b + w_scr 1 * db3 b)))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have hm12 : 2 * (2 * Ω_val ^ 2 * v1) *
      ((2 * (1 + C_K) ^ 2 * Ω_lo⁻¹ + 4 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹) *
        (v0 + v1)) ≤
      2 * (2 * Ω_val ^ 2 * v1) *
        (32 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2 * (v0 + v1)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hP12_coef (add_nonneg hv0_pos.le hv1_pos.le))
      (by positivity)
  have heq_sum : 2 * (2 * Ω_val ^ 2 * v1) * (2 * (1 + C_K) ^ 2 * Ω_lo⁻¹ * (v0 + v1)) +
      2 * (2 * Ω_val ^ 2 * v1) * (4 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹ * (v0 + v1)) =
    2 * (2 * Ω_val ^ 2 * v1) *
      ((2 * (1 + C_K) ^ 2 * Ω_lo⁻¹ + 4 * (1 + C_K) ^ 2 * Ω_hi ^ 2 * (Ω_lo⁻¹) ^ 2 * γ_lo⁻¹) *
        (v0 + v1)) := by ring
  have heq_tot : 2 * (2 * Ω_val ^ 2 * v1) *
      (32 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2 * (v0 + v1)) +
    2 * (2 * Ω_val ^ 2 * v1) *
      (32 * (1 + C_K) ^ 2 * (1 + Ω_hi + Ω_lo⁻¹) ^ 4 * (1 + γ_hi + γ_lo⁻¹) ^ 2 * (v0 + v1)) =
    2 * (2 * Ω_val ^ 2 * v1) *
      (doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo * (v0 + v1)) := by
    dsimp [doubleNullRayConst4]; ring
  linarith only [htri_P, hP1, hP2, hP3, hm12, heq_sum, heq_tot]

private lemma pderiv0_bt_koszul_identity4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hg_symm : ∀ q μ ν, g_chart q μ ν = g_chart q ν μ)
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {y : Vec4} (hyU : y ∈ U_sub)
    (bt_fn : Vec4 → ℝ) (hbt_def : bt_fn = fun q => 2 * (H.Ω_ch (Φ q)) ^ 2 * pderiv4 0 (fun w => Φ w 1) q)
    (v : Fin 4 → ℝ) (hv_def : v = fun β => pderiv4 0 (fun w => Φ w β) y)
    (w_scr : Fin 2 → ℝ) (hw_def : w_scr = fun a => v (if a = 0 then 2 else 3) - H.b_shift (Φ y) a * v 0)
    (dP : (Vec4 → ℝ) → ℝ)
    (hdP_def : dP = fun f =>
      pderiv4 0 f (Φ y) + H.b_shift (Φ y) 0 * pderiv4 2 f (Φ y) + H.b_shift (Φ y) 1 * pderiv4 3 f (Φ y)) :
    ∃ w_P : Fin 4 → ℝ,
      (∀ ν : Fin 4, |w_P ν| ≤ 3 * bt_fn y) ∧
      -2 * pderiv4 0 bt_fn y =
        (-8 * H.Ω_ch (Φ y) * dP H.Ω_ch * v 0 * v 1 +
          (∑ a : Fin 2, ∑ b : Fin 2, dP (fun q => H.γ_ch q a b) * w_scr a * w_scr b) +
          2 * (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_scr a *
            (v 1 * pderiv4 1 (fun q => H.b_shift q b) (Φ y) +
              w_scr 0 * pderiv4 2 (fun q => H.b_shift q b) (Φ y) +
              w_scr 1 * pderiv4 3 (fun q => H.b_shift q b) (Φ y)))) +
        (∑ ν : Fin 4, w_P ν *
          (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)) := by
  subst hbt_def hv_def hw_def hdP_def
  let bt_fn : Vec4 → ℝ := fun q => 2 * (H.Ω_ch (Φ q)) ^ 2 * pderiv4 0 (fun w => Φ w 1) q
  let v : Fin 4 → ℝ := fun β => pderiv4 0 (fun w => Φ w β) y
  let G_DN : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
    oneSidedDoubleNullMetricMat4 (H.Ω_ch q) (H.γ_ch q) (H.b_shift q)
  let P_vec : Vec4 → Fin 4 → ℝ := fun q => ![1, 0, H.b_shift q 0, H.b_shift q 1]
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hz_t : Φ y ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
  have hv1_pos : 0 < v 1 := (hpos_time y hyU).2
  have hΩ_pos : 0 < H.Ω_ch (Φ y) := H.Ω_ch_pos hz_t
  have hbt_pos : 0 < bt_fn y :=
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hΩ_pos)) hv1_pos
  let w_P : Fin 4 → ℝ := fun ν =>
    ∑ γ : Fin 4, pderiv4 γ (fun q => Φ_inv q ν) (Φ y) * P_vec (Φ y) γ
  have hw_P_push : ∀ α : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q α) y * w_P ν) = P_vec (Φ y) α := by
    intro α
    dsimp [w_P]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ γ : Fin 4,
        (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q α) y *
          (pderiv4 γ (fun q => Φ_inv q ν) (Φ y) * P_vec (Φ y) γ)) =
        (if α = γ then 1 else 0) * P_vec (Φ y) γ := by
      intro γ
      have h1 : (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q α) y *
          (pderiv4 γ (fun q => Φ_inv q ν) (Φ y) * P_vec (Φ y) γ)) =
          (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q α) y *
            pderiv4 γ (fun q => Φ_inv q ν) (Φ y)) * P_vec (Φ y) γ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ => by ring
      rw [h1, pderiv4_comp_inv_eq_delta4 hU_open hΦ_open (hΦ_smooth.of_le hle1)
        (hΦ_inv_smooth.of_le hle1) (fun q hq => ⟨q, hq, rfl⟩) hΦ_left hyU α γ]
    simp_rw [hterm]
    simp
  have hw_P_null : ∑ a : Fin 4, ∑ b : Fin 4, g_chart y a b * w_P a * w_P b = 0 := by
    simp_rw [hpull_metric y hyU]
    have hrew : (∑ a : Fin 4, ∑ b : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun q => Φ q α) y * G_DN (Φ y) α β * pderiv4 b (fun q => Φ q β) y) *
        w_P a * w_P b) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ a : Fin 4, pderiv4 a (fun q => Φ q α) y * w_P a) * G_DN (Φ y) α β *
        (∑ b : Fin 4, pderiv4 b (fun q => Φ q β) y * w_P b) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    have hsym10 : H.γ_ch (Φ y) 1 0 = H.γ_ch (Φ y) 0 1 := by
      simpa using congrArg (fun M => M 0 1) (H.hγ_symm (Φ y) hz_t)
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, hw_P_push, P_vec, G_DN,
      oneSidedDoubleNullMetricMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hsym10]
    ring
  have hw_P_row0 : ∑ b : Fin 4, g_chart y 0 b * w_P b = -bt_fn y := by
    simp_rw [hpull_metric y hyU]
    have hrew : (∑ b : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 0 (fun q => Φ q α) y * G_DN (Φ y) α β * pderiv4 b (fun q => Φ q β) y) * w_P b) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        v α * G_DN (Φ y) α β * (∑ b : Fin 4, pderiv4 b (fun q => Φ q β) y * w_P b) := by
      simp only [Fin.sum_univ_four, v]; ring
    rw [hrew]
    have hsym10 : H.γ_ch (Φ y) 1 0 = H.γ_ch (Φ y) 0 1 := by
      simpa using congrArg (fun M => M 0 1) (H.hγ_symm (Φ y) hz_t)
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, hw_P_push, P_vec, G_DN,
      oneSidedDoubleNullMetricMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue, one_ne_zero]
    dsimp only [bt_fn, v]
    rw [hsym10]
    ring
  have hw_P_norm : ∀ ν : Fin 4, |w_P ν| ≤ 3 * bt_fn y := by
    intro ν
    have hsq_all := null_vec_norm_le4 (fun a b => hM_near a b y hyU) hw_P_null
    rw [hw_P_row0, neg_sq] at hsq_all
    have hν_sq : (w_P ν) ^ 2 ≤ (3 * bt_fn y) ^ 2 := by
      have h1 : (w_P ν) ^ 2 ≤ ∑ a : Fin 4, (w_P a) ^ 2 :=
        Finset.single_le_sum (f := fun a : Fin 4 => (w_P a) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
      nlinarith only [h1, hsq_all]
    exact abs_le_of_sq_le4 (mul_nonneg (by norm_num) hbt_pos.le) hν_sq
  have hG_DN_symm : ∀ q ∈ H.c_ch.target, (G_DN q).IsSymm := fun q hq =>
    oneSidedDoubleNullMetricMat4_isSymm (H.Ω_ch q) (H.hγ_symm q hq) (H.b_shift q)
  have hkosz_P := koszul_pullback_identity4 (G := G_DN) hU_open H.c_ch.open_target
    (hΦ_smooth.of_le hle2) (fun q hq => hΦ_targ ⟨q, hq, rfl⟩)
    (oneSidedDoubleNullMetricMat4_contDiffOn_c1 H) hG_DN_symm
    (fun q hq a b => hpull_metric q hq a b) hyU (basisVec4 0) w_P
  have hu_ch_pt : ∀ α : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) = v α := fun α => by
    simp [basisVec4_zero_apply, v]
  have hdbt_eq : -2 * pderiv4 0 bt_fn y =
      ((∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * P_vec (Φ y) γ * pderiv4 γ (fun q => G_DN q α β) (Φ y)) +
        2 * (∑ B : Fin 2,
          (∑ α : Fin 4, v α * G_DN (Φ y) α (if B = 0 then 2 else 3)) *
          (∑ γ : Fin 4, v γ * pderiv4 γ (fun q => H.b_shift q B) (Φ y)))) +
      (∑ ν : Fin 4, w_P ν *
        (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)) := by
    have hΩ_at : DifferentiableAt ℝ H.Ω_ch (Φ y) :=
      ((H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ y := hΦ_smooth.contDiffAt (hU_open.mem_nhds hyU)
    have hΦ1_c2 : ContDiffAt ℝ 2 (fun r => Φ r 1) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff (n := 2)).contDiffAt.comp y (hΦ_at.of_le hle2)
    have hΦ1_d : DifferentiableAt ℝ (fun q => pderiv4 0 (fun r => Φ r 1) q) y :=
      (contDiffAt_pderiv4 (n := 1) 0 hΦ1_c2 (by norm_num)).differentiableAt one_ne_zero
    have hΦ_d : DifferentiableAt ℝ Φ y := (hΦ_at.of_le hle1).differentiableAt one_ne_zero
    have hΩΦ_d : DifferentiableAt ℝ (fun q => H.Ω_ch (Φ q)) y := hΩ_at.comp y hΦ_d
    have hΩΦ_p0 : pderiv4 0 (fun q => H.Ω_ch (Φ q)) y =
        ∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y) := by
      change fderiv ℝ (H.Ω_ch ∘ Φ) y (basisVec4 0) = _
      rw [fderiv_comp y hΩ_at hΦ_d, ContinuousLinearMap.comp_apply]
      have hdec : fderiv ℝ Φ y (basisVec4 0) = ∑ α : Fin 4, (v α) • basisVec4 α := by
        conv_lhs => rw [vec4_eq_sum_basisVec4 (fderiv ℝ Φ y (basisVec4 0))]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hp := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp y hΦ_d.hasFDerivAt).fderiv
        have hpr : (fderiv ℝ Φ y (basisVec4 0)) α = v α := by
          change (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ y (basisVec4 0)) = _
          rw [← ContinuousLinearMap.comp_apply, ← hp]; rfl
        rw [hpr]
      rw [hdec, map_sum]; refine Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]; rfl
    have hdbt_val : pderiv4 0 bt_fn y =
        4 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 1 +
          2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 1) q) y := by
      have heq : bt_fn = fun q => ((2 * H.Ω_ch (Φ q)) * H.Ω_ch (Φ q)) *
          pderiv4 0 (fun r => Φ r 1) q := by ext q; dsimp [bt_fn]; ring
      rw [heq, pderiv4_mul' ((hΩΦ_d.const_mul 2).fun_mul hΩΦ_d) hΦ1_d 0,
          pderiv4_mul' (hΩΦ_d.const_mul 2) hΩΦ_d 0]
      have h2 : pderiv4 0 (fun q => 2 * H.Ω_ch (Φ q)) y = 2 * pderiv4 0 (fun q => H.Ω_ch (Φ q)) y := by
        unfold pderiv4; rw [(hΩΦ_d.hasFDerivAt.const_mul (2 : ℝ)).fderiv]; simp
      rw [h2, hΩΦ_p0]; dsimp [v]; ring
    have hGP_zero : ∀ q ∈ H.c_ch.target, ∀ α : Fin 4,
        (∑ γ : Fin 4, G_DN q α γ * P_vec q γ) = if α = 1 then -2 * (H.Ω_ch q) ^ 2 else 0 := by
      intro q hq α
      have hsym10 : H.γ_ch q 1 0 = H.γ_ch q 0 1 := by
        simpa using congrArg (fun M => M 0 1) (H.hγ_symm q hq)
      fin_cases α
      · change (∑ γ : Fin 4, G_DN q 0 γ * P_vec q γ) = if (0 : Fin 4) = 1 then -2 * (H.Ω_ch q) ^ 2 else 0
        simp only [G_DN, P_vec, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, Fin.isValue]; rw [hsym10]; ring
      · change (∑ γ : Fin 4, G_DN q 1 γ * P_vec q γ) = if (1 : Fin 4) = 1 then -2 * (H.Ω_ch q) ^ 2 else 0
        simp only [G_DN, P_vec, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, Fin.isValue]; ring
      · change (∑ γ : Fin 4, G_DN q 2 γ * P_vec q γ) = if (2 : Fin 4) = 1 then -2 * (H.Ω_ch q) ^ 2 else 0
        simp only [G_DN, P_vec, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, Fin.isValue]; ring
      · change (∑ γ : Fin 4, G_DN q 3 γ * P_vec q γ) = if (3 : Fin 4) = 1 then -2 * (H.Ω_ch q) ^ 2 else 0
        simp only [G_DN, P_vec, oneSidedDoubleNullMetricMat4, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, Fin.isValue]; rw [hsym10]; ring
    have hdGP : ∀ β α : Fin 4,
        (∑ γ : Fin 4, pderiv4 β (fun q => G_DN q α γ) (Φ y) * P_vec (Φ y) γ) +
          (∑ B : Fin 2, G_DN (Φ y) α (if B = 0 then 2 else 3) *
            pderiv4 β (fun q => H.b_shift q B) (Φ y)) =
        if α = 1 then -4 * H.Ω_ch (Φ y) * pderiv4 β H.Ω_ch (Φ y) else 0 := by
      intro β α
      have hev : (fun q => ∑ γ : Fin 4, G_DN q α γ * P_vec q γ) =ᶠ[𝓝 (Φ y)]
          fun q => if α = 1 then -2 * (H.Ω_ch q) ^ 2 else 0 := by
        filter_upwards [H.c_ch.open_target.mem_nhds hz_t] with q hq
        exact hGP_zero q hq α
      have hrhs_p : pderiv4 β (fun q => ∑ γ : Fin 4, G_DN q α γ * P_vec q γ) (Φ y) =
          if α = 1 then -4 * H.Ω_ch (Φ y) * pderiv4 β H.Ω_ch (Φ y) else 0 := by
        rw [pderiv4_eq_of_eventuallyEq hev β]
        split_ifs
        · have heq : (fun q => -2 * (H.Ω_ch q) ^ 2) = fun q => (-2 * H.Ω_ch q) * H.Ω_ch q := by
            ext q; ring
          rw [heq, pderiv4_mul' (hΩ_at.const_mul (-2)) hΩ_at β]
          unfold pderiv4; rw [(hΩ_at.hasFDerivAt.const_mul (-2 : ℝ)).fderiv]; simp; ring
        · unfold pderiv4; simp
      rw [← hrhs_p]
      let Gf : Fin 4 → Vec4 → ℝ := fun γ q => G_DN q α γ
      let Pf : Fin 4 → Vec4 → ℝ := fun γ q => P_vec q γ
      have hP_d : ∀ γ : Fin 4, DifferentiableAt ℝ (Pf γ) (Φ y) := by
        intro γ; fin_cases γ
        · change DifferentiableAt ℝ (fun _ => (1 : ℝ)) (Φ y); exact differentiableAt_const 1
        · change DifferentiableAt ℝ (fun _ => (0 : ℝ)) (Φ y); exact differentiableAt_const 0
        · change DifferentiableAt ℝ (fun q => H.b_shift q 0) (Φ y)
          exact (((H.hb_smooth 0).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
        · change DifferentiableAt ℝ (fun q => H.b_shift q 1) (Φ y)
          exact (((H.hb_smooth 1).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
      have hG_d : ∀ γ : Fin 4, DifferentiableAt ℝ (Gf γ) (Φ y) := fun γ =>
        ((oneSidedDoubleNullMetricMat4_contDiffOn_c1 H α γ).contDiffAt
          (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
      change _ = pderiv4 β (fun q => ∑ γ : Fin 4, Gf γ q * Pf γ q) (Φ y)
      rw [pderiv4_finset_sum Finset.univ _ (fun γ _ => (hG_d γ).fun_mul (hP_d γ)) β]
      have hdP0 : pderiv4 β (Pf 0) (Φ y) = 0 := by
        change pderiv4 β (fun _ => (1 : ℝ)) (Φ y) = 0; unfold pderiv4; simp
      have hdP1 : pderiv4 β (Pf 1) (Φ y) = 0 := by
        change pderiv4 β (fun _ => (0 : ℝ)) (Φ y) = 0; unfold pderiv4; simp
      have hdP2 : pderiv4 β (Pf 2) (Φ y) = pderiv4 β (fun q => H.b_shift q 0) (Φ y) := rfl
      have hdP3 : pderiv4 β (Pf 3) (Φ y) = pderiv4 β (fun q => H.b_shift q 1) (Φ y) := rfl
      simp_rw [fun γ => pderiv4_mul' (hG_d γ) (hP_d γ) β]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero,
        hdP0, hdP1, hdP2, hdP3]
      dsimp only [Gf, Pf]
      ring
    have hlhs1_P : 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
          G_DN (Φ y) α γ * (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_P ν)) =
        -4 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 1) q) y := by
      simp_rw [hw_P_push]
      have hstep : ∀ α : Fin 4,
          (∑ γ : Fin 4, (∑ μ : Fin 4, basisVec4 0 μ *
            pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) * G_DN (Φ y) α γ * P_vec (Φ y) γ) =
          pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r α) q) y *
            (∑ γ : Fin 4, G_DN (Φ y) α γ * P_vec (Φ y) γ) := by
        intro α
        have hμ : (∑ μ : Fin 4, basisVec4 0 μ *
            pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) =
            pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r α) q) y := by
          simp [basisVec4_zero_apply]
        rw [hμ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => by ring
      simp_rw [hstep, hGP_zero (Φ y) hz_t]
      simp; ring
    have hlhs2_P : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) * v β *
          (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_P ν) *
          (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
            pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
        -8 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 1 -
        2 * (∑ B : Fin 2,
          (∑ α : Fin 4, v α * G_DN (Φ y) α (if B = 0 then 2 else 3)) *
          (∑ γ : Fin 4, v γ * pderiv4 γ (fun q => H.b_shift q B) (Φ y))) -
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * P_vec (Φ y) γ * pderiv4 γ (fun q => G_DN q α β) (Φ y)) := by
      simp_rw [hu_ch_pt, hw_P_push]
      have hdG_sym_z : ∀ c a b : Fin 4,
          pderiv4 c (fun q => G_DN q a b) (Φ y) = pderiv4 c (fun q => G_DN q b a) (Φ y) := by
        intro c a b
        have hev : (fun q => G_DN q a b) =ᶠ[𝓝 (Φ y)] (fun q => G_DN q b a) := by
          filter_upwards [H.c_ch.open_target.mem_nhds hz_t] with q hq
          simpa using congrArg (fun M => M b a) (hG_DN_symm q hq)
        exact pderiv4_eq_of_eventuallyEq hev c
      have htwo : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * P_vec (Φ y) γ *
            (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y))) =
          2 * ∑ β : Fin 4, ∑ α : Fin 4, v β * v α *
            (∑ γ : Fin 4, pderiv4 β (fun q => G_DN q α γ) (Φ y) * P_vec (Φ y) γ) := by
        have hA : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * v β * P_vec (Φ y) γ * pderiv4 α (fun q => G_DN q γ β) (Φ y)) =
            ∑ β : Fin 4, ∑ α : Fin 4, v β * v α *
              (∑ γ : Fin 4, pderiv4 β (fun q => G_DN q α γ) (Φ y) * P_vec (Φ y) γ) := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => by rw [hdG_sym_z β γ α]; ring
        have hB : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * v β * P_vec (Φ y) γ * pderiv4 β (fun q => G_DN q α γ) (Φ y)) =
            ∑ β : Fin 4, ∑ α : Fin 4, v β * v α *
              (∑ γ : Fin 4, pderiv4 β (fun q => G_DN q α γ) (Φ y) * P_vec (Φ y) γ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => by ring
        have hsplit : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * v β * P_vec (Φ y) γ *
              (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y))) =
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              v α * v β * P_vec (Φ y) γ * pderiv4 α (fun q => G_DN q γ β) (Φ y)) +
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              v α * v β * P_vec (Φ y) γ * pderiv4 β (fun q => G_DN q α γ) (Φ y)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hsplit, hA, hB]; ring
      have hsplit_sub : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          v α * v β * P_vec (Φ y) γ *
            (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
              pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * v β * P_vec (Φ y) γ *
              (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y))) -
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            v α * v β * P_vec (Φ y) γ * pderiv4 γ (fun q => G_DN q α β) (Φ y)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsplit_sub, htwo]
      have hsub_GP : ∀ β α : Fin 4,
          (∑ γ : Fin 4, pderiv4 β (fun q => G_DN q α γ) (Φ y) * P_vec (Φ y) γ) =
          (if α = 1 then -4 * H.Ω_ch (Φ y) * pderiv4 β H.Ω_ch (Φ y) else 0) -
            (∑ B : Fin 2, G_DN (Φ y) α (if B = 0 then 2 else 3) *
              pderiv4 β (fun q => H.b_shift q B) (Φ y)) := by
        intro β α; linarith only [hdGP β α]
      simp_rw [hsub_GP]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq, Fin.isValue,
        one_ne_zero]
      ring
    have hrhs_P : (∑ μ : Fin 4, ∑ ν : Fin 4,
        basisVec4 0 μ * w_P ν *
          (pderiv4 μ (fun q => g_chart q 0 ν) y + pderiv4 0 (fun q => g_chart q μ ν) y -
            pderiv4 ν (fun q => g_chart q μ 0) y)) =
        ∑ ν : Fin 4, w_P ν *
          (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y) := by
      have hsym0 : ∀ ν : Fin 4, (fun q => g_chart q ν 0) = (fun q => g_chart q 0 ν) :=
        fun ν => funext fun q => hg_symm q ν 0
      simp [Fin.sum_univ_four, basisVec4_zero_apply, hsym0]; ring
    have hk : 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
          G_DN (Φ y) α γ * (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_P ν)) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) * v β *
          (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_P ν) *
          (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
            pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        basisVec4 0 μ * w_P ν *
          (pderiv4 μ (fun q => g_chart q 0 ν) y + pderiv4 0 (fun q => g_chart q μ ν) y -
            pderiv4 ν (fun q => g_chart q μ 0) y) := hkosz_P
    rw [hlhs1_P, hlhs2_P, hrhs_P] at hk
    rw [hdbt_val]
    have hcomb : -2 * (4 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 1 +
        2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 1) q) y) =
      -4 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 1) q) y +
        (-8 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 1) := by ring
    linarith only [hk, hcomb]
  have hquadP := pderiv_P_doubleNull_quad4 H.c_ch.open_target
    (H.hΩ_smooth.of_le hle1) (fun a b => (H.hγ_smooth a b).of_le hle1)
    (fun a => (H.hb_smooth a).of_le hle1) H.hγ_symm hz_t (fun β => pderiv4 0 (fun w => Φ w β) y)
  dsimp only at hquadP
  rw [hquadP] at hdbt_eq
  exact ⟨w_P, hw_P_norm, hdbt_eq⟩

private lemma pderiv0_bt_doubleNull_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hg_symm : ∀ q μ ν, g_chart q μ ν = g_chart q ν μ)
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    {y : Vec4} (hyU : y ∈ U_sub)
    (hΩ_b : Ω_lo ≤ H.Ω_ch (Φ y) ∧ H.Ω_ch (Φ y) ≤ Ω_hi)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2))
    (hb_b : |H.b_shift (Φ y) 0| + |H.b_shift (Φ y) 1| ≤ C_K)
    (hdΩ_ang_b : |pderiv4 0 H.Ω_ch (Φ y)| + |pderiv4 2 H.Ω_ch (Φ y)| + |pderiv4 3 H.Ω_ch (Φ y)| ≤ C_K)
    (hdγ_ang_b : screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch (Φ y)) +
        screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch (Φ y)) +
        screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch (Φ y)) ≤ C_K)
    (hdb_b : (∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) (Φ y)| +
        |pderiv4 2 (fun w => H.b_shift w a) (Φ y)| +
        |pderiv4 3 (fun w => H.b_shift w a) (Φ y)|)) ≤ C_K) :
    let bt_fn : Vec4 → ℝ := fun q => 2 * (H.Ω_ch (Φ q)) ^ 2 * pderiv4 0 (fun w => Φ w 1) q
    |pderiv4 0 bt_fn y| / bt_fn y ≤
      doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo *
          (pderiv4 0 (fun w => Φ w 0) y + pderiv4 0 (fun w => Φ w 1) y) +
        5 * chartMetricDerivSum4 g_chart y := by
  intro bt_fn
  have hz_t : Φ y ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
  let v : Fin 4 → ℝ := fun β => pderiv4 0 (fun w => Φ w β) y
  let w_scr : Fin 2 → ℝ := fun a => v (if a = 0 then 2 else 3) - H.b_shift (Φ y) a * v 0
  let dP : (Vec4 → ℝ) → ℝ := fun f =>
    pderiv4 0 f (Φ y) + H.b_shift (Φ y) 0 * pderiv4 2 f (Φ y) + H.b_shift (Φ y) 1 * pderiv4 3 f (Φ y)
  have hv0_pos : 0 < v 0 := (hpos_time y hyU).1
  have hv1_pos : 0 < v 1 := (hpos_time y hyU).2
  have hΩ_pos : 0 < H.Ω_ch (Φ y) := lt_of_lt_of_le hΩ_lo_pos hΩ_b.1
  have hbt_pos : 0 < bt_fn y :=
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hΩ_pos)) hv1_pos
  have hg00_lt : g_chart y 0 0 < 0 := by
    have h0 := (abs_le.mp (hM_near 0 0 y hyU)).2
    have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    linarith
  have hg00_eq : g_chart y 0 0 =
      -4 * (H.Ω_ch (Φ y)) ^ 2 * v 0 * v 1 +
        ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_scr a * w_scr b := by
    rw [hpull_metric y hyU 0 0]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, oneSidedDoubleNullMetricMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue, one_ne_zero]
    dsimp only [v, w_scr]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    ring
  obtain ⟨hw_sq_le, hw_abs_le, hγ_entry_le⟩ :=
    doubleNull_causal_screen_bounds4 H hz_t hΩ_lo_pos hΩ_b hγ_lo_pos hγ_b hv0_pos hv1_pos
      (hg00_eq ▸ hg00_lt)
  obtain ⟨w_P, hw_P_norm, hdbt_eq⟩ := pderiv0_bt_koszul_identity4 H hU_open hΦ_open hΦ_targ
    hΦ_left hΦ_smooth hΦ_inv_smooth hg_symm hM_near hpull_metric hpos_time hyU
    bt_fn rfl v rfl w_scr rfl dP rfl
  let G_dg := chartMetricDerivSum4 g_chart
  have hdg_P : |∑ ν : Fin 4, w_P ν *
      (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)| ≤
      10 * bt_fn y * G_dg y := by
    obtain ⟨hs1, hs2⟩ := chartMetricDerivSum4_row0_bounds g_chart y
    calc
      |∑ ν : Fin 4, w_P ν *
          (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)|
        ≤ ∑ ν : Fin 4, |w_P ν| *
            (2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| + |pderiv4 ν (fun q => g_chart q 0 0) y|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := abs_sub (2 * pderiv4 0 (fun q => g_chart q 0 ν) y)
            (pderiv4 ν (fun q => g_chart q 0 0) y)
          have h2 : |2 * pderiv4 0 (fun q => g_chart q 0 ν) y| =
              2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| := by rw [abs_mul, abs_of_pos zero_lt_two]
          linarith only [h1, h2]
      _ ≤ ∑ ν : Fin 4, (3 * bt_fn y) *
            (2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| + |pderiv4 ν (fun q => g_chart q 0 0) y|) :=
          Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_right (hw_P_norm ν) (by positivity)
      _ = 3 * bt_fn y * (2 * (∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q 0 ν) y|) +
            (∑ ν : Fin 4, |pderiv4 ν (fun q => g_chart q 0 0) y|)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * bt_fn y * (2 * G_dg y + G_dg y) :=
          mul_le_mul_of_nonneg_left (by linarith only [hs1, hs2]) (by positivity)
      _ ≤ 10 * bt_fn y * G_dg y := by
          have : 0 ≤ bt_fn y * G_dg y := mul_nonneg hbt_pos.le (chartMetricDerivSum4_nonneg g_chart y)
          linarith only [this]
  have hb0_le : |H.b_shift (Φ y) 0| ≤ C_K := by
    have a1 := abs_nonneg (H.b_shift (Φ y) 1); linarith only [hb_b, a1]
  have hb1_le : |H.b_shift (Φ y) 1| ≤ C_K := by
    have a0 := abs_nonneg (H.b_shift (Φ y) 0); linarith only [hb_b, a0]
  have hdP_Ω : |dP H.Ω_ch| ≤ (1 + C_K) ^ 2 := by
    dsimp [dP]
    have t1 := abs_mul (H.b_shift (Φ y) 0) (pderiv4 2 H.Ω_ch (Φ y))
    have t2 := abs_mul (H.b_shift (Φ y) 1) (pderiv4 3 H.Ω_ch (Φ y))
    have m1 := mul_le_mul_of_nonneg_right hb0_le (abs_nonneg (pderiv4 2 H.Ω_ch (Φ y)))
    have m2 := mul_le_mul_of_nonneg_right hb1_le (abs_nonneg (pderiv4 3 H.Ω_ch (Φ y)))
    have htri := (abs_add_le (pderiv4 0 H.Ω_ch (Φ y) + H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y))
      (H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y))).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h1 : |pderiv4 0 H.Ω_ch (Φ y)| + C_K * |pderiv4 2 H.Ω_ch (Φ y)| +
        C_K * |pderiv4 3 H.Ω_ch (Φ y)| ≤ (1 + C_K) ^ 2 := by
      have a0 := abs_nonneg (pderiv4 0 H.Ω_ch (Φ y))
      have a2 := abs_nonneg (pderiv4 2 H.Ω_ch (Φ y))
      have a3 := abs_nonneg (pderiv4 3 H.Ω_ch (Φ y))
      nlinarith only [hdΩ_ang_b, hC_K_nn, a0, a2, a3]
    linarith only [htri, t1, t2, m1, m2, h1]
  have hdP_γ : ∀ a b : Fin 2, |dP (fun q => H.γ_ch q a b)| ≤ (1 + C_K) ^ 2 := by
    intro a b; dsimp [dP]
    have le_m : ∀ μ : Fin 4, |pderiv4 μ (fun q => H.γ_ch q a b) (Φ y)| ≤
        screenMatAbsSum2 (pderivScreenMat4 μ H.γ_ch (Φ y)) := fun μ => by
      dsimp [screenMatAbsSum2, pderivScreenMat4]
      exact (Finset.single_le_sum
        (f := fun c : Fin 2 => |pderiv4 μ (fun q => H.γ_ch q a c) (Φ y)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum
          (f := fun r : Fin 2 => ∑ c : Fin 2, |pderiv4 μ (fun q => H.γ_ch q r c) (Φ y)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    have hγ_p : |pderiv4 0 (fun q => H.γ_ch q a b) (Φ y)| +
        |pderiv4 2 (fun q => H.γ_ch q a b) (Φ y)| +
        |pderiv4 3 (fun q => H.γ_ch q a b) (Φ y)| ≤ C_K := by
      have l0 := le_m 0; have l2 := le_m 2; have l3 := le_m 3
      linarith only [l0, l2, l3, hdγ_ang_b]
    have t1 := abs_mul (H.b_shift (Φ y) 0) (pderiv4 2 (fun q => H.γ_ch q a b) (Φ y))
    have t2 := abs_mul (H.b_shift (Φ y) 1) (pderiv4 3 (fun q => H.γ_ch q a b) (Φ y))
    have m1 := mul_le_mul_of_nonneg_right hb0_le (abs_nonneg (pderiv4 2 (fun q => H.γ_ch q a b) (Φ y)))
    have m2 := mul_le_mul_of_nonneg_right hb1_le (abs_nonneg (pderiv4 3 (fun q => H.γ_ch q a b) (Φ y)))
    have htri := (abs_add_le
        (pderiv4 0 (fun q => H.γ_ch q a b) (Φ y) +
          H.b_shift (Φ y) 0 * pderiv4 2 (fun q => H.γ_ch q a b) (Φ y))
        (H.b_shift (Φ y) 1 * pderiv4 3 (fun q => H.γ_ch q a b) (Φ y))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    have h1 : |pderiv4 0 (fun q => H.γ_ch q a b) (Φ y)| +
        C_K * |pderiv4 2 (fun q => H.γ_ch q a b) (Φ y)| +
        C_K * |pderiv4 3 (fun q => H.γ_ch q a b) (Φ y)| ≤ (1 + C_K) ^ 2 := by
      have a0 := abs_nonneg (pderiv4 0 (fun q => H.γ_ch q a b) (Φ y))
      have a2 := abs_nonneg (pderiv4 2 (fun q => H.γ_ch q a b) (Φ y))
      have a3 := abs_nonneg (pderiv4 3 (fun q => H.γ_ch q a b) (Φ y))
      nlinarith only [hγ_p, hC_K_nn, a0, a2, a3]
    linarith only [htri, t1, t2, m1, m2, h1]
  have hdb_123 : ∀ b : Fin 2,
      |pderiv4 1 (fun q => H.b_shift q b) (Φ y)| ≤ C_K ∧
      |pderiv4 2 (fun q => H.b_shift q b) (Φ y)| ≤ C_K ∧
      |pderiv4 3 (fun q => H.b_shift q b) (Φ y)| ≤ C_K := by
    intro b
    have h := hdb_b
    simp only [Fin.sum_univ_two] at h
    have a10 := abs_nonneg (pderiv4 1 (fun w => H.b_shift w 0) (Φ y))
    have a20 := abs_nonneg (pderiv4 2 (fun w => H.b_shift w 0) (Φ y))
    have a30 := abs_nonneg (pderiv4 3 (fun w => H.b_shift w 0) (Φ y))
    have a11 := abs_nonneg (pderiv4 1 (fun w => H.b_shift w 1) (Φ y))
    have a21 := abs_nonneg (pderiv4 2 (fun w => H.b_shift w 1) (Φ y))
    have a31 := abs_nonneg (pderiv4 3 (fun w => H.b_shift w 1) (Φ y))
    fin_cases b
    · change |pderiv4 1 (fun w => H.b_shift w 0) (Φ y)| ≤ C_K ∧
        |pderiv4 2 (fun w => H.b_shift w 0) (Φ y)| ≤ C_K ∧
        |pderiv4 3 (fun w => H.b_shift w 0) (Φ y)| ≤ C_K
      exact ⟨by linarith only [h, a20, a30, a11, a21, a31],
        by linarith only [h, a10, a30, a11, a21, a31],
        by linarith only [h, a10, a20, a11, a21, a31]⟩
    · change |pderiv4 1 (fun w => H.b_shift w 1) (Φ y)| ≤ C_K ∧
        |pderiv4 2 (fun w => H.b_shift w 1) (Φ y)| ≤ C_K ∧
        |pderiv4 3 (fun w => H.b_shift w 1) (Φ y)| ≤ C_K
      exact ⟨by linarith only [h, a10, a20, a30, a21, a31],
        by linarith only [h, a10, a20, a30, a11, a31],
        by linarith only [h, a10, a20, a30, a11, a21]⟩
  have hquadP_abs :
      |-8 * H.Ω_ch (Φ y) * dP H.Ω_ch * v 0 * v 1 +
        (∑ a : Fin 2, ∑ b : Fin 2, dP (fun q => H.γ_ch q a b) * w_scr a * w_scr b) +
        2 * (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_scr a *
          (v 1 * pderiv4 1 (fun q => H.b_shift q b) (Φ y) +
            w_scr 0 * pderiv4 2 (fun q => H.b_shift q b) (Φ y) +
            w_scr 1 * pderiv4 3 (fun q => H.b_shift q b) (Φ y)))| ≤
      2 * bt_fn y * (doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo * (v 0 + v 1)) :=
    doubleNull_P_quad_abs_le4 hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn hv0_pos hv1_pos hΩ_b
      hw_sq_le hw_abs_le hγ_entry_le hdP_Ω hdP_γ hdb_123
  have habs_2 : 2 * |pderiv4 0 bt_fn y| ≤
      2 * bt_fn y * (doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo * (v 0 + v 1) + 5 * G_dg y) := by
    have h1 : |-2 * pderiv4 0 bt_fn y| = 2 * |pderiv4 0 bt_fn y| := by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    rw [← h1, hdbt_eq]
    have htri := abs_add_le
      (-8 * H.Ω_ch (Φ y) * dP H.Ω_ch * v 0 * v 1 +
        (∑ a : Fin 2, ∑ b : Fin 2, dP (fun q => H.γ_ch q a b) * w_scr a * w_scr b) +
        2 * (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_scr a *
          (v 1 * pderiv4 1 (fun q => H.b_shift q b) (Φ y) +
            w_scr 0 * pderiv4 2 (fun q => H.b_shift q b) (Φ y) +
            w_scr 1 * pderiv4 3 (fun q => H.b_shift q b) (Φ y))))
      (∑ ν : Fin 4, w_P ν *
        (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y))
    have heq_r : 2 * bt_fn y * (doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo * (v 0 + v 1)) +
        10 * bt_fn y * G_dg y =
      2 * bt_fn y * (doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo * (v 0 + v 1) + 5 * G_dg y) := by
      ring
    linarith only [htri, hquadP_abs, hdg_P, heq_r]
  rw [div_le_iff₀ hbt_pos]
  linarith only [habs_2]


private lemma verticalRay_bounds_and_exit4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ fc.r)
    (hτ_pos : 0 < τ_sub) (hτ_le : τ_sub ≤ fc.τ₀)
    (hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source)
    {K_u K_u_big : Set ℝ} (hKu_comp : IsCompact K_u) (hKu_sub : K_u ⊆ H.I_u)
    (hKu_in_big : K_u ⊆ K_u_big)
    {u_min_K u_max_K : ℝ} (hu_max_ge : ∀ u ∈ K_u, u ≤ u_max_K)
    (hKu_diam : ∀ u₁ ∈ K_u, ∀ u₂ ∈ K_u, u₂ - u₁ ≤ u_max_K - u_min_K)
    {K_ang K_ang_big : Set (ℝ × ℝ)} (hKang_comp : IsCompact K_ang) (hKang_sub : K_ang ⊆ H.W_ang)
    (hKang_in_big : K_ang ⊆ K_ang_big)
    {Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hstrip : ∀ z : Vec4, z 0 ∈ K_u_big → z 1 ∈ Set.Ioo (-H.V_0) 0 → (z 2, z 3) ∈ K_ang_big →
      Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
      (∀ v : Fin 2 → ℝ,
        γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
        ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
      (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
      (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
      (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
        screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
        screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
      ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
          |pderiv4 2 (fun w => H.b_shift w a) z| +
          |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) ∧
      (|pderiv4 1 H.Ω_ch z| +
        screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
        screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
        screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
          C_K * H.M_V (z 1)))
    {N_dg : ℕ} {bt_i_lo bt_i_hi bb_i_lo bb_i_hi : ℝ}
    {y' : Vec3} (hyB : y' ∈ Metric.ball (0 : Vec3) (r_sub / 2))
    (hy_strip : ∀ s ∈ Set.Ioc (0 : ℝ) τ_sub,
      let z := H.c_ch ((pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm
        (joinTimeSpatial4 (fc.f y' - s) y'))
      z 0 ∈ K_u ∧ (z 2, z 3) ∈ K_ang)
    (hI_le : (∫⁻ s in Set.Ioc (0 : ℝ) τ_sub,
      ENNReal.ofReal (chartMetricDerivSum4 (cMetricInChart4 g_ext fc.c)
        (joinTimeSpatial4 (fc.f y' - s) y'))) ≤ (N_dg : ℝ≥0∞))
    (hbt_init :
      let Φ : Vec4 → Vec4 := H.c_ch ∘ (pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm
      let y0 := joinTimeSpatial4 (fc.f y' - τ_sub) y'
      bt_i_lo ≤ 2 * (H.Ω_ch (Φ y0)) ^ 2 * pderiv4 0 (fun w => Φ w 1) y0 ∧
      2 * (H.Ω_ch (Φ y0)) ^ 2 * pderiv4 0 (fun w => Φ w 1) y0 ≤ bt_i_hi ∧
      bb_i_lo ≤ 2 * (H.Ω_ch (Φ y0)) ^ 2 * pderiv4 0 (fun w => Φ w 0) y0 ∧
      2 * (H.Ω_ch (Φ y0)) ^ 2 * pderiv4 0 (fun w => Φ w 0) y0 ≤ bb_i_hi) :
    let cp := pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def
    let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
    let C_ray1 := doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo
    let I_MV : ℝ := ∫ v in Set.Ioo (-H.V_0) 0, H.M_V v
    let M_exp : ℝ := 5 * (N_dg : ℝ) + C_ray1 * I_MV + C_ray1 * ((u_max_K - u_min_K) + H.V_0)
    let b_min : ℝ := (bt_i_lo * Real.exp (-M_exp)) / (2 * Ω_hi ^ 2)
    let b_max : ℝ := (bt_i_hi * Real.exp M_exp) / (2 * Ω_lo ^ 2)
    let b_bar_min : ℝ := bb_i_lo * Real.exp (-M_exp)
    let b_bar_max : ℝ := bb_i_hi * Real.exp M_exp
    (∀ s ∈ Set.Ioc (0 : ℝ) τ_sub,
      let y := joinTimeSpatial4 (fc.f y' - s) y'
      b_min ≤ pderiv4 0 (fun w => Φ w 1) y ∧ pderiv4 0 (fun w => Φ w 1) y ≤ b_max ∧
      b_bar_min ≤ 2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 0) y ∧
      2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 0) y ≤ b_bar_max) ∧
    (∃ u_lim : ℝ, ∃ θ_lim : ℝ × ℝ,
      u_lim ∈ K_u ∧ θ_lim ∈ K_ang ∧
      Filter.Tendsto (fun s : ℝ => Φ (joinTimeSpatial4 (fc.f y' - s) y') 0)
        (𝓝[>] (0 : ℝ)) (𝓝 u_lim) ∧
      Filter.Tendsto (fun s : ℝ =>
          (Φ (joinTimeSpatial4 (fc.f y' - s) y') 2, Φ (joinTimeSpatial4 (fc.f y' - s) y') 3))
        (𝓝[>] (0 : ℝ)) (𝓝 θ_lim) ∧
      Filter.Tendsto (fun s : ℝ => Φ (joinTimeSpatial4 (fc.f y' - s) y') 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) := by
  intro cp Φ C_ray1 I_MV M_exp b_min b_max b_bar_min b_bar_max
  let Φ_inv : Vec4 → Vec4 := cp ∘ H.c_ch.symm
  let U_sub := underGraphCollar4 fc.f r_sub (2 * τ_sub)
  let K_col := closedUnderGraphCollar4 fc.f fc.r (2 * fc.τ₀)
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨lt_of_lt_of_le h1 hr_le, by linarith, h3⟩
  have hUK : U_sub ⊆ K_col :=
    hU_sub_col.trans (underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀))
  have hU_ball : U_sub ⊆ Metric.ball (0 : Vec4) fc.R₀ := hUK.trans fc.hK_ball
  have hU_cp : U_sub ⊆ cp.target := fun y hy =>
    ⟨fc.hball_target (hU_ball hy), fc.hU_range (hU_sub_col hy)⟩
  obtain ⟨hΦ_open, hΦ_targ, _hΦ_inj, hΦ_left, _hΦ_right,
      hΦ_smooth, hΦ_inv_smooth, hpull_metric, hpos_time⟩ :=
    transition_metric_pullback4 H hc0 fc hU_open hU_sub_col hU_in_H
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext fc.c
  have hg_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) U_sub :=
    fun μ ν => cMetricInChart4_contDiffOn_range hc0 fc.c fc.hc_atlas fc.x_def hU_open hU_cp μ ν
  let G_dg : Vec4 → ℝ := chartMetricDerivSum4 g_chart
  have hG_dg_cont : ContinuousOn G_dg U_sub :=
    continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_finsetSum Finset.univ fun μ _ =>
        continuousOn_finsetSum Finset.univ fun ν _ =>
          (contDiffOn_pderiv4_top σ hU_open (hg_smooth μ ν)).continuousOn.abs
  let bt_fn : Vec4 → ℝ := fun y => 2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 1) y
  let bbar_fn : Vec4 → ℝ := fun y => 2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 0) y
  have hdΦ_sm : ∀ a α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => pderiv4 a (fun w => Φ w α) y) U_sub :=
    fun a α => contDiffOn_pderiv4_top a hU_open
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hΦ_smooth)
  have hΩΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => H.Ω_ch (Φ y)) U_sub :=
    H.hΩ_smooth.comp hΦ_smooth (fun y hy => hΦ_targ ⟨y, hy, rfl⟩)
  have hbt_smooth : ContDiffOn ℝ (⊤ : ℕ∞) bt_fn U_sub :=
    (contDiffOn_const.mul (hΩΦ_sm.pow 2)).mul (hdΦ_sm 0 1)
  have hbbar_smooth : ContDiffOn ℝ (⊤ : ℕ∞) bbar_fn U_sub :=
    (contDiffOn_const.mul (hΩΦ_sm.pow 2)).mul (hdΦ_sm 0 0)
  have hbt_pos : ∀ y ∈ U_sub, 0 < bt_fn y := fun y hy =>
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (H.Ω_ch_pos (hΦ_targ ⟨y, hy, rfl⟩))))
      (hpos_time y hy).2
  have hbbar_pos : ∀ y ∈ U_sub, 0 < bbar_fn y := fun y hy =>
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (H.Ω_ch_pos (hΦ_targ ⟨y, hy, rfl⟩))))
      (hpos_time y hy).1
  have hC_ray1_pos : 0 < C_ray1 :=
    (doubleNullRayConst4_bounds hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn).1
  have hI_MV_nn : 0 ≤ I_MV :=
    setIntegral_nonneg measurableSet_Ioo fun v hv => le_trans zero_le_one (H.hM_V_ge_one v hv)
  let α_ray : ℝ → Vec4 := fun s => joinTimeSpatial4 (fc.f y' - s) y'
  have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α_ray := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (fc.f y' - s, y')) :=
      (contDiff_const.sub contDiff_id).prodMk contDiff_const
    have heq : α_ray = fun s => joinTimeSpatialCLE4 (fc.f y' - s, y') := by ext s i; rfl
    rw [heq]; exact joinTimeSpatialCLE4.toContinuousLinearMap.contDiff.comp hlin
  have hyK : y' ∈ Metric.closedBall (0 : Vec3) (r_sub / 2) := Metric.ball_subset_closedBall hyB
  have hmem_ray : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub), α_ray s ∈ U_sub := by
    intro s hs
    have hy_r : ‖y'‖ < r_sub := by rw [Metric.mem_ball, dist_zero_right] at hyB; linarith
    refine ⟨?_, ?_, ?_⟩
    · simp [α_ray, dist_zero_right]; exact hy_r
    · simp [α_ray]; linarith [hs.2]
    · simp [α_ray]; linarith [hs.1]
  have hz_in_big : ∀ s ∈ Set.Ioc (0 : ℝ) τ_sub,
      (Φ (α_ray s)) 0 ∈ K_u_big ∧
      (Φ (α_ray s)) 1 ∈ Set.Ioo (-H.V_0) 0 ∧
      ((Φ (α_ray s)) 2, (Φ (α_ray s)) 3) ∈ K_ang_big := by
    intro s hs
    have h12 := hy_strip s hs
    have hz_t : Φ (α_ray s) ∈ H.c_ch.target :=
      hΦ_targ ⟨α_ray s, hmem_ray s ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
    rw [H.htarget_eq] at hz_t
    exact ⟨hKu_in_big h12.1, hz_t.2.1, hKang_in_big h12.2⟩
  let u_ray : ℝ → ℝ := fun s => Φ (α_ray s) 0
  let V_ray : ℝ → ℝ := fun s => Φ (α_ray s) 1
  let θ0_ray : ℝ → ℝ := fun s => Φ (α_ray s) 2
  let θ1_ray : ℝ → ℝ := fun s => Φ (α_ray s) 3
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hcoord_deriv : ∀ (α : Fin 4), ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub),
      HasDerivAt (fun t => Φ (α_ray t) α) (-pderiv4 0 (fun w => Φ w α) (α_ray s)) s := by
    intro α s hs
    have hdiff : DifferentiableAt ℝ (fun w => Φ w α) (α_ray s) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt).comp (α_ray s)
        (((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds (hmem_ray s hs))).differentiableAt one_ne_zero)
    exact hasDerivAt_shifted_time hdiff
  have hu_anti : StrictAntiOn u_ray (Set.Ioo (0 : ℝ) (2 * τ_sub)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * τ_sub))
      (fun s hs => (hcoord_deriv 0 s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs; rw [(hcoord_deriv 0 s hs).deriv]
    linarith [(hpos_time (α_ray s) (hmem_ray s hs)).1]
  have hV_anti : StrictAntiOn V_ray (Set.Ioo (0 : ℝ) (2 * τ_sub)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * τ_sub))
      (fun s hs => (hcoord_deriv 1 s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs; rw [(hcoord_deriv 1 s hs).deriv]
    linarith [(hpos_time (α_ray s) (hmem_ray s hs)).2]
  have hode_bounds : ∀ s ∈ Set.Ioc (0 : ℝ) τ_sub,
      let y := α_ray s
      b_min ≤ pderiv4 0 (fun w => Φ w 1) y ∧ pderiv4 0 (fun w => Φ w 1) y ≤ b_max ∧
      b_bar_min ≤ bbar_fn y ∧ bbar_fn y ≤ b_bar_max := by
    intro s hs y
    have hIcc_Ioo : Set.Icc s τ_sub ⊆ Set.Ioo (0 : ℝ) (2 * τ_sub) :=
      fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, by linarith [ht.2]⟩
    have hIcc_Ioc : Set.Icc s τ_sub ⊆ Set.Ioc (0 : ℝ) τ_sub :=
      fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩
    have hG_ray_cont : ContinuousOn (fun t => G_dg (α_ray t)) (Set.Icc s τ_sub) :=
      (hG_dg_cont.comp hα_sm.continuous.continuousOn hmem_ray).mono hIcc_Ioo
    have hG_int : IntegrableOn (fun t => G_dg (α_ray t)) (Set.Ioc s τ_sub) volume ∧
        (∫ t in Set.Ioc s τ_sub, G_dg (α_ray t)) ≤ (N_dg : ℝ) := by
      have hint : IntegrableOn (fun t => G_dg (α_ray t)) (Set.Ioc s τ_sub) volume :=
        (hG_ray_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hlin : (∫⁻ t in Set.Ioc s τ_sub, ENNReal.ofReal (G_dg (α_ray t))) ≤ (N_dg : ℝ≥0∞) :=
        (lintegral_mono_set (Set.Ioc_subset_Ioc_left hs.1.le)).trans hI_le
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ => chartMetricDerivSum4_nonneg g_chart _)] at hlin
      have hnn : 0 ≤ ∫ t in Set.Ioc s τ_sub, G_dg (α_ray t) :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ => chartMetricDerivSum4_nonneg g_chart _
      have hb := ENNReal.toReal_mono (ENNReal.natCast_ne_top N_dg) hlin
      exact ⟨hint, by simpa [ENNReal.toReal_ofReal hnn] using hb⟩
    let du_fn : ℝ → ℝ := fun t => pderiv4 0 (fun w => Φ w 0) (α_ray t)
    let dV_fn : ℝ → ℝ := fun t => pderiv4 0 (fun w => Φ w 1) (α_ray t)
    have hdu_cont : ContinuousOn du_fn (Set.Icc s τ_sub) :=
      ((hdΦ_sm 0 0).continuousOn.comp hα_sm.continuous.continuousOn hmem_ray).mono hIcc_Ioo
    have hdV_cont : ContinuousOn dV_fn (Set.Icc s τ_sub) :=
      ((hdΦ_sm 0 1).continuousOn.comp hα_sm.continuous.continuousOn hmem_ray).mono hIcc_Ioo
    have hdu_int : IntegrableOn du_fn (Set.Ioc s τ_sub) volume ∧
        (∫ t in Set.Ioc s τ_sub, du_fn t) ≤ u_max_K - u_min_K := by
      have hint : IntegrableOn du_fn (Set.Ioc s τ_sub) volume :=
        (hdu_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      refine ⟨hint, ?_⟩
      rw [← intervalIntegral.integral_of_le hs.2]
      have hneg : (∫ t in s..τ_sub, -du_fn t) = u_ray τ_sub - u_ray s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hcoord_deriv 0 t (hIcc_Ioo (by rwa [Set.uIcc_of_le hs.2] at ht)))
          (hdu_cont.neg.intervalIntegrable_of_Icc hs.2)
      rw [intervalIntegral.integral_neg] at hneg
      have heq : (∫ t in s..τ_sub, du_fn t) = u_ray s - u_ray τ_sub := by linarith only [hneg]
      rw [heq]
      exact hKu_diam _ (hy_strip τ_sub ⟨hτ_pos, le_rfl⟩).1 _ (hy_strip s hs).1
    have hdV_int : IntegrableOn dV_fn (Set.Ioc s τ_sub) volume ∧
        (∫ t in Set.Ioc s τ_sub, dV_fn t) ≤ H.V_0 := by
      have hint : IntegrableOn dV_fn (Set.Ioc s τ_sub) volume :=
        (hdV_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      refine ⟨hint, ?_⟩
      rw [← intervalIntegral.integral_of_le hs.2]
      have hneg : (∫ t in s..τ_sub, -dV_fn t) = V_ray τ_sub - V_ray s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hcoord_deriv 1 t (hIcc_Ioo (by rwa [Set.uIcc_of_le hs.2] at ht)))
          (hdV_cont.neg.intervalIntegrable_of_Icc hs.2)
      rw [intervalIntegral.integral_neg] at hneg
      have hVs := (hz_in_big s hs).2.1
      have hVτ := (hz_in_big τ_sub ⟨hτ_pos, le_rfl⟩).2.1
      linarith only [hneg, hVs.2, hVτ.1]
    have hMV_ray_cont : ContinuousOn (fun t => H.M_V (V_ray t) * dV_fn t) (Set.Icc s τ_sub) := by
      have hV_c : ContinuousOn V_ray (Set.Icc s τ_sub) :=
        fun t ht => (hcoord_deriv 1 t (hIcc_Ioo ht)).continuousAt.continuousWithinAt
      exact (H.hM_V_cont.comp hV_c (fun t ht => (hz_in_big t (hIcc_Ioc ht)).2.1)).mul hdV_cont
    have hMV_int : IntegrableOn (fun t => H.M_V (V_ray t) * dV_fn t) (Set.Ioc s τ_sub) volume ∧
        (∫ t in Set.Ioc s τ_sub, H.M_V (V_ray t) * dV_fn t) ≤ I_MV := by
      have hint : IntegrableOn (fun t => H.M_V (V_ray t) * dV_fn t) (Set.Ioc s τ_sub) volume :=
        (hMV_ray_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      refine ⟨hint, ?_⟩
      have hae_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioc s τ_sub)),
          0 ≤ H.M_V (V_ray t) * dV_fn t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg
          (le_trans zero_le_one (H.hM_V_ge_one _ (hz_in_big t (hIcc_Ioc ⟨ht.1.le, ht.2⟩)).2.1))
          (hpos_time _ (hmem_ray t (hIcc_Ioo ⟨ht.1.le, ht.2⟩))).2.le
      have hlin : (∫⁻ t in Set.Ioc s τ_sub, ENNReal.ofReal (H.M_V (V_ray t) * dV_fn t)) ≤
          ∫⁻ v in Set.Ioo (-H.V_0) 0, ENNReal.ofReal (H.M_V v) := by
        have hpt : ∀ t ∈ Set.Ioc s τ_sub,
            ENNReal.ofReal (H.M_V (V_ray t) * dV_fn t) =
              ENNReal.ofReal |-dV_fn t| * ENNReal.ofReal (H.M_V (V_ray t)) := by
          intro t ht
          have hp := (hpos_time _ (hmem_ray t (hIcc_Ioo ⟨ht.1.le, ht.2⟩))).2
          rw [abs_neg, abs_of_pos hp, mul_comm, ENNReal.ofReal_mul hp.le]
        rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
          ← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
            (fun t ht => (hcoord_deriv 1 t (hIcc_Ioo ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt)
            (hV_anti.injOn.mono fun t ht => hIcc_Ioo ⟨ht.1.le, ht.2⟩)
            (fun v => ENNReal.ofReal (H.M_V v))]
        refine lintegral_mono_set ?_
        rintro _ ⟨t, ht, rfl⟩
        exact (hz_in_big t (hIcc_Ioc ⟨ht.1.le, ht.2⟩)).2.1
      have hI_ofReal : ENNReal.ofReal I_MV =
          ∫⁻ v in Set.Ioo (-H.V_0) 0, ENNReal.ofReal (H.M_V v) := by
        dsimp [I_MV]
        refine ofReal_integral_eq_lintegral_ofReal H.hM_V_l1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact le_trans zero_le_one (H.hM_V_ge_one v hv)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hae_nn, ← hI_ofReal] at hlin
      exact (ENNReal.ofReal_le_ofReal_iff hI_MV_nn).mp hlin
    let φ_bt : ℝ → ℝ := fun t => bt_fn (α_ray t)
    let φ_bt' : ℝ → ℝ := fun t => -pderiv4 0 bt_fn (α_ray t)
    let φ_bb : ℝ → ℝ := fun t => bbar_fn (α_ray t)
    let φ_bb' : ℝ → ℝ := fun t => -pderiv4 0 bbar_fn (α_ray t)
    have hbt_d : ∀ t ∈ Set.Icc s τ_sub, HasDerivAt φ_bt (φ_bt' t) t := fun t ht =>
      hasDerivAt_shifted_time
        (((hbt_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds (hmem_ray t (hIcc_Ioo ht)))).differentiableAt one_ne_zero)
    have hbb_d : ∀ t ∈ Set.Icc s τ_sub, HasDerivAt φ_bb (φ_bb' t) t := fun t ht =>
      hasDerivAt_shifted_time
        (((hbbar_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds (hmem_ray t (hIcc_Ioo ht)))).differentiableAt one_ne_zero)
    have hbt'_c : ContinuousOn φ_bt' (Set.Icc s τ_sub) :=
      (((contDiffOn_pderiv4_top 0 hU_open hbt_smooth).continuousOn.comp
        hα_sm.continuous.continuousOn hmem_ray).mono hIcc_Ioo).neg
    have hbb'_c : ContinuousOn φ_bb' (Set.Icc s τ_sub) :=
      (((contDiffOn_pderiv4_top 0 hU_open hbbar_smooth).continuousOn.comp
        hα_sm.continuous.continuousOn hmem_ray).mono hIcc_Ioo).neg
    have hbt_log_int : (∫ t in Set.Ioc s τ_sub, |φ_bt' t| / φ_bt t) ≤ M_exp := by
      have hlhs_int : IntegrableOn (fun t => |φ_bt' t| / φ_bt t) (Set.Ioc s τ_sub) volume := by
        have hc : ContinuousOn (fun t => |φ_bt' t| / φ_bt t) (Set.Icc s τ_sub) :=
          hbt'_c.abs.div (fun t ht => (hbt_d t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hbt_pos _ (hmem_ray t (hIcc_Ioo ht))).ne')
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hrhs_int : IntegrableOn
          (fun t => C_ray1 * (du_fn t + dV_fn t) + 5 * G_dg (α_ray t)) (Set.Ioc s τ_sub) volume :=
        ((hdu_int.1.add hdV_int.1).const_mul C_ray1).add (hG_int.1.const_mul 5)
      have hle_int : (∫ t in Set.Ioc s τ_sub, |φ_bt' t| / φ_bt t) ≤
          ∫ t in Set.Ioc s τ_sub, (C_ray1 * (du_fn t + dV_fn t) + 5 * G_dg (α_ray t)) := by
        refine setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun t ht => ?_
        have hbig := hz_in_big t (hIcc_Ioc ⟨ht.1.le, ht.2⟩)
        have hsb := hstrip (Φ (α_ray t)) hbig.1 hbig.2.1 hbig.2.2
        dsimp [φ_bt', φ_bt, du_fn, dV_fn]
        rw [abs_neg]
        exact pderiv0_bt_doubleNull_bound4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth
          hΦ_inv_smooth (fun q μ ν => cMetricInChart4_symm g_ext fc.c q μ ν)
          (fun a b q hq => fc.hM_near q (hU_ball hq) a b) hpull_metric hpos_time
          hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn (hmem_ray t (hIcc_Ioo ⟨ht.1.le, ht.2⟩))
          ⟨hsb.1, hsb.2.1⟩ hsb.2.2.1 hsb.2.2.2.1 hsb.2.2.2.2.1 hsb.2.2.2.2.2.1 hsb.2.2.2.2.2.2.1
      have hsum_uv : IntegrableOn (fun t => du_fn t + dV_fn t) (Set.Ioc s τ_sub) volume :=
        hdu_int.1.add hdV_int.1
      have h1_int : IntegrableOn (fun t => C_ray1 * (du_fn t + dV_fn t)) (Set.Ioc s τ_sub) volume :=
        hsum_uv.const_mul C_ray1
      have h2_int : IntegrableOn (fun t => 5 * G_dg (α_ray t)) (Set.Ioc s τ_sub) volume :=
        hG_int.1.const_mul 5
      rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul,
          integral_add hdu_int.1 hdV_int.1] at hle_int
      have hMV_nonneg : 0 ≤ C_ray1 * I_MV := mul_nonneg hC_ray1_pos.le hI_MV_nn
      have hm1 := mul_le_mul_of_nonneg_left (add_le_add hdu_int.2 hdV_int.2) hC_ray1_pos.le
      have hm2 := hG_int.2
      dsimp [M_exp]
      linarith only [hle_int, hMV_nonneg, hm1, hm2]
    have hbb_log_int : (∫ t in Set.Ioc s τ_sub, |φ_bb' t| / φ_bb t) ≤ M_exp := by
      have hlhs_int : IntegrableOn (fun t => |φ_bb' t| / φ_bb t) (Set.Ioc s τ_sub) volume := by
        have hc : ContinuousOn (fun t => |φ_bb' t| / φ_bb t) (Set.Icc s τ_sub) :=
          hbb'_c.abs.div (fun t ht => (hbb_d t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hbbar_pos _ (hmem_ray t (hIcc_Ioo ht))).ne')
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hrhs_int : IntegrableOn
          (fun t => C_ray1 * (H.M_V (V_ray t) * dV_fn t) +
            C_ray1 * (du_fn t + dV_fn t) + 5 * G_dg (α_ray t)) (Set.Ioc s τ_sub) volume :=
        ((hMV_int.1.const_mul C_ray1).add ((hdu_int.1.add hdV_int.1).const_mul C_ray1)).add
          (hG_int.1.const_mul 5)
      have hle_int : (∫ t in Set.Ioc s τ_sub, |φ_bb' t| / φ_bb t) ≤
          ∫ t in Set.Ioc s τ_sub, (C_ray1 * (H.M_V (V_ray t) * dV_fn t) +
            C_ray1 * (du_fn t + dV_fn t) + 5 * G_dg (α_ray t)) := by
        refine setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun t ht => ?_
        have hbig := hz_in_big t (hIcc_Ioc ⟨ht.1.le, ht.2⟩)
        have hsb := hstrip (Φ (α_ray t)) hbig.1 hbig.2.1 hbig.2.2
        have hd1_le : |pderiv4 1 H.Ω_ch (Φ (α_ray t))| +
            screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (Φ (α_ray t))) ≤
            C_K * H.M_V (Φ (α_ray t) 1) := by
          have h7 := hsb.2.2.2.2.2.2.2
          have nn2 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) (Φ (α_ray t))) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          have nn3 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) (Φ (α_ray t))) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith only [h7, nn2, nn3]
        dsimp [φ_bb', φ_bb, du_fn, dV_fn, V_ray]
        rw [abs_neg, ← mul_assoc]
        exact pderiv0_bbar_doubleNull_bound4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth
          hΦ_inv_smooth (fun q μ ν => cMetricInChart4_symm g_ext fc.c q μ ν)
          (fun a b q hq => fc.hM_near q (hU_ball hq) a b) hpull_metric hpos_time
          hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn (hmem_ray t (hIcc_Ioo ⟨ht.1.le, ht.2⟩))
          hbig.2.1 ⟨hsb.1, hsb.2.1⟩ hsb.2.2.1 hsb.2.2.2.2.2.2.1 hd1_le
      have hsum_uv : IntegrableOn (fun t => du_fn t + dV_fn t) (Set.Ioc s τ_sub) volume :=
        hdu_int.1.add hdV_int.1
      have h0_int : IntegrableOn (fun t => C_ray1 * (H.M_V (V_ray t) * dV_fn t))
          (Set.Ioc s τ_sub) volume := hMV_int.1.const_mul C_ray1
      have h1_int : IntegrableOn (fun t => C_ray1 * (du_fn t + dV_fn t))
          (Set.Ioc s τ_sub) volume := hsum_uv.const_mul C_ray1
      have h01_int : IntegrableOn
          (fun t => C_ray1 * (H.M_V (V_ray t) * dV_fn t) + C_ray1 * (du_fn t + dV_fn t))
          (Set.Ioc s τ_sub) volume := h0_int.add h1_int
      have h2_int : IntegrableOn (fun t => 5 * G_dg (α_ray t)) (Set.Ioc s τ_sub) volume :=
        hG_int.1.const_mul 5
      rw [integral_add h01_int h2_int, integral_add h0_int h1_int,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_add hdu_int.1 hdV_int.1] at hle_int
      have hm0 := mul_le_mul_of_nonneg_left hMV_int.2 hC_ray1_pos.le
      have hm1 := mul_le_mul_of_nonneg_left (add_le_add hdu_int.2 hdV_int.2) hC_ray1_pos.le
      have hm2 := hG_int.2
      dsimp [M_exp]
      linarith only [hle_int, hm0, hm1, hm2]
    have hbt_ratio := log_ratio_bounds_of_deriv_on_Icc4 hs.2
      (fun t ht => hbt_pos _ (hmem_ray t (hIcc_Ioo ht))) hbt_d hbt'_c hbt_log_int
    have hbb_ratio := log_ratio_bounds_of_deriv_on_Icc4 hs.2
      (fun t ht => hbbar_pos _ (hmem_ray t (hIcc_Ioo ht))) hbb_d hbb'_c hbb_log_int
    have hbt_s_lo : bt_i_lo * Real.exp (-M_exp) ≤ bt_fn y :=
      (mul_le_mul_of_nonneg_right hbt_init.1 (Real.exp_pos _).le).trans hbt_ratio.1
    have hbt_s_hi : bt_fn y ≤ bt_i_hi * Real.exp M_exp :=
      hbt_ratio.2.trans (mul_le_mul_of_nonneg_right hbt_init.2.1 (Real.exp_pos _).le)
    have hbb_s_lo : b_bar_min ≤ bbar_fn y :=
      (mul_le_mul_of_nonneg_right hbt_init.2.2.1 (Real.exp_pos _).le).trans hbb_ratio.1
    have hbb_s_hi : bbar_fn y ≤ b_bar_max :=
      hbb_ratio.2.trans (mul_le_mul_of_nonneg_right hbt_init.2.2.2 (Real.exp_pos _).le)
    have hbig_s := hz_in_big s hs
    have hsb_s := hstrip (Φ y) hbig_s.1 hbig_s.2.1 hbig_s.2.2
    have hΩ_s_pos : 0 < H.Ω_ch (Φ y) := lt_of_lt_of_le hΩ_lo_pos hsb_s.1
    have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
    have hb_s_lo : b_min ≤ pderiv4 0 (fun w => Φ w 1) y := by
      dsimp [b_min]
      rw [div_le_iff₀ (by positivity)]
      have hsq : (H.Ω_ch (Φ y)) ^ 2 ≤ Ω_hi ^ 2 := pow_le_pow_left₀ hΩ_s_pos.le hsb_s.2.1 2
      have hv1_nn := (hpos_time y (hmem_ray s ⟨hs.1, by linarith [hs.2]⟩)).2.le
      calc bt_i_lo * Real.exp (-M_exp) ≤ 2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 1) y := hbt_s_lo
        _ ≤ 2 * Ω_hi ^ 2 * pderiv4 0 (fun w => Φ w 1) y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) hv1_nn
        _ = pderiv4 0 (fun w => Φ w 1) y * (2 * Ω_hi ^ 2) := by ring
    have hb_s_hi : pderiv4 0 (fun w => Φ w 1) y ≤ b_max := by
      dsimp [b_max]
      rw [le_div_iff₀ (by positivity)]
      have hsq : Ω_lo ^ 2 ≤ (H.Ω_ch (Φ y)) ^ 2 := pow_le_pow_left₀ hΩ_lo_pos.le hsb_s.1 2
      have hv1_nn := (hpos_time y (hmem_ray s ⟨hs.1, by linarith [hs.2]⟩)).2.le
      calc pderiv4 0 (fun w => Φ w 1) y * (2 * Ω_lo ^ 2)
          = 2 * Ω_lo ^ 2 * pderiv4 0 (fun w => Φ w 1) y := by ring
        _ ≤ 2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 1) y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) hv1_nn
        _ ≤ bt_i_hi * Real.exp M_exp := hbt_s_hi
    exact ⟨hb_s_lo, hb_s_hi, hbb_s_lo, hbb_s_hi⟩
  have _ : Nonempty (Set.Ioc (0 : ℝ) τ_sub) := ⟨⟨τ_sub, hτ_pos, le_rfl⟩⟩
  have hu_bdd' : BddAbove (Set.range fun s : Set.Ioc (0 : ℝ) τ_sub => u_ray s) :=
    ⟨u_max_K, by rintro _ ⟨s, rfl⟩; exact hu_max_ge _ (hy_strip s.1 s.2).1⟩
  have hV_bdd' : BddAbove (Set.range fun s : Set.Ioc (0 : ℝ) τ_sub => V_ray s) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact (hz_in_big s.1 s.2).2.1.2.le⟩
  let u_lim : ℝ := ⨆ s : Set.Ioc (0 : ℝ) τ_sub, u_ray s
  let V_lim : ℝ := ⨆ s : Set.Ioc (0 : ℝ) τ_sub, V_ray s
  have hu_tend : Filter.Tendsto u_ray (𝓝[>] (0 : ℝ)) (𝓝 u_lim) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨⟨s₀, hs₀⟩, hs₀_gt⟩ := exists_lt_of_lt_ciSup (sub_lt_self u_lim hε)
    filter_upwards [Ioo_mem_nhdsGT hs₀.1] with s hs
    have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) τ_sub := ⟨hs.1, hs.2.le.trans hs₀.2⟩
    have hmono : u_ray s₀ < u_ray s :=
      hu_anti ⟨hs.1, by linarith [hs_Ioc.2]⟩ ⟨hs₀.1, by linarith [hs₀.2]⟩ hs.2
    have hle_sup : u_ray s ≤ u_lim := le_ciSup hu_bdd' ⟨s, hs_Ioc⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [hs₀_gt, hmono], by linarith only [hle_sup, hε]⟩
  have hV_tend_lim : Filter.Tendsto V_ray (𝓝[>] (0 : ℝ)) (𝓝 V_lim) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨⟨s₀, hs₀⟩, hs₀_gt⟩ := exists_lt_of_lt_ciSup (sub_lt_self V_lim hε)
    filter_upwards [Ioo_mem_nhdsGT hs₀.1] with s hs
    have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) τ_sub := ⟨hs.1, hs.2.le.trans hs₀.2⟩
    have hmono : V_ray s₀ < V_ray s :=
      hV_anti ⟨hs.1, by linarith [hs_Ioc.2]⟩ ⟨hs₀.1, by linarith [hs₀.2]⟩ hs.2
    have hle_sup : V_ray s ≤ V_lim := le_ciSup hV_bdd' ⟨s, hs_Ioc⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith only [hs₀_gt, hmono], by linarith only [hle_sup, hε]⟩
  have hu_lim_mem : u_lim ∈ K_u := by
    refine hKu_comp.isClosed.mem_of_tendsto hu_tend ?_
    filter_upwards [Ioc_mem_nhdsGT hτ_pos] with s hs
    exact (hy_strip s hs).1
  have hV_lim_le0 : V_lim ≤ 0 := ciSup_le fun s => (hz_in_big s.1 s.2).2.1.2.le
  have hV_lim_eq0 : V_lim = 0 := by
    by_contra hne0
    have hV_lt0 : V_lim < 0 := lt_of_le_of_ne hV_lim_le0 hne0
    let V_init : ℝ := V_ray τ_sub
    have hV_init_gt : -H.V_0 < V_init := (hz_in_big τ_sub ⟨hτ_pos, le_rfl⟩).2.1.1
    let K_box : Set Vec4 :=
      {z : Vec4 | z 0 ∈ K_u ∧ z 1 ∈ Set.Icc V_init V_lim ∧ (z 2, z 3) ∈ K_ang}
    have hK_box_sub : K_box ⊆ H.c_ch.target := by
      rintro z ⟨hz0, hz1, hz23⟩
      rw [H.htarget_eq]
      exact ⟨hKu_sub hz0, ⟨lt_of_lt_of_le hV_init_gt hz1.1, lt_of_le_of_lt hz1.2 hV_lt0⟩,
        hKang_sub hz23⟩
    have hK_box_comp : IsCompact K_box := by
      obtain ⟨R_u, hR_u⟩ := hKu_comp.isBounded.subset_closedBall 0
      obtain ⟨R_a, hR_a⟩ := hKang_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
      let R_tot : ℝ := |R_u| + |V_init| + |V_lim| + 2 * |R_a| + 1
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have hc0_p : Continuous (fun z : Vec4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
        have hc1_p : Continuous (fun z : Vec4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
        have hc23_p : Continuous (fun z : Vec4 => (z 2, z 3)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous)
        exact (hKu_comp.isClosed.preimage hc0_p).inter
          ((isClosed_Icc.preimage hc1_p).inter (hKang_comp.isClosed.preimage hc23_p))
      · rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨R_tot, fun z ⟨hz0, hz1, hz23⟩ => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h0 : |z 0| ≤ |R_u| := by
          have := hR_u hz0; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
          exact this.trans (le_abs_self _)
        have h1 : |z 1| ≤ |V_init| + |V_lim| := by
          rw [abs_le]
          exact ⟨by linarith [hz1.1, neg_abs_le V_init, abs_nonneg V_lim],
            by linarith [hz1.2, le_abs_self V_lim, abs_nonneg V_init]⟩
        have h23 := hR_a hz23
        simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq,
          Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h23
        have h2 : |z 2| ≤ |R_a| := h23.1.trans (le_abs_self _)
        have h3 : |z 3| ≤ |R_a| := h23.2.trans (le_abs_self _)
        have hnorm : ‖z‖ ≤ |z 0| + |z 1| + |z 2| + |z 3| := by
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          simp only [Fin.sum_univ_four, Real.norm_eq_abs]
          nlinarith only [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3),
            sq_abs (z 0), sq_abs (z 1), sq_abs (z 2), sq_abs (z 3)]
        dsimp [R_tot]; linarith only [h0, h1, h2, h3, hnorm]
    have himg_closed : IsClosed ((ι ∘ H.c_ch.symm) '' K_box) := by
      refine (hK_box_comp.image_of_continuousOn ?_).isClosed
      exact hc0.smooth_emb.continuous.comp_continuousOn
        (H.c_ch.continuousOn_symm.mono hK_box_sub)
    have hseq_tend : Filter.Tendsto
        (fun s : ℝ => fc.c.symm (α_ray s)) (𝓝[>] (0 : ℝ))
        (𝓝 (fc.c.symm (joinTimeSpatial4 (fc.f y') y'))) := by
      have hball0 : joinTimeSpatial4 (fc.f y') y' ∈ Metric.ball (0 : Vec4) fc.R₀ :=
        (fc.hgraph_exit y' (Metric.closedBall_subset_closedBall
          (by linarith [hr_pos, hr_le]) hyK)).1
      have htarg0 : joinTimeSpatial4 (fc.f y') y' ∈ fc.c.target := fc.hball_target hball0
      have hα_tend : Filter.Tendsto α_ray (𝓝[>] (0 : ℝ))
          (𝓝 (joinTimeSpatial4 (fc.f y') y')) := by
        have hc : ContinuousAt α_ray 0 := hα_sm.continuous.continuousAt
        have h0 : α_ray 0 = joinTimeSpatial4 (fc.f y') y' := by simp [α_ray]
        rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (fc.c.continuousOn_symm.continuousAt
        (fc.c.open_target.mem_nhds htarg0)).tendsto.comp hα_tend
    have hmem_lim : fc.c.symm (joinTimeSpatial4 (fc.f y') y') ∈ (ι ∘ H.c_ch.symm) '' K_box := by
      refine himg_closed.mem_of_tendsto hseq_tend ?_
      filter_upwards [Ioc_mem_nhdsGT hτ_pos] with s hs
      have hyU : α_ray s ∈ U_sub := hmem_ray s ⟨hs.1, by linarith [hs.2]⟩
      have hy_cp : α_ray s ∈ cp.target := hU_cp hyU
      have hι_eq : fc.c.symm (α_ray s) = ι (H.c_ch.symm (Φ (α_ray s))) := by
        dsimp [Φ]
        rw [H.c_ch.left_inv (hU_in_H (α_ray s) hyU)]
        exact (pullbackChart4_symm_ι hc0 fc.c fc.hc_atlas fc.x_def hy_cp).symm
      rw [hι_eq]
      refine ⟨Φ (α_ray s), ?_, rfl⟩
      refine ⟨(hy_strip s hs).1, ⟨?_, le_ciSup hV_bdd' ⟨s, hs⟩⟩, (hy_strip s hs).2⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (hV_anti ⟨hs.1, by linarith⟩ ⟨hτ_pos, by linarith⟩ hlt).le
    rcases hmem_lim with ⟨z_b, _, hz_eq⟩
    exact (fc.hgraph_exit y' (Metric.closedBall_subset_closedBall
      (by linarith [hr_pos, hr_le]) hyK)).2 ⟨H.c_ch.symm z_b, hz_eq⟩
  have hV_tend0 : Filter.Tendsto V_ray (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := hV_lim_eq0 ▸ hV_tend_lim
  let M_θ_speed : ℝ := C_K * (b_bar_max / (2 * Ω_lo ^ 2)) +
    (Ω_hi / Real.sqrt γ_lo) * ((b_bar_max / (2 * Ω_lo ^ 2)) + b_max)
  have hθ_lip_s : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → s₂ ≤ τ_sub →
      dist (θ0_ray s₁, θ1_ray s₁) (θ0_ray s₂, θ1_ray s₂) ≤ M_θ_speed * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂
    have hsub_Icc : Set.Icc s₁ s₂ ⊆ Set.Ioc (0 : ℝ) τ_sub :=
      fun s hs => ⟨lt_of_lt_of_le hs₁ hs.1, hs.2.trans hs₂⟩
    have hsub_Ioo : Set.Icc s₁ s₂ ⊆ Set.Ioo (0 : ℝ) (2 * τ_sub) :=
      fun s hs => ⟨lt_of_lt_of_le hs₁ hs.1, by linarith [hs.2, hs₂]⟩
    have hcoord_b : ∀ idx : Fin 2,
        |((if idx = 0 then θ0_ray else θ1_ray) s₂) - ((if idx = 0 then θ0_ray else θ1_ray) s₁)| ≤
          M_θ_speed * (s₂ - s₁) := by
      intro idx
      let f_θ : ℝ → ℝ := if idx = 0 then θ0_ray else θ1_ray
      have hf_d : ∀ s ∈ Set.Icc s₁ s₂,
          HasDerivAt f_θ (-pderiv4 0 (fun w => Φ w (if idx = 0 then 2 else 3)) (α_ray s)) s := by
        intro s hs
        fin_cases idx
        · change HasDerivAt θ0_ray (-pderiv4 0 (fun w => Φ w 2) (α_ray s)) s
          exact hcoord_deriv 2 s (hsub_Ioo hs)
        · change HasDerivAt θ1_ray (-pderiv4 0 (fun w => Φ w 3) (α_ray s)) s
          exact hcoord_deriv 3 s (hsub_Ioo hs)
      have hrate_le : ∀ s ∈ Set.Icc s₁ s₂,
          ‖-pderiv4 0 (fun w => Φ w (if idx = 0 then 2 else 3)) (α_ray s)‖ ≤ M_θ_speed := by
        intro s hs
        have hs_Ioc := hsub_Icc hs
        have hyU := hmem_ray s (hsub_Ioo hs)
        have hbig := hz_in_big s hs_Ioc
        have hsb := hstrip (Φ (α_ray s)) hbig.1 hbig.2.1 hbig.2.2
        have hode_s := hode_bounds s hs_Ioc
        let v_s : Fin 4 → ℝ := fun β => pderiv4 0 (fun w => Φ w β) (α_ray s)
        have hv0_le : v_s 0 ≤ b_bar_max / (2 * Ω_lo ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hΩ_sq : Ω_lo ^ 2 ≤ (H.Ω_ch (Φ (α_ray s))) ^ 2 :=
            pow_le_pow_left₀ hΩ_lo_pos.le hsb.1 2
          calc v_s 0 * (2 * Ω_lo ^ 2) = 2 * Ω_lo ^ 2 * v_s 0 := by ring
            _ ≤ 2 * (H.Ω_ch (Φ (α_ray s))) ^ 2 * v_s 0 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_sq zero_le_two)
                  (hpos_time _ hyU).1.le
            _ ≤ b_bar_max := hode_s.2.2.2
        have hg00_lt : g_chart (α_ray s) 0 0 < 0 := by
          have h0 := (abs_le.mp (fc.hM_near _ (hU_ball hyU) 0 0)).2
          have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
          linarith
        let w_scr : Fin 2 → ℝ := fun a =>
          v_s (if a = 0 then 2 else 3) - H.b_shift (Φ (α_ray s)) a * v_s 0
        have hg00_eq : g_chart (α_ray s) 0 0 =
            -4 * (H.Ω_ch (Φ (α_ray s))) ^ 2 * v_s 0 * v_s 1 +
              ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ (α_ray s)) a b * w_scr a * w_scr b := by
          rw [show g_chart (α_ray s) 0 0 = _ from hpull_metric (α_ray s) hyU 0 0]
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, oneSidedDoubleNullMetricMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue, one_ne_zero]
          dsimp only [v_s, w_scr]
          simp only [↓reduceIte, Fin.isValue, one_ne_zero]
          ring
        have hz_t_s : Φ (α_ray s) ∈ H.c_ch.target := hΦ_targ ⟨α_ray s, hyU, rfl⟩
        have hw_abs := (doubleNull_causal_screen_bounds4 H hz_t_s hΩ_lo_pos ⟨hsb.1, hsb.2.1⟩
          hγ_lo_pos hsb.2.2.1 (hpos_time _ hyU).1 (hpos_time _ hyU).2 (hg00_eq ▸ hg00_lt)).2.1 idx
        have hba_le : |H.b_shift (Φ (α_ray s)) idx| ≤ C_K := by
          have hb01 := hsb.2.2.2.1
          have a0 := abs_nonneg (H.b_shift (Φ (α_ray s)) 0)
          have a1 := abs_nonneg (H.b_shift (Φ (α_ray s)) 1)
          fin_cases idx
          · change |H.b_shift (Φ (α_ray s)) 0| ≤ C_K; linarith only [hb01, a1]
          · change |H.b_shift (Φ (α_ray s)) 1| ≤ C_K; linarith only [hb01, a0]
        rw [Real.norm_eq_abs, abs_neg]
        have htri : |v_s (if idx = 0 then 2 else 3)| ≤
            |w_scr idx| + |H.b_shift (Φ (α_ray s)) idx| * v_s 0 := by
          have h1 := abs_add_le (w_scr idx) (H.b_shift (Φ (α_ray s)) idx * v_s 0)
          dsimp only [w_scr] at h1
          rw [sub_add_cancel, abs_mul, abs_of_pos (hpos_time _ hyU).1] at h1
          exact h1
        have hm1 : |H.b_shift (Φ (α_ray s)) idx| * v_s 0 ≤ C_K * (b_bar_max / (2 * Ω_lo ^ 2)) :=
          mul_le_mul hba_le hv0_le (hpos_time _ hyU).1.le hC_K_nn
        have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
        have hm2 : (Ω_hi / Real.sqrt γ_lo) * (v_s 0 + v_s 1) ≤
            (Ω_hi / Real.sqrt γ_lo) * ((b_bar_max / (2 * Ω_lo ^ 2)) + b_max) :=
          mul_le_mul_of_nonneg_left (add_le_add hv0_le hode_s.2.1) (by positivity)
        dsimp [M_θ_speed, v_s] at *
        linarith only [htri, hw_abs, hm1, hm2]
      simpa [Real.norm_eq_abs] using
        norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s hs => (hf_d s hs).hasDerivWithinAt)
          (fun s hs => hrate_le s ⟨hs.1, hs.2.le⟩) s₂ ⟨hs₁₂, le_rfl⟩
    rw [Prod.dist_eq, max_le_iff]
    have c0 := hcoord_b 0; have c1 := hcoord_b 1
    simp only [↓reduceIte, Fin.isValue, one_ne_zero] at c0 c1
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (θ0_ray s₁), abs_sub_comm (θ1_ray s₁)]
    exact ⟨c0, c1⟩
  have hθ_cauchy : Cauchy (Filter.map (fun s => (θ0_ray s, θ1_ray s)) (𝓝[>] (0 : ℝ))) := by
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hode_τ := hode_bounds τ_sub ⟨hτ_pos, le_rfl⟩
    have hM_nn : 0 ≤ M_θ_speed := by
      have hb_max_nn : 0 ≤ b_max :=
        le_trans (hpos_time _ (hmem_ray τ_sub ⟨hτ_pos, by linarith⟩)).2.le hode_τ.2.1
      have hbb_max_nn : 0 ≤ b_bar_max :=
        le_trans (hbbar_pos _ (hmem_ray τ_sub ⟨hτ_pos, by linarith⟩)).le hode_τ.2.2.2
      have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
      dsimp [M_θ_speed]; positivity
    have hM_pos : 0 < M_θ_speed + 1 := by linarith only [hM_nn]
    let δ_s : ℝ := min τ_sub (ε / (2 * (M_θ_speed + 1)))
    have hδ_s_pos : 0 < δ_s := lt_min hτ_pos (div_pos hε (by positivity))
    refine ⟨(fun s => (θ0_ray s, θ1_ray s)) '' Set.Ioc (0 : ℝ) δ_s,
      Filter.image_mem_map (Ioc_mem_nhdsGT hδ_s_pos), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    rcases le_total s₁ s₂ with hle | hle
    · calc dist (θ0_ray s₁, θ1_ray s₁) (θ0_ray s₂, θ1_ray s₂)
          ≤ M_θ_speed * (s₂ - s₁) := hθ_lip_s s₁ s₂ hs₁.1 hle (hs₂.2.trans (min_le_left _ _))
        _ ≤ (M_θ_speed + 1) * δ_s := by
            have hd1 : s₂ - s₁ ≤ δ_s := by linarith only [hs₁.1, hs₂.2]
            have hd0 : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hle
            exact mul_le_mul (by linarith only : M_θ_speed ≤ M_θ_speed + 1) hd1 hd0 hM_pos.le
        _ ≤ (M_θ_speed + 1) * (ε / (2 * (M_θ_speed + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
        _ = ε / 2 := by field_simp [hM_pos.ne']
        _ < ε := half_lt_self hε
    · rw [dist_comm]
      calc dist (θ0_ray s₂, θ1_ray s₂) (θ0_ray s₁, θ1_ray s₁)
          ≤ M_θ_speed * (s₁ - s₂) := hθ_lip_s s₂ s₁ hs₂.1 hle (hs₁.2.trans (min_le_left _ _))
        _ ≤ (M_θ_speed + 1) * δ_s := by
            have hd1 : s₁ - s₂ ≤ δ_s := by linarith only [hs₂.1, hs₁.2]
            have hd0 : 0 ≤ s₁ - s₂ := sub_nonneg.mpr hle
            exact mul_le_mul (by linarith only : M_θ_speed ≤ M_θ_speed + 1) hd1 hd0 hM_pos.le
        _ ≤ (M_θ_speed + 1) * (ε / (2 * (M_θ_speed + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
        _ = ε / 2 := by field_simp [hM_pos.ne']
        _ < ε := half_lt_self hε
  obtain ⟨θ_lim, hθ_tend⟩ := cauchy_map_iff_exists_tendsto.mp hθ_cauchy
  have hθ_lim_mem : θ_lim ∈ K_ang := by
    refine hKang_comp.isClosed.mem_of_tendsto hθ_tend ?_
    filter_upwards [Ioc_mem_nhdsGT hτ_pos] with s hs
    exact (hy_strip s hs).2
  exact ⟨hode_bounds, u_lim, θ_lim, hu_lim_mem, hθ_lim_mem, hu_tend, hθ_tend, hV_tend0⟩

/-- **Localized Positive-Measure Cauchy-Horizon Crossing Tube (`exists_localized_crossing_tube4`):**
Given an open sub-collar `U_sub = underGraphCollar4 fc.f r_sub (2 * τ_sub)` mapping into
`H.c_ch.source` and a positive-measure subset `E₀ ⊆ ball 0 (r_sub / 2)` whose vertical rays stay in
`K_u × K_ang` (`K_u ⊆ H.I_u`, `K_ang ⊆ H.W_ang` compact), Tonelli's theorem on `∂g_chart ∈ L¹`,
the second-partial Koszul ray identities for `2 Ω² ∂_t V` and `2 Ω² ∂_t u`, compactness exit
`V → 0⁻`, and box pigeonholing yield a localized center `(u_0, θ_0)`, small radii `(δ_u, δ_θ)` with
`32 * (1 + C_K) * δ_u ≤ min δ_θ (1 / 4)`, a terminal window `τ_small ∈ (0, τ_sub]`, a common late
level `V_late ∈ (0, H.V_0)`, and a measurable positive-measure subset `E₃ ⊆ E₀` with uniform two-sided
velocity bounds and `V → 0⁻`. -/
theorem exists_localized_crossing_tube4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext} {p : ℝ}
    (h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ fc.r)
    (hτ_pos : 0 < τ_sub) (hτ_le : τ_sub ≤ fc.τ₀)
    (hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source)
    {K_u : Set ℝ} (hKu_comp : IsCompact K_u) (hKu_sub : K_u ⊆ H.I_u)
    {K_ang : Set (ℝ × ℝ)} (hKang_comp : IsCompact K_ang) (hKang_sub : K_ang ⊆ H.W_ang)
    {E₀ : Set Vec3} (hE₀_meas : MeasurableSet E₀)
    (hE₀_sub : E₀ ⊆ Metric.ball (0 : Vec3) (r_sub / 2))
    (hE₀_pos : 0 < volume E₀)
    (hE₀_strip : ∀ y' ∈ E₀, ∀ s ∈ Set.Ioc (0 : ℝ) τ_sub,
      let z := H.c_ch ((pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm
        (joinTimeSpatial4 (fc.f y' - s) y'))
      z 0 ∈ K_u ∧ (z 2, z 3) ∈ K_ang) :
    let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
    let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
    ∃ (u_0 : ℝ) (θ_0 : ℝ × ℝ)
      (δ_u δ_θ τ_small V_late b_min b_max b_bar_min b_bar_max : ℝ)
      (Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ) (E₃ : Set Vec3),
      0 < δ_u ∧ 0 < δ_θ ∧ 0 < τ_small ∧ τ_small ≤ τ_sub ∧
      0 < V_late ∧ V_late < H.V_0 ∧
      Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ H.I_u ∧
      Metric.closedBall θ_0 (4 * δ_θ) ⊆ H.W_ang ∧
      0 < Ω_lo ∧ Ω_lo ≤ Ω_hi ∧ 0 < γ_lo ∧ γ_lo ≤ γ_hi ∧ 0 ≤ C_K ∧
      32 * (1 + C_K) * δ_u ≤ min δ_θ (1 / 4) ∧
      (∀ z : Vec4,
        z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
        z 1 ∈ Set.Ioo (-H.V_0) 0 →
        (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
          Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
          (∀ v : Fin 2 → ℝ,
            γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
            ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
          (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
          (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
          (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
          ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
              |pderiv4 2 (fun w => H.b_shift w a) z| +
              |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) ∧
          (|pderiv4 1 H.Ω_ch z| +
            screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
            screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
            screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
              C_K * H.M_V (z 1)) ∧
          (screenMatAbsSum2
              (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
                H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
                H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
              C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z)))) ∧
      0 < b_min ∧ b_min ≤ b_max ∧ 0 < b_bar_min ∧ b_bar_min ≤ b_bar_max ∧
      MeasurableSet E₃ ∧ E₃ ⊆ E₀ ∧ 0 < volume E₃ ∧ volume E₃ < ⊤ ∧
      (∀ y' ∈ E₃,
        (∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
          let y := joinTimeSpatial4 (fc.f y' - s) y'
          let z := Φ y
          z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ ∧
          b_min ≤ pderiv4 0 (fun w => Φ w 1) y ∧ pderiv4 0 (fun w => Φ w 1) y ≤ b_max ∧
          b_bar_min ≤ 2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 0) y ∧
          2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 0) y ≤ b_bar_max) ∧
        Φ (joinTimeSpatial4 (fc.f y' - τ_small) y') 1 ≤ -V_late ∧
        Filter.Tendsto (fun s : ℝ => Φ (joinTimeSpatial4 (fc.f y' - s) y') 1)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) := by
  intro cp Φ
  classical
  let U_sub := underGraphCollar4 fc.f r_sub (2 * τ_sub)
  let K_col := closedUnderGraphCollar4 fc.f fc.r (2 * fc.τ₀)
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨lt_of_lt_of_le h1 hr_le, by linarith, h3⟩
  have hUK : U_sub ⊆ K_col :=
    hU_sub_col.trans (underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀))
  have hK_comp : IsCompact K_col :=
    isCompact_closedUnderGraphCollar4 fc.hf_lip.continuous fc.r (2 * fc.τ₀)
  have hU_ball : U_sub ⊆ Metric.ball (0 : Vec4) fc.R₀ := hUK.trans fc.hK_ball
  have hK_target : K_col ⊆ fc.c.target := fc.hK_ball.trans fc.hball_target
  obtain ⟨_hΦ_open, hΦ_targ, _hΦ_inj, _hΦ_left, _hΦ_right,
      hΦ_smooth, _hΦ_inv_smooth, _hpull_metric, hpos_time⟩ :=
    transition_metric_pullback4 H h_w1p.toC0 fc hU_open hU_sub_col hU_in_H
  have hE₀_ne : E₀.Nonempty := MeasureTheory.nonempty_of_measure_ne_zero hE₀_pos.ne'
  obtain ⟨y'₀, hy'₀⟩ := hE₀_ne
  have hKu_ne : K_u.Nonempty := ⟨_, (hE₀_strip y'₀ hy'₀ τ_sub ⟨hτ_pos, le_rfl⟩).1⟩
  obtain ⟨η_u, hη_u_pos, hKu_big_sub⟩ :=
    hKu_comp.exists_cthickening_subset_open H.hI_u_open hKu_sub
  obtain ⟨η_θ, hη_θ_pos, hKang_big_sub⟩ :=
    hKang_comp.exists_cthickening_subset_open H.hW_ang_open hKang_sub
  let K_u_big : Set ℝ := Metric.cthickening η_u K_u
  let K_ang_big : Set (ℝ × ℝ) := Metric.cthickening η_θ K_ang
  obtain ⟨Ω_lo, Ω_hi, γ_lo, γ_hi, C_K,
      hΩ_lo_pos, hΩ_lh, hγ_lo_pos, hγ_lh, hC_K_nn, hstrip⟩ :=
    H.hstrip_bounds K_u_big K_ang_big hKu_comp.cthickening hKu_big_sub
      hKang_comp.cthickening hKang_big_sub
  let δ_θ : ℝ := η_θ / 8
  have hδ_θ_pos : 0 < δ_θ := by dsimp [δ_θ]; positivity
  let δ_u : ℝ := min (η_u / 8) (min δ_θ (1 / 4) / (32 * (1 + C_K)))
  have hδ_u_pos : 0 < δ_u := by
    dsimp [δ_u]
    refine lt_min (by positivity) (div_pos (lt_min hδ_θ_pos (by norm_num)) (by positivity))
  have hsmall_δu : 32 * (1 + C_K) * δ_u ≤ min δ_θ (1 / 4) := by
    have hle : δ_u ≤ min δ_θ (1 / 4) / (32 * (1 + C_K)) := min_le_right _ _
    calc
      32 * (1 + C_K) * δ_u ≤ 32 * (1 + C_K) * (min δ_θ (1 / 4) / (32 * (1 + C_K))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = min δ_θ (1 / 4) := mul_div_cancel₀ _ (by positivity)
  obtain ⟨u_min_K, hu_min_K, hu_min_le⟩ := hKu_comp.exists_isMinOn hKu_ne continuousOn_id
  obtain ⟨u_max_K, hu_max_K, hu_max_ge⟩ := hKu_comp.exists_isMaxOn hKu_ne continuousOn_id
  have hKu_diam : ∀ u₁ ∈ K_u, ∀ u₂ ∈ K_u, u₂ - u₁ ≤ u_max_K - u_min_K := fun u₁ hu₁ u₂ hu₂ =>
    sub_le_sub (isMaxOn_iff.mp hu_max_ge u₂ hu₂) (isMinOn_iff.mp hu_min_le u₁ hu₁)
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext fc.c
  have hU_cp : U_sub ⊆ cp.target := fun y hy =>
    ⟨fc.hball_target (hU_ball hy), fc.hU_range (hU_sub_col hy)⟩
  have hg_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) U_sub :=
    fun μ ν => cMetricInChart4_contDiffOn_range h_w1p.toC0 fc.c fc.hc_atlas fc.x_def hU_open hU_cp μ ν
  obtain ⟨D_w, hD_lp_K, hD_weak⟩ := h_w1p.weak_w1p fc.c fc.hc_atlas
  let : IsFiniteMeasure (volume.restrict U_sub) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hUK) hK_comp.measure_lt_top⟩
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hdg_l1 : ∀ σ μ ν : Fin 4,
      Integrable (pderiv4 σ (fun z => g_chart z μ ν)) (volume.restrict U_sub) := by
    intro σ μ ν
    have hD_U : MemLp (D_w σ μ ν) (ENNReal.ofReal p) (volume.restrict U_sub) :=
      (hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := weakDeriv_ae_eq_pderiv4_on_open σ hU_open (hUK.trans hK_target)
      ((hg_smooth μ ν).of_le hle1)
      (fun K hKc hKU => by
        let : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hKc.measure_lt_top]⟩
        exact ((hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure
          (Measure.restrict_mono (hKU.trans hUK) le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p))
      (fun φ hφ_sm hφ_supp hφ_ts => hD_weak φ hφ_sm hφ_supp hφ_ts σ μ ν)
    have hdg_lp : MemLp (pderiv4 σ (fun z => g_chart z μ ν)) (ENNReal.ofReal p)
        (volume.restrict U_sub) := by
      refine (memLp_congr_ae ?_).mp hD_U
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      exact hae
    exact hdg_lp.integrable (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p)
  let G_dg : Vec4 → ℝ := chartMetricDerivSum4 g_chart
  have hG_dg_cont : ContinuousOn G_dg U_sub :=
    continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_finsetSum Finset.univ fun μ _ =>
        continuousOn_finsetSum Finset.univ fun ν _ =>
          (contDiffOn_pderiv4_top σ hU_open (hg_smooth μ ν)).continuousOn.abs
  have hG_dg_int : Integrable G_dg (volume.restrict U_sub) :=
    integrable_finsetSum Finset.univ fun σ _ =>
      integrable_finsetSum Finset.univ fun μ _ =>
        integrable_finsetSum Finset.univ fun ν _ => (hdg_l1 σ μ ν).norm
  have hf_meas : Measurable fc.f := fc.hf_lip.continuous.measurable
  let e_sh := graphShearEquiv4 fc.f hf_meas
  let B_half : Set Vec3 := Metric.ball (0 : Vec3) (r_sub / 2)
  let S_half : Set (ℝ × Vec3) := Set.Ioc (0 : ℝ) τ_sub ×ˢ B_half
  have hS_half_meas : MeasurableSet S_half := measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hsub_half : e_sh '' S_half ⊆ U_sub := by
    rintro _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [e_sh, graphShearEquiv4_apply, dist_zero_right]; linarith
    · simp [e_sh, graphShearEquiv4_apply]; linarith [hs.1, hs.2]
    · simp [e_sh, graphShearEquiv4_apply]; linarith [hs.1]
  have hG_pull_l1 : Integrable (G_dg ∘ e_sh) (volume.restrict S_half) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_comp_graphShearEquiv4 hf_meas hS_half_meas hU_open.measurableSet hsub_half
      (memLp_one_iff_integrable.mpr hG_dg_int)
  let S_open_half : Set (ℝ × Vec3) := Set.Ioo (0 : ℝ) (3 * τ_sub / 2) ×ˢ B_half
  have hS_oh_open : IsOpen S_open_half := isOpen_Ioo.prod Metric.isOpen_ball
  have hsub_oh : ∀ p_pair ∈ S_open_half,
      joinTimeSpatial4 (fc.f p_pair.2 - p_pair.1) p_pair.2 ∈ U_sub := by
    rintro ⟨s, y'⟩ ⟨hs, hy'⟩
    rw [Metric.mem_ball, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [dist_zero_right]; linarith
    · simp; linarith [hs.1, hs.2]
    · simp; linarith [hs.1]
  have hcont_oh : ContinuousOn
      (fun p_pair : ℝ × Vec3 => G_dg (joinTimeSpatial4 (fc.f p_pair.2 - p_pair.1) p_pair.2))
      S_open_half :=
    hG_dg_cont.comp
      (continuous_joinTimeSpatial4.comp
        (((fc.hf_lip.continuous.comp continuous_snd).sub continuous_fst).prodMk
          continuous_snd)).continuousOn
      hsub_oh
  let G_borel : ℝ × Vec3 → ℝ≥0∞ :=
    S_open_half.indicator (fun p_pair =>
      ENNReal.ofReal (G_dg (joinTimeSpatial4 (fc.f p_pair.2 - p_pair.1) p_pair.2)))
  have hG_borel_meas : Measurable G_borel := by
    refine measurable_of_isOpen fun O hO => ?_
    let g_real : ℝ × Vec3 → ℝ := fun p_pair =>
      G_dg (joinTimeSpatial4 (fc.f p_pair.2 - p_pair.1) p_pair.2)
    have hg_enn : ContinuousOn (fun p_pair => ENNReal.ofReal (g_real p_pair)) S_open_half :=
      ENNReal.continuous_ofReal.comp_continuousOn hcont_oh
    have hopen_part : IsOpen (S_open_half ∩ (fun p_pair => ENNReal.ofReal (g_real p_pair)) ⁻¹' O) :=
      hg_enn.isOpen_inter_preimage hS_oh_open hO
    have hpre : G_borel ⁻¹' O =
        (S_open_half ∩ (fun p_pair => ENNReal.ofReal (g_real p_pair)) ⁻¹' O) ∪
          (if (0 : ℝ≥0∞) ∈ O then S_open_halfᶜ else ∅) := by
      ext p_pair
      by_cases hp : p_pair ∈ S_open_half <;> by_cases h0 : (0 : ℝ≥0∞) ∈ O <;>
        simp [G_borel, g_real, hp, h0]
    rw [hpre]
    refine hopen_part.measurableSet.union ?_
    by_cases h0 : (0 : ℝ≥0∞) ∈ O
    · simp only [h0, ↓reduceIte]; exact hS_oh_open.measurableSet.compl
    · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty
  let I_borel : Vec3 → ℝ≥0∞ := fun y' => ∫⁻ s in Set.Ioc (0 : ℝ) τ_sub, G_borel (s, y')
  have hI_borel_meas : Measurable I_borel := hG_borel_meas.lintegral_prod_left'
  have hI_borel_lt : (∫⁻ y' in B_half, I_borel y') < ⊤ := by
    dsimp [I_borel]
    rw [← lintegral_prod_symm _ hG_borel_meas.aemeasurable, Measure.prod_restrict]
    calc ∫⁻ p_pair in S_half, G_borel p_pair
        = ∫⁻ p_pair in S_half, ‖(G_dg ∘ e_sh) p_pair‖ₑ := by
          refine setLIntegral_congr_fun hS_half_meas fun p_pair hp => ?_
          rcases p_pair with ⟨s, y'⟩
          have hp_oh : (s, y') ∈ S_open_half := ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
          rw [show G_borel (s, y') = ENNReal.ofReal (G_dg (joinTimeSpatial4 (fc.f y' - s) y')) from
            Set.indicator_of_mem hp_oh _]
          dsimp only [Function.comp_apply, e_sh]
          rw [graphShearEquiv4_apply, Real.enorm_eq_ofReal (chartMetricDerivSum4_nonneg g_chart _)]
      _ < ⊤ := hG_pull_l1.2
  have hae_fin : ∀ᵐ y' ∂(volume.restrict B_half), I_borel y' < ⊤ :=
    ae_lt_top hI_borel_meas hI_borel_lt.ne
  have hfin_pos : 0 < volume (E₀ ∩ {y' : Vec3 | I_borel y' < ⊤}) := by
    have hnull : volume (B_half \ {y' : Vec3 | I_borel y' < ⊤}) = 0 := by
      rw [ae_iff, Measure.restrict_apply'] at hae_fin
      · have hset : B_half \ {y' : Vec3 | I_borel y' < ⊤} =
            {a : Vec3 | ¬ I_borel a < ⊤} ∩ B_half := by
          ext a; simp [and_comm]
        rw [hset]; simpa [lt_top_iff_ne_top] using hae_fin
      · exact Metric.isOpen_ball.measurableSet
    have hsub_diff : E₀ \ {y' : Vec3 | I_borel y' < ⊤} ⊆ B_half \ {y' : Vec3 | I_borel y' < ⊤} :=
      fun _ hx => ⟨hE₀_sub hx.1, hx.2⟩
    have hnull_E : volume (E₀ \ {y' : Vec3 | I_borel y' < ⊤}) = 0 :=
      le_antisymm ((measure_mono hsub_diff).trans hnull.le) zero_le
    have hunion : E₀ = (E₀ ∩ {y' : Vec3 | I_borel y' < ⊤}) ∪
        (E₀ \ {y' : Vec3 | I_borel y' < ⊤}) := (Set.inter_union_sdiff _ _).symm
    have hle : volume E₀ ≤ volume (E₀ ∩ {y' : Vec3 | I_borel y' < ⊤}) +
        volume (E₀ \ {y' : Vec3 | I_borel y' < ⊤}) :=
      calc volume E₀
          = volume ((E₀ ∩ {y' : Vec3 | I_borel y' < ⊤}) ∪ (E₀ \ {y' : Vec3 | I_borel y' < ⊤})) :=
            congrArg volume hunion
        _ ≤ volume (E₀ ∩ {y' : Vec3 | I_borel y' < ⊤}) +
            volume (E₀ \ {y' : Vec3 | I_borel y' < ⊤}) := measure_union_le _ _
    rw [hnull_E, add_zero] at hle
    exact lt_of_lt_of_le hE₀_pos hle
  have hex_N : ∃ N : ℕ, 0 < volume (E₀ ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)}) := by
    by_contra hall0
    push Not at hall0
    have hcov : E₀ ∩ {y' : Vec3 | I_borel y' < ⊤} ⊆
        ⋃ N : ℕ, (E₀ ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)}) := by
      rintro y' ⟨hyE, hy_lt⟩
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hy_lt.ne
      exact Set.mem_iUnion.mpr ⟨N, hyE, hN.le⟩
    have hzero : volume (⋃ N : ℕ, (E₀ ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)})) = 0 :=
      measure_iUnion_null fun N => le_antisymm (hall0 N) zero_le
    exact hfin_pos.ne' (le_antisymm ((measure_mono hcov).trans hzero.le) zero_le)
  obtain ⟨N_dg, hN_pos⟩ := hex_N
  let E₁ : Set Vec3 := E₀ ∩ {y' : Vec3 | I_borel y' ≤ (N_dg : ℝ≥0∞)}
  have hE₁_meas : MeasurableSet E₁ :=
    hE₀_meas.inter (measurableSet_le hI_borel_meas measurable_const)
  have hE₁_sub_E₀ : E₁ ⊆ E₀ := Set.inter_subset_left
  have hE₁_sub_B : E₁ ⊆ B_half := hE₁_sub_E₀.trans hE₀_sub
  let K_sp : Set Vec3 := Metric.closedBall (0 : Vec3) (r_sub / 2)
  have hK_sp_comp : IsCompact K_sp := isCompact_closedBall 0 (r_sub / 2)
  have hK_sp_ne : K_sp.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  let Φ_init : Vec3 → Vec4 := fun y' => joinTimeSpatial4 (fc.f y' - τ_sub) y'
  have hΦ_init_cont : Continuous Φ_init :=
    continuous_joinTimeSpatial4.comp ((fc.hf_lip.continuous.sub continuous_const).prodMk continuous_id)
  have hΦ_init_U : ∀ y' ∈ K_sp, Φ_init y' ∈ U_sub := by
    intro y' hy'
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [Φ_init, dist_zero_right]; linarith
    · simp [Φ_init]; linarith
    · simp [Φ_init]; linarith
  let bt_fn : Vec4 → ℝ := fun y => 2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 1) y
  let bbar_fn : Vec4 → ℝ := fun y => 2 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun w => Φ w 0) y
  have hΩΦ_c : ContinuousOn (fun y => H.Ω_ch (Φ y)) U_sub :=
    H.hΩ_smooth.continuousOn.comp hΦ_smooth.continuousOn (fun y hy => hΦ_targ ⟨y, hy, rfl⟩)
  have hdΦ_c : ∀ a α : Fin 4, ContinuousOn (fun y => pderiv4 a (fun w => Φ w α) y) U_sub :=
    fun a α => (contDiffOn_pderiv4_top a hU_open
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hΦ_smooth)).continuousOn
  have hbt_cont : ContinuousOn bt_fn U_sub :=
    ((continuousOn_const.mul (hΩΦ_c.pow 2)).mul (hdΦ_c 0 1))
  have hbbar_cont : ContinuousOn bbar_fn U_sub :=
    ((continuousOn_const.mul (hΩΦ_c.pow 2)).mul (hdΦ_c 0 0))
  have hbt_pos : ∀ y ∈ U_sub, 0 < bt_fn y := fun y hy =>
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (H.Ω_ch_pos (hΦ_targ ⟨y, hy, rfl⟩))))
      (hpos_time y hy).2
  have hbbar_pos : ∀ y ∈ U_sub, 0 < bbar_fn y := fun y hy =>
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (H.Ω_ch_pos (hΦ_targ ⟨y, hy, rfl⟩))))
      (hpos_time y hy).1
  obtain ⟨y_btmin, hy_btmin, hbt_min⟩ :=
    hK_sp_comp.exists_isMinOn hK_sp_ne (hbt_cont.comp hΦ_init_cont.continuousOn hΦ_init_U)
  obtain ⟨y_btmax, hy_btmax, hbt_max⟩ :=
    hK_sp_comp.exists_isMaxOn hK_sp_ne (hbt_cont.comp hΦ_init_cont.continuousOn hΦ_init_U)
  obtain ⟨y_bbmin, hy_bbmin, hbb_min⟩ :=
    hK_sp_comp.exists_isMinOn hK_sp_ne (hbbar_cont.comp hΦ_init_cont.continuousOn hΦ_init_U)
  obtain ⟨y_bbmax, hy_bbmax, hbb_max⟩ :=
    hK_sp_comp.exists_isMaxOn hK_sp_ne (hbbar_cont.comp hΦ_init_cont.continuousOn hΦ_init_U)
  let bt_i_lo : ℝ := bt_fn (Φ_init y_btmin)
  let bt_i_hi : ℝ := bt_fn (Φ_init y_btmax)
  let bb_i_lo : ℝ := bbar_fn (Φ_init y_bbmin)
  let bb_i_hi : ℝ := bbar_fn (Φ_init y_bbmax)
  have hbt_i_pos : 0 < bt_i_lo := hbt_pos _ (hΦ_init_U y_btmin hy_btmin)
  have hbb_i_pos : 0 < bb_i_lo := hbbar_pos _ (hΦ_init_U y_bbmin hy_bbmin)
  have hbt_i_le : bt_i_lo ≤ bt_i_hi := isMinOn_iff.mp hbt_min y_btmax hy_btmax
  have hbb_i_le : bb_i_lo ≤ bb_i_hi := isMinOn_iff.mp hbb_min y_bbmax hy_bbmax
  let I_MV : ℝ := ∫ v in Set.Ioo (-H.V_0) 0, H.M_V v
  have hI_MV_nn : 0 ≤ I_MV :=
    setIntegral_nonneg measurableSet_Ioo fun v hv => le_trans zero_le_one (H.hM_V_ge_one v hv)
  let C_ray1 : ℝ := doubleNullRayConst4 C_K Ω_hi Ω_lo γ_hi γ_lo
  have hC_ray1_pos : 0 < C_ray1 :=
    (doubleNullRayConst4_bounds hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn).1
  let M_exp : ℝ := 5 * (N_dg : ℝ) + C_ray1 * I_MV + C_ray1 * ((u_max_K - u_min_K) + H.V_0)
  have hM_exp_nn : 0 ≤ M_exp := by
    have hdiam_nn : 0 ≤ u_max_K - u_min_K :=
      sub_nonneg.mpr (isMinOn_iff.mp hu_min_le u_max_K hu_max_K)
    have : 0 ≤ H.V_0 := H.hV_0_pos.le
    dsimp [M_exp]; positivity
  let bt_lo : ℝ := bt_i_lo * Real.exp (-M_exp)
  let bt_hi : ℝ := bt_i_hi * Real.exp M_exp
  let b_bar_min : ℝ := bb_i_lo * Real.exp (-M_exp)
  let b_bar_max : ℝ := bb_i_hi * Real.exp M_exp
  let b_min : ℝ := bt_lo / (2 * Ω_hi ^ 2)
  let b_max : ℝ := bt_hi / (2 * Ω_lo ^ 2)
  have hbt_lo_pos : 0 < bt_lo := mul_pos hbt_i_pos (Real.exp_pos _)
  have hbt_lh : bt_lo ≤ bt_hi :=
    mul_le_mul hbt_i_le (Real.exp_le_exp.mpr (by linarith only [hM_exp_nn])) (Real.exp_pos _).le
      (lt_of_lt_of_le hbt_i_pos hbt_i_le).le
  have hb_bar_min_pos : 0 < b_bar_min := mul_pos hbb_i_pos (Real.exp_pos _)
  have hb_bar_lh : b_bar_min ≤ b_bar_max :=
    mul_le_mul hbb_i_le (Real.exp_le_exp.mpr (by linarith only [hM_exp_nn])) (Real.exp_pos _).le
      (lt_of_lt_of_le hbb_i_pos hbb_i_le).le
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hb_min_pos : 0 < b_min := div_pos hbt_lo_pos (by positivity)
  have hb_lh : b_min ≤ b_max := by
    dsimp [b_min, b_max]
    exact div_le_div₀ (lt_of_lt_of_le hbt_lo_pos hbt_lh).le hbt_lh (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lh 2) zero_le_two)
  have hray_E₁ : ∀ y' ∈ E₁,
      (∀ s ∈ Set.Ioc (0 : ℝ) τ_sub,
        let y := joinTimeSpatial4 (fc.f y' - s) y'
        b_min ≤ pderiv4 0 (fun w => Φ w 1) y ∧ pderiv4 0 (fun w => Φ w 1) y ≤ b_max ∧
        b_bar_min ≤ bbar_fn y ∧ bbar_fn y ≤ b_bar_max) ∧
      (∃ u_lim : ℝ, ∃ θ_lim : ℝ × ℝ,
        u_lim ∈ K_u ∧ θ_lim ∈ K_ang ∧
        Filter.Tendsto (fun s : ℝ => Φ (joinTimeSpatial4 (fc.f y' - s) y') 0)
          (𝓝[>] (0 : ℝ)) (𝓝 u_lim) ∧
        Filter.Tendsto (fun s : ℝ =>
            (Φ (joinTimeSpatial4 (fc.f y' - s) y') 2, Φ (joinTimeSpatial4 (fc.f y' - s) y') 3))
          (𝓝[>] (0 : ℝ)) (𝓝 θ_lim) ∧
        Filter.Tendsto (fun s : ℝ => Φ (joinTimeSpatial4 (fc.f y' - s) y') 1)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) := by
    intro y' hyE₁
    have hyE₀ : y' ∈ E₀ := hE₁_sub_E₀ hyE₁
    have hyB : y' ∈ B_half := hE₁_sub_B hyE₁
    have hyK : y' ∈ K_sp := Metric.ball_subset_closedBall hyB
    have hI_le : (∫⁻ s in Set.Ioc (0 : ℝ) τ_sub,
        ENNReal.ofReal (G_dg (joinTimeSpatial4 (fc.f y' - s) y'))) ≤ (N_dg : ℝ≥0∞) := by
      have heq : (∫⁻ s in Set.Ioc (0 : ℝ) τ_sub,
          ENNReal.ofReal (G_dg (joinTimeSpatial4 (fc.f y' - s) y'))) = I_borel y' := by
        dsimp [I_borel]
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hp_oh : (s, y') ∈ S_open_half := ⟨⟨hs.1, by linarith [hs.2]⟩, hyB⟩
        simp [G_borel, Set.indicator_of_mem hp_oh]
      rw [heq]; exact hyE₁.2
    exact verticalRay_bounds_and_exit4 H h_w1p.toC0 fc hr_pos hr_le hτ_pos hτ_le hU_in_H
      hKu_comp hKu_sub (Metric.self_subset_cthickening _) (isMaxOn_iff.mp hu_max_ge) hKu_diam
      hKang_comp hKang_sub (Metric.self_subset_cthickening _)
      hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      (fun z hz0 hz1 hz23 =>
        let hs := hstrip z hz0 hz1 hz23
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
          hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩)
      hyB (hE₀_strip y' hyE₀) hI_le
      ⟨isMinOn_iff.mp hbt_min y' hyK, isMaxOn_iff.mp hbt_max y' hyK,
        isMinOn_iff.mp hbb_min y' hyK, isMaxOn_iff.mp hbb_max y' hyK⟩
  let r_box : ℝ := min (δ_u / 2) (δ_θ / 2)
  have hr_box_pos : 0 < r_box := lt_min (half_pos hδ_u_pos) (half_pos hδ_θ_pos)
  have hprod_comp : IsCompact (K_u ×ˢ K_ang) := hKu_comp.prod hKang_comp
  obtain ⟨centers, hcenters_sub, hcenters_fin, hcenters_cov⟩ :=
    hprod_comp.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball)
      (fun p hp => Set.mem_biUnion hp (Metric.mem_ball_self hr_box_pos))
  let τ_seq : ℕ → ℝ := fun m => τ_sub / ((m : ℝ) + 1)
  let V_seq : ℕ → ℝ := fun k => min (H.V_0 / 2) (1 / ((k : ℝ) + 1))
  let E_cand : (ℝ × (ℝ × ℝ)) → ℕ → ℕ → Set Vec3 := fun c m k =>
    E₁ ∩
      (⋂ (q : ℚ) (_ : 0 < (q : ℝ) ∧ (q : ℝ) ≤ τ_seq m),
        {y' : Vec3 |
          (if y' ∈ B_half then (Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 0 else c.1) ∈
            Set.Icc (c.1 - δ_u) (c.1 + δ_u) ∧
          (if y' ∈ B_half then
            ((Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 2,
              (Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 3) else c.2) ∈
            Metric.closedBall c.2 δ_θ}) ∩
      {y' : Vec3 |
        (if y' ∈ B_half then (Φ (joinTimeSpatial4 (fc.f y' - τ_seq m) y')) 1 else -V_seq k) ≤
          -V_seq k}
  have hmeas_slice : ∀ {α_t : Type} [TopologicalSpace α_t] [MeasurableSpace α_t] [BorelSpace α_t]
      (g_fn : Vec4 → α_t) (hg_c : Continuous g_fn) (d_val : α_t) (s : ℝ)
      (hs : s ∈ Set.Ioc (0 : ℝ) τ_sub),
      Measurable (fun y' : Vec3 =>
        if y' ∈ B_half then g_fn (Φ (joinTimeSpatial4 (fc.f y' - s) y')) else d_val) := by
    intro α_t _ _ _ g_fn hg_c d_val s hs
    let map_s : Vec3 → Vec4 := fun y' => joinTimeSpatial4 (fc.f y' - s) y'
    have hmap_c : Continuous map_s :=
      continuous_joinTimeSpatial4.comp ((fc.hf_lip.continuous.sub continuous_const).prodMk continuous_id)
    have hmap_U : ∀ y' ∈ B_half, map_s y' ∈ U_sub := by
      intro y' hy'
      rw [Metric.mem_ball, dist_zero_right] at hy'
      refine ⟨?_, ?_, ?_⟩
      · simp [map_s, dist_zero_right]; linarith
      · simp [map_s]; linarith [hs.1, hs.2]
      · simp [map_s]; linarith [hs.1]
    have hf_c : ContinuousOn (fun y' => g_fn (Φ (map_s y'))) B_half :=
      hg_c.comp_continuousOn (hΦ_smooth.continuousOn.comp hmap_c.continuousOn hmap_U)
    refine measurable_of_isOpen fun O hO => ?_
    have hop : IsOpen (B_half ∩ (fun y' => g_fn (Φ (map_s y'))) ⁻¹' O) :=
      hf_c.isOpen_inter_preimage Metric.isOpen_ball hO
    have hpre : (fun y' => if y' ∈ B_half then g_fn (Φ (map_s y')) else d_val) ⁻¹' O =
        (B_half ∩ (fun y' => g_fn (Φ (map_s y'))) ⁻¹' O) ∪
          (if d_val ∈ O then B_halfᶜ else ∅) := by
      ext y'
      by_cases hy : y' ∈ B_half <;> by_cases hd : d_val ∈ O
      · simp [map_s, hy, hd]
      · simp [map_s, hy, hd]
      · simp [hy, hd]
      · simp [hy, hd]
    rw [hpre]
    refine hop.measurableSet.union ?_
    by_cases hd : d_val ∈ O
    · simp only [hd, ↓reduceIte]; exact Metric.isOpen_ball.measurableSet.compl
    · simp only [hd, ↓reduceIte]; exact MeasurableSet.empty
  have hE_cand_meas : ∀ c m k, MeasurableSet (E_cand c m k) := by
    intro c m k
    have hτm : τ_seq m ∈ Set.Ioc (0 : ℝ) τ_sub := by
      refine ⟨div_pos hτ_pos (by positivity), ?_⟩
      exact div_le_self hτ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    refine (hE₁_meas.inter ?_).inter ?_
    · refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun hq => ?_
      have hq_mem : (q : ℝ) ∈ Set.Ioc (0 : ℝ) τ_sub := ⟨hq.1, hq.2.trans hτm.2⟩
      have hm0 := hmeas_slice (fun z => z 0) (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous c.1 (q : ℝ) hq_mem
      have hm23 := hmeas_slice (fun z => (z 2, z 3))
        (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous)) c.2 (q : ℝ) hq_mem
      exact (hm0 isClosed_Icc.measurableSet).inter (hm23 Metric.isClosed_closedBall.measurableSet)
    · have hm1 := hmeas_slice (fun z => z 1) (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
        (-V_seq k) (τ_seq m) hτm
      exact measurableSet_le hm1 measurable_const
  have hE₁_cov : E₁ ⊆ ⋃ c ∈ centers, ⋃ m : ℕ, ⋃ k : ℕ, E_cand c m k := by
    intro y' hy'
    have hyB : y' ∈ B_half := hE₁_sub_B hy'
    obtain ⟨_, u_lim, θ_lim, hu_lim, hθ_lim, hu_tend, hθ_tend, _⟩ := hray_E₁ y' hy'
    obtain ⟨c, hc_mem, hc_ball⟩ := Set.mem_iUnion₂.mp
      (hcenters_cov (⟨hu_lim, hθ_lim⟩ : (u_lim, θ_lim) ∈ K_u ×ˢ K_ang))
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hc_ball
    have hu_close : dist u_lim c.1 < δ_u / 2 := lt_of_lt_of_le hc_ball.1 (min_le_left _ _)
    have hθ_close : dist θ_lim c.2 < δ_θ / 2 := lt_of_lt_of_le hc_ball.2 (min_le_right _ _)
    have hev_u := (Metric.tendsto_nhds.mp hu_tend) (δ_u / 2) (half_pos hδ_u_pos)
    have hev_θ := (Metric.tendsto_nhds.mp hθ_tend) (δ_θ / 2) (half_pos hδ_θ_pos)
    have hev_both : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        dist (Φ (joinTimeSpatial4 (fc.f y' - s) y') 0) u_lim < δ_u / 2 ∧
        dist (Φ (joinTimeSpatial4 (fc.f y' - s) y') 2,
          Φ (joinTimeSpatial4 (fc.f y' - s) y') 3) θ_lim < δ_θ / 2 :=
      hev_u.and hev_θ
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_both
    obtain ⟨η_s, hη_s_pos, hη_s⟩ := hev_both
    obtain ⟨m, hm⟩ := exists_nat_gt (τ_sub / η_s)
    have hτm_lt : τ_seq m < η_s := by
      dsimp [τ_seq]
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hη_s_pos).mp hm
      linarith only [h1, hη_s_pos]
    have hτm_Ioc : τ_seq m ∈ Set.Ioc (0 : ℝ) τ_sub :=
      ⟨div_pos hτ_pos (by positivity),
        div_le_self hτ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
    have hV_τm_lt0 : (Φ (joinTimeSpatial4 (fc.f y' - τ_seq m) y')) 1 < 0 := by
      have hz_t : Φ (joinTimeSpatial4 (fc.f y' - τ_seq m) y') ∈ H.c_ch.target := by
        refine hΦ_targ ⟨_, ?_, rfl⟩
        rw [Metric.mem_ball, dist_zero_right] at hyB
        refine ⟨?_, ?_, ?_⟩
        · simp [dist_zero_right]; linarith
        · simp; linarith [hτm_Ioc.1, hτm_Ioc.2]
        · simp; linarith [hτm_Ioc.1]
      rw [H.htarget_eq] at hz_t
      exact hz_t.2.1.2
    let V_pos_val : ℝ := -(Φ (joinTimeSpatial4 (fc.f y' - τ_seq m) y')) 1
    have hVp_pos : 0 < V_pos_val := by dsimp [V_pos_val]; linarith only [hV_τm_lt0]
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / V_pos_val)
    have hVk_le : V_seq k ≤ V_pos_val := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hVp_pos).mp hk
      linarith only [h1, hVp_pos]
    refine Set.mem_biUnion hc_mem (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩)
    refine ⟨⟨hy', Set.mem_iInter.mpr fun q => Set.mem_iInter.mpr fun hq => ?_⟩, ?_⟩
    · show (if y' ∈ B_half then (Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 0 else c.1) ∈
          Set.Icc (c.1 - δ_u) (c.1 + δ_u) ∧
        (if y' ∈ B_half then
          ((Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 2,
            (Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 3) else c.2) ∈
          Metric.closedBall c.2 δ_θ
      simp only [hyB, ↓reduceIte]
      have hq_lt : dist (q : ℝ) 0 < η_s := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hq.1]; exact lt_of_le_of_lt hq.2 hτm_lt
      obtain ⟨hu_q, hθ_q⟩ := hη_s hq_lt hq.1
      refine ⟨?_, ?_⟩
      · have htri := (dist_triangle _ u_lim c.1).trans (add_lt_add hu_q hu_close).le
        rw [Real.dist_eq, abs_le] at htri
        exact ⟨by linarith only [htri.1], by linarith only [htri.2]⟩
      · exact Metric.mem_closedBall.mpr
          ((dist_triangle _ θ_lim c.2).trans (by linarith only [hθ_q, hθ_close]))
    · show (if y' ∈ B_half then (Φ (joinTimeSpatial4 (fc.f y' - τ_seq m) y')) 1 else -V_seq k) ≤
        -V_seq k
      simp only [hyB, ↓reduceIte]
      dsimp [V_pos_val] at hVk_le; linarith only [hVk_le]
  have hex_pos : ∃ c ∈ centers, ∃ m k : ℕ, 0 < volume (E_cand c m k) := by
    by_contra hall0
    push Not at hall0
    have : Countable ↥centers := hcenters_fin.countable.to_subtype
    have hzero : volume (⋃ c ∈ centers, ⋃ m : ℕ, ⋃ k : ℕ, E_cand c m k) = 0 := by
      rw [Set.biUnion_eq_iUnion]
      exact measure_iUnion_null fun c => measure_iUnion_null fun m =>
        measure_iUnion_null fun k => le_antisymm (hall0 c.1 c.2 m k) zero_le
    exact hN_pos.ne' (le_antisymm ((measure_mono hE₁_cov).trans hzero.le) zero_le)
  obtain ⟨c₀, hc₀_mem, m₀, k₀, hE₃_pos⟩ := hex_pos
  have hc₀_prod : c₀ ∈ K_u ×ˢ K_ang := hcenters_sub hc₀_mem
  let u_0 : ℝ := c₀.1
  let θ_0 : ℝ × ℝ := c₀.2
  let τ_small : ℝ := τ_seq m₀
  let V_late : ℝ := V_seq k₀
  let E₃ : Set Vec3 := E_cand c₀ m₀ k₀
  have hτ_small_pos : 0 < τ_small := div_pos hτ_pos (by positivity)
  have hτ_small_le : τ_small ≤ τ_sub :=
    div_le_self hτ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m₀])
  have hV_late_pos : 0 < V_late := lt_min (half_pos H.hV_0_pos) (div_pos zero_lt_one (by positivity))
  have hV_late_lt : V_late < H.V_0 :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self H.hV_0_pos)
  have hu0_4_sub : Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ K_u_big := by
    intro u hu
    refine Metric.mem_cthickening_of_dist_le u u_0 η_u K_u hc₀_prod.1 ?_
    have h4 : 4 * δ_u ≤ η_u := by
      have : δ_u ≤ η_u / 8 := min_le_left _ _
      linarith only [this, hη_u_pos]
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [hu.1, h4], by linarith only [hu.2, h4]⟩
  have hθ0_4_sub : Metric.closedBall θ_0 (4 * δ_θ) ⊆ K_ang_big := by
    intro θ hθ
    refine Metric.mem_cthickening_of_dist_le θ θ_0 η_θ K_ang hc₀_prod.2 ?_
    rw [Metric.mem_closedBall] at hθ
    dsimp [δ_θ] at hθ
    linarith only [hθ, hη_θ_pos]
  have hE₃_sub_E₁ : E₃ ⊆ E₁ := fun _ hy => hy.1.1
  have hE₃_sub_E₀ : E₃ ⊆ E₀ := hE₃_sub_E₁.trans hE₁_sub_E₀
  have hE₃_fin : volume E₃ < ⊤ :=
    lt_of_le_of_lt (measure_mono (hE₃_sub_E₁.trans hE₁_sub_B)) MeasureTheory.measure_ball_lt_top
  refine ⟨u_0, θ_0, δ_u, δ_θ, τ_small, V_late, b_min, b_max, b_bar_min, b_bar_max,
    Ω_lo, Ω_hi, γ_lo, γ_hi, C_K, E₃,
    hδ_u_pos, hδ_θ_pos, hτ_small_pos, hτ_small_le, hV_late_pos, hV_late_lt,
    hu0_4_sub.trans hKu_big_sub, hθ0_4_sub.trans hKang_big_sub,
    hΩ_lo_pos, hΩ_lh, hγ_lo_pos, hγ_lh, hC_K_nn, hsmall_δu,
    fun z hz0 hz1 hz23 => hstrip z (hu0_4_sub hz0) hz1 (hθ0_4_sub hz23),
    hb_min_pos, hb_lh, hb_bar_min_pos, hb_bar_lh,
    hE_cand_meas c₀ m₀ k₀, hE₃_sub_E₀, hE₃_pos, hE₃_fin, ?_⟩
  intro y' hyE₃
  have hyE₁ : y' ∈ E₁ := hE₃_sub_E₁ hyE₃
  have hyB : y' ∈ B_half := hE₁_sub_B hyE₁
  obtain ⟨hode_all, _, _, _, _, _, _, hV_tend0⟩ := hray_E₁ y' hyE₁
  refine ⟨fun s hs => ?_, ?_, hV_tend0⟩
  · have hs_sub : s ∈ Set.Ioc (0 : ℝ) τ_sub := ⟨hs.1, hs.2.trans hτ_small_le⟩
    have hode_s := hode_all s hs_sub
    let α_ray : ℝ → Vec4 := fun t => joinTimeSpatial4 (fc.f y' - t) y'
    have hα_c : Continuous α_ray :=
      continuous_joinTimeSpatial4.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    have hmem_ray : ∀ t ∈ Set.Ioc (0 : ℝ) τ_small, α_ray t ∈ U_sub := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right] at hyB
      refine ⟨?_, ?_, ?_⟩
      · simp [α_ray, dist_zero_right]; linarith
      · simp [α_ray]; linarith [ht.1, ht.2, hτ_small_le]
      · simp [α_ray]; linarith [ht.1]
    have hΦ_ray_c : ContinuousOn (fun t => Φ (α_ray t)) (Set.Ioc (0 : ℝ) τ_small) :=
      hΦ_smooth.continuousOn.comp hα_c.continuousOn hmem_ray
    have hbox_s : (Φ (α_ray s)) 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
        ((Φ (α_ray s)) 2, (Φ (α_ray s)) 3) ∈ Metric.closedBall θ_0 δ_θ := by
      have hclosed : IsClosed {z : Vec4 |
          z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧ (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ} :=
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
          (Metric.isClosed_closedBall.preimage
            (((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).prodMk
              ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous)))
      change Φ (α_ray s) ∈ {z : Vec4 |
        z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧ (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ}
      rw [← hclosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hc_at : ContinuousWithinAt (fun t => Φ (α_ray t)) (Set.Ioc (0 : ℝ) τ_small) s :=
        hΦ_ray_c s hs
      rw [Metric.continuousWithinAt_iff] at hc_at
      obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := hc_at ε hε
      let lo : ℝ := max (s / 2) (s - δ_c / 2)
      have hlo_lt : lo < s := max_lt (half_lt_self hs.1) (by linarith only [hδ_c_pos])
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt
      have hq_pos : 0 < (q : ℝ) := lt_of_lt_of_le (half_pos hs.1) ((le_max_left _ _).trans hq_lo.le)
      have hq_le : (q : ℝ) ≤ τ_small := hq_hi.le.trans hs.2
      have hq_dist : dist (q : ℝ) s < δ_c := by
        rw [Real.dist_eq, abs_lt]
        have hgt : s - δ_c / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
        exact ⟨by linarith only [hgt, hδ_c_pos], by linarith only [hq_hi, hδ_c_pos]⟩
      have hq_prop := hyE₃.1.2
      rw [Set.mem_iInter] at hq_prop
      have hq_p2 := hq_prop q
      rw [Set.mem_iInter] at hq_p2
      have hq_in :
          (if y' ∈ B_half then (Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 0 else c₀.1) ∈
            Set.Icc (c₀.1 - δ_u) (c₀.1 + δ_u) ∧
          (if y' ∈ B_half then
            ((Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 2,
              (Φ (joinTimeSpatial4 (fc.f y' - (q : ℝ)) y')) 3) else c₀.2) ∈
            Metric.closedBall c₀.2 δ_θ := hq_p2 ⟨hq_pos, hq_le⟩
      simp only [hyB, ↓reduceIte] at hq_in
      refine ⟨Φ (α_ray (q : ℝ)), hq_in, ?_⟩
      rw [dist_comm]
      exact hδ_c ⟨hq_pos, hq_le⟩ hq_dist
    exact ⟨hbox_s.1, hbox_s.2, hode_s.1, hode_s.2.1, hode_s.2.2.1, hode_s.2.2.2⟩
  · have hV_p :
        (if y' ∈ B_half then (Φ (joinTimeSpatial4 (fc.f y' - τ_seq m₀) y')) 1 else -V_seq k₀) ≤
          -V_seq k₀ := hyE₃.2
    simp only [hyB, ↓reduceIte] at hV_p
    exact hV_p


end Section2_2A

open TruthMines.Core.Geometry.Lorentzian
/-- Measure-preserving coordinate split `Vec4 ≃ᵐ ℝ × (ℝ × (ℝ × ℝ))` sending
`z ↦ (z 1, (z 0, (z 2, z 3)))` (`V`-slice decomposition). -/
def splitSliceVEquiv4 : Vec4 ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) :=
  ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 1)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))))

lemma splitSliceVEquiv4_apply (z : Vec4) :
    splitSliceVEquiv4 z = (z 1, (z 0, (z 2, z 3))) := rfl

lemma splitSliceVEquiv4_symm_apply (V u θ₁ θ₂ : ℝ) :
    splitSliceVEquiv4.symm (V, (u, (θ₁, θ₂))) 0 = u ∧
    splitSliceVEquiv4.symm (V, (u, (θ₁, θ₂))) 1 = V ∧
    splitSliceVEquiv4.symm (V, (u, (θ₁, θ₂))) 2 = θ₁ ∧
    splitSliceVEquiv4.symm (V, (u, (θ₁, θ₂))) 3 = θ₂ := by
  have h := splitSliceVEquiv4.apply_symm_apply (V, (u, (θ₁, θ₂)))
  rw [splitSliceVEquiv4_apply] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩

lemma measurePreserving_splitSliceVEquiv4 :
    MeasurePreserving splitSliceVEquiv4 volume volume := by
  unfold splitSliceVEquiv4
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1)).trans
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ))))

/-- Vitali 5-fold covering domination on `ℝ × ℝ`: if a measure `ν` satisfies
`ν (closedBall x r) ≤ ENNReal.ofReal (C_ball * r²)` for all `x ∈ ℝ²` and `0 < r ≤ 1`, then
`ν ≤ ENNReal.ofReal (25 * C_ball) • volume`. -/
lemma measure_le_smul_volume_of_closedBall_plane
    (ν : Measure (ℝ × ℝ)) {C_ball : ℝ} (hC_nn : 0 ≤ C_ball)
    (hball : ∀ (x : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (C_ball * r ^ 2)) :
    ν ≤ ENNReal.ofReal (25 * C_ball) • (volume : Measure (ℝ × ℝ)) := by
  have hopen : ∀ U : Set (ℝ × ℝ), IsOpen U →
      ν U ≤ ENNReal.ofReal (25 * C_ball) * volume U := by
    intro U hU
    let t : Set ((ℝ × ℝ) × ℝ) :=
      {p | 0 < p.2 ∧ p.2 ≤ (1 / 5 : ℝ) ∧ Metric.closedBall p.1 p.2 ⊆ U}
    obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        t Prod.fst Prod.snd (1 / 5 : ℝ) (fun p hp => hp.2.1) 5 (by norm_num)
    have hu_cnt : u.Countable :=
      (hu_disj.mono fun _ => Metric.ball_subset_closedBall).countable_of_isOpen
        (fun _ _ => Metric.isOpen_ball)
        (fun p hp => ⟨p.1, Metric.mem_ball_self (hu_sub hp).1⟩)
    have hU_cov : U ⊆ ⋃ b ∈ u, Metric.closedBall b.1 (5 * b.2) := by
      intro x hx
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU x hx
      let r : ℝ := min (1 / 5) (ε / 2)
      have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hε_pos)
      have hr_le : r ≤ 1 / 5 := min_le_left _ _
      have hr_lt : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
      have hxt : (x, r) ∈ t :=
        ⟨hr_pos, hr_le, (Metric.closedBall_subset_ball hr_lt).trans hε_sub⟩
      obtain ⟨b, hb_u, hb_sub⟩ := hu_cov (x, r) hxt
      exact Set.mem_biUnion hb_u (hb_sub (Metric.mem_closedBall_self hr_pos.le))
    have : Countable ↥u := hu_cnt.to_subtype
    calc
      ν U ≤ ν (⋃ b ∈ u, Metric.closedBall b.1 (5 * b.2)) := measure_mono hU_cov
      _ ≤ ∑' b : ↥u, ν (Metric.closedBall b.1.1 (5 * b.1.2)) := by
          rw [Set.biUnion_eq_iUnion]; exact measure_iUnion_le _
      _ ≤ ∑' b : ↥u, ENNReal.ofReal (25 * C_ball) *
            volume (Metric.closedBall b.1.1 b.1.2) := by
          refine ENNReal.tsum_le_tsum fun b => ?_
          have hb_t := hu_sub b.2
          have h5_pos : 0 < 5 * b.1.2 := by linarith [hb_t.1]
          have h5_le : 5 * b.1.2 ≤ 1 := by linarith [hb_t.2.1]
          calc
            ν (Metric.closedBall b.1.1 (5 * b.1.2))
              ≤ ENNReal.ofReal (C_ball * (5 * b.1.2) ^ 2) := hball b.1.1 (5 * b.1.2) h5_pos h5_le
            _ ≤ ENNReal.ofReal ((25 * C_ball) * (4 * b.1.2 ^ 2)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                nlinarith [hC_nn, sq_nonneg b.1.2]
            _ = ENNReal.ofReal (25 * C_ball) * ENNReal.ofReal (4 * b.1.2 ^ 2) :=
                ENNReal.ofReal_mul (by positivity)
            _ = ENNReal.ofReal (25 * C_ball) * volume (Metric.closedBall b.1.1 b.1.2) := by
                rw [volume_closedBall_plane b.1.1 hb_t.1.le]
      _ = ENNReal.ofReal (25 * C_ball) *
            volume (⋃ b ∈ u, Metric.closedBall b.1 b.2) := by
          rw [ENNReal.tsum_mul_left,
            measure_biUnion hu_cnt hu_disj (fun _ _ => Metric.isClosed_closedBall.measurableSet)]
      _ ≤ ENNReal.ofReal (25 * C_ball) * volume U :=
          mul_le_mul_right
            (measure_mono (Set.iUnion₂_subset fun b hb => (hu_sub hb).2.2)) _
  rw [Measure.le_iff]
  intro S _hS
  simp only [Measure.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
  · have hu := hopen Set.univ isOpen_univ
    simp only [mul_zero, ENNReal.ofReal_zero, zero_mul] at hu ⊢
    exact (measure_mono (Set.subset_univ S)).trans hu
  · by_cases htop : volume S = ⊤
    · have hne0 : ENNReal.ofReal (25 * C_ball) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [htop, ENNReal.mul_top hne0]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      let δ_v : ℝ≥0∞ := ENNReal.ofReal ((ε : ℝ) / (25 * C_ball))
      have hδ_ne0 : δ_v ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hε) (by positivity))).ne'
      obtain ⟨U, hSU, hUo, hU_vol⟩ := S.exists_isOpen_le_add volume hδ_ne0
      calc
        ν S ≤ ν U := measure_mono hSU
        _ ≤ ENNReal.ofReal (25 * C_ball) * volume U := hopen U hUo
        _ ≤ ENNReal.ofReal (25 * C_ball) * (volume S + δ_v) :=
            mul_le_mul_right hU_vol _
        _ = ENNReal.ofReal (25 * C_ball) * volume S +
              ENNReal.ofReal (25 * C_ball) * δ_v := mul_add _ _ _
        _ = ENNReal.ofReal (25 * C_ball) * volume S + ↑ε := by
            congr 1
            dsimp [δ_v]
            rw [← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity),
              ENNReal.ofReal_coe_nnreal]

/-- Uniform positive lower bound `(4 Ω_hi² γ_hi)⁻¹ ≤ |(fderiv ℝ Φ y).det|` on the transition
Jacobian determinant from `g_chart = (DΦ)ᵀ G_DN(Φ) (DΦ)` and `nearlyMinkowski_det_bounds4`. -/
lemma transition_fderiv_det_lower_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ : Vec4 → Vec4}
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    {g_chart : Sym2Field4}
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    {Ω_hi γ_lo γ_hi : ℝ} (hΩ_hi_pos : 0 < Ω_hi) (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi)
    {y : Vec4} (hyU : y ∈ U_sub)
    (hΩ_hi : H.Ω_ch (Φ y) ≤ Ω_hi)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) :
    (4 * Ω_hi ^ 2 * γ_hi)⁻¹ ≤ |(fderiv ℝ Φ y).det| := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hz_t : Φ y ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
  have hΦ_d : DifferentiableAt ℝ Φ y :=
    ((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let J_mat : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix b4 b4 (fderiv ℝ Φ y).toLinearMap
  have hJ_det : J_mat.det = (fderiv ℝ Φ y).det :=
    LinearMap.det_toMatrix b4 (fderiv ℝ Φ y).toLinearMap
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hb4_eq : ∀ a : Fin 4, b4 a = basisVec4 a := by
    intro a; ext i
    fin_cases a <;> fin_cases i <;>
      simp [b4, basisVec4, EuclideanSpace.basisFun_apply]
  have hJ_entry : ∀ α a : Fin 4, J_mat α a = pderiv4 a (fun w => Φ w α) y := by
    intro α a
    dsimp [J_mat]
    rw [LinearMap.toMatrix_apply, hb4_eq a]
    have hrepr : b4.repr ((fderiv ℝ Φ y) (basisVec4 a)) α = ((fderiv ℝ Φ y) (basisVec4 a)) α := by
      simp [b4, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [ContinuousLinearMap.coe_coe, hrepr]
    have hp := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp y hΦ_d.hasFDerivAt).fderiv
    change (EuclideanSpace.proj (𝕜 := ℝ) α) ((fderiv ℝ Φ y) (basisVec4 a)) =
      fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) α) ∘ Φ) y (basisVec4 a)
    rw [hp, ContinuousLinearMap.comp_apply]
  let G_mat := oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y))
  have hmat_eq : g_chart y = J_mat.transpose * G_mat * J_mat := by
    ext a b
    rw [hpull_metric y hyU a b]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hJ_entry, G_mat, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdet_g_le : (g_chart y).det ≤ (-1 / 2 : ℝ) :=
    (nearlyMinkowski_det_bounds4 (fun a b => hM_near a b y hyU)).2
  have hdet_eq : (g_chart y).det =
      -4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det * ((fderiv ℝ Φ y).det) ^ 2 := by
    rw [hmat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ_det,
      oneSidedDoubleNullMetricMat4_det]
    ring
  have hγ_det_le : (H.γ_ch (Φ y)).det ≤ γ_hi ^ 2 := by
    have h00_hi : H.γ_ch (Φ y) 0 0 ≤ γ_hi := by
      have h := (hγ_b ![1, 0]).2; simp [Fin.sum_univ_two] at h; linarith only [h]
    have h11_lo : 0 ≤ H.γ_ch (Φ y) 1 1 := by
      have h := (hγ_b ![0, 1]).1; simp [Fin.sum_univ_two] at h; linarith only [h, hγ_lo_pos]
    have h11_hi : H.γ_ch (Φ y) 1 1 ≤ γ_hi := by
      have h := (hγ_b ![0, 1]).2; simp [Fin.sum_univ_two] at h; linarith only [h]
    have hsym10 : H.γ_ch (Φ y) 1 0 = H.γ_ch (Φ y) 0 1 := by
      simpa using congrArg (fun M => M 0 1) (H.hγ_symm (Φ y) hz_t)
    rw [Matrix.det_fin_two, hsym10]
    have hm : H.γ_ch (Φ y) 0 0 * H.γ_ch (Φ y) 1 1 ≤ γ_hi * γ_hi :=
      mul_le_mul h00_hi h11_hi h11_lo hγ_hi_pos.le
    nlinarith only [hm, sq_nonneg (H.γ_ch (Φ y) 0 1)]
  have hΩ_p : 0 < H.Ω_ch (Φ y) := H.Ω_ch_pos hz_t
  have h4_pos : (1 / 2 : ℝ) ≤
      4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det * |(fderiv ℝ Φ y).det| ^ 2 := by
    rw [sq_abs]; linarith only [hdet_g_le, hdet_eq]
  have hγ_det_nn : 0 ≤ (H.γ_ch (Φ y)).det := by
    by_contra hneg; push Not at hneg
    have : 4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det * |(fderiv ℝ Φ y).det| ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le) (sq_nonneg _)
    linarith only [h4_pos, this]
  have hprod_le : 4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det ≤ 4 * Ω_hi ^ 4 * γ_hi ^ 2 := by
    have hΩ4 : (H.Ω_ch (Φ y)) ^ 4 ≤ Ω_hi ^ 4 := pow_le_pow_left₀ hΩ_p.le hΩ_hi 4
    calc 4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det
        ≤ 4 * Ω_hi ^ 4 * (H.γ_ch (Φ y)).det :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ4 (by norm_num)) hγ_det_nn
      _ ≤ 4 * Ω_hi ^ 4 * γ_hi ^ 2 :=
          mul_le_mul_of_nonneg_left hγ_det_le (by positivity)
  have hsq_ge : (1 : ℝ) ≤ (4 * Ω_hi ^ 2 * γ_hi * |(fderiv ℝ Φ y).det|) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 4 * Ω_hi ^ 4 * γ_hi ^ 2 * |(fderiv ℝ Φ y).det| ^ 2 :=
      h4_pos.trans (mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _))
    nlinarith only [h1, sq_nonneg (|(fderiv ℝ Φ y).det|), hΩ_hi_pos, hγ_hi_pos]
  have hmul_ge1 : (1 : ℝ) ≤ 4 * Ω_hi ^ 2 * γ_hi * |(fderiv ℝ Φ y).det| := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ 4 * Ω_hi ^ 2 * γ_hi * |(fderiv ℝ Φ y).det| := by positivity
    nlinarith only [hsq_ge, hlt, hnn]
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  linarith only [hmul_ge1]

private def clamp1D (c r x : ℝ) : ℝ := max (c - r) (min (c + r) x)

private lemma clamp1D_mem (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    clamp1D c r x ∈ Set.Icc (c - r) (c + r) :=
  ⟨le_max_left _ _, max_le (by linarith only [hr]) (min_le_left _ _)⟩

private lemma clamp1D_eq_of_mem {c r x : ℝ} (hx : x ∈ Set.Icc (c - r) (c + r)) :
    clamp1D c r x = x := by
  rw [clamp1D, min_eq_right hx.2, max_eq_right hx.1]

private lemma clamp1D_continuous (c r : ℝ) : Continuous (clamp1D c r) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp1D_abs_sub_le (c r x y : ℝ) :
    |clamp1D c r x - clamp1D c r y| ≤ |x - y| := by
  have hmin : ∀ a u v : ℝ, |min a u - min a v| ≤ |u - v| := by
    intro a u v
    rcases le_total a u with hau | hua <;> rcases le_total a v with hav | hva
    · simp only [min_eq_left hau, min_eq_left hav, sub_self, abs_zero]; exact abs_nonneg _
    · simp only [min_eq_left hau, min_eq_right hva]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
        by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
    · simp only [min_eq_right hua, min_eq_left hav]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
        by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
    · simp only [min_eq_right hua, min_eq_right hva]; exact le_rfl
  have hmax : ∀ a u v : ℝ, |max a u - max a v| ≤ |u - v| := by
    intro a u v
    rcases le_total a u with hau | hua <;> rcases le_total a v with hav | hva
    · simp only [max_eq_right hau, max_eq_right hav]; exact le_rfl
    · simp only [max_eq_right hau, max_eq_left hva]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
        by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
    · simp only [max_eq_left hua, max_eq_right hav]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (u - v), le_abs_self (u - v)],
        by linarith [neg_abs_le (u - v), le_abs_self (u - v)]⟩
    · simp only [max_eq_left hua, max_eq_left hva, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax (c - r) _ _).trans (hmin (c + r) x y)

private def clamp2D (c : ℝ × ℝ) (r : ℝ) (θ : ℝ × ℝ) : ℝ × ℝ :=
  (clamp1D c.1 r θ.1, clamp1D c.2 r θ.2)

private lemma clamp2D_mem (c : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ × ℝ) :
    clamp2D c r θ ∈ Metric.closedBall c r := by
  have h1 := clamp1D_mem c.1 hr θ.1
  have h2 := clamp1D_mem c.2 hr θ.2
  dsimp only [clamp2D]
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
  exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩,
    ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩

private lemma clamp2D_eq_of_mem {c : ℝ × ℝ} {r : ℝ} {θ : ℝ × ℝ}
    (hθ : θ ∈ Metric.closedBall c r) : clamp2D c r θ = θ := by
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hθ
  ext
  · exact clamp1D_eq_of_mem ⟨by linarith only [hθ.1.1], by linarith only [hθ.1.2]⟩
  · exact clamp1D_eq_of_mem ⟨by linarith only [hθ.2.1], by linarith only [hθ.2.2]⟩

private lemma clamp2D_continuous (c : ℝ × ℝ) (r : ℝ) : Continuous (clamp2D c r) :=
  ((clamp1D_continuous c.1 r).comp continuous_fst).prodMk
    ((clamp1D_continuous c.2 r).comp continuous_snd)

private lemma clamp2D_dist_le (c : ℝ × ℝ) (r : ℝ) (θ₁ θ₂ : ℝ × ℝ) :
    dist (clamp2D c r θ₁) (clamp2D c r θ₂) ≤ dist θ₁ θ₂ := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le_max (clamp1D_abs_sub_le c.1 r θ₁.1 θ₂.1) (clamp1D_abs_sub_le c.2 r θ₁.2 θ₂.2)

/-- Explicit smooth coordinate builder `mkNullVec4 u V θ = (u, V, θ.1, θ.2) ∈ Vec4`. -/
def mkNullVec4 (u V : ℝ) (θ : ℝ × ℝ) : Vec4 :=
  u • basisVec4 0 + V • basisVec4 1 + θ.1 • basisVec4 2 + θ.2 • basisVec4 3

lemma mkNullVec4_apply (u V : ℝ) (θ : ℝ × ℝ) :
    (mkNullVec4 u V θ) 0 = u ∧ (mkNullVec4 u V θ) 1 = V ∧
    (mkNullVec4 u V θ) 2 = θ.1 ∧ (mkNullVec4 u V θ) 3 = θ.2 := by
  dsimp [mkNullVec4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [basisVec4]

lemma mkNullVec4_eq_self (z : Vec4) :
    mkNullVec4 (z 0) (z 1) (z 2, z 3) = z := by
  ext i
  obtain ⟨h0, h1, h2, h3⟩ := mkNullVec4_apply (z 0) (z 1) (z 2, z 3)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma continuous_mkNullVec4 :
    Continuous (fun p : ℝ × ℝ × (ℝ × ℝ) => mkNullVec4 p.1 p.2.1 p.2.2) := by
  dsimp [mkNullVec4]
  exact (((continuous_fst.smul continuous_const).add
    ((continuous_fst.comp continuous_snd).smul continuous_const)).add
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).smul continuous_const))).add
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul continuous_const)

private lemma exists_clamped_shiftField_box2
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ C_K : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ) (hC_K_nn : 0 ≤ C_K)
    (hu4_sub : Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ H.I_u)
    (hθ4_sub : Metric.closedBall θ_0 (4 * δ_θ) ⊆ H.W_ang)
    (hb_bound : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K)) :
    ∃ B_clamp : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ),
      (∀ V ∉ Set.Ioo (-H.V_0) 0, ∀ r θ, B_clamp V r θ = (0, 0)) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0,
        ∀ r ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u),
        ∀ θ ∈ Metric.closedBall θ_0 (4 * δ_θ),
          B_clamp V r θ = (H.b_shift (mkNullVec4 r V θ) 0, H.b_shift (mkNullVec4 r V θ) 1)) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, Continuous (fun q : ℝ × (ℝ × ℝ) => B_clamp V q.1 q.2)) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ r θ, ‖B_clamp V r θ‖ ≤ C_K) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ r θ₁ θ₂,
        ‖B_clamp V r θ₁ - B_clamp V r θ₂‖ ≤ 2 * C_K * dist θ₁ θ₂) ∧
      (∀ V₁ ∈ Set.Ioo (-H.V_0) 0, ∀ V₂ ∈ Set.Ioo (-H.V_0) 0, ∀ r θ,
        ‖B_clamp V₁ r θ - B_clamp V₂ r θ‖ ≤ C_K * |V₁ - V₂|) := by
  classical
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let z_clamp : ℝ → ℝ → (ℝ × ℝ) → Vec4 := fun V r θ =>
    mkNullVec4 (clamp1D u_0 (4 * δ_u) r) V (clamp2D θ_0 (4 * δ_θ) θ)
  have hz_clamp_box : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ r : ℝ, ∀ θ : ℝ × ℝ,
      (z_clamp V r θ) 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ∧
      (z_clamp V r θ) 1 ∈ Set.Ioo (-H.V_0) 0 ∧
      ((z_clamp V r θ) 2, (z_clamp V r θ) 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
    intro V hV r θ
    obtain ⟨h0, h1, h2, h3⟩ :=
      mkNullVec4_apply (clamp1D u_0 (4 * δ_u) r) V (clamp2D θ_0 (4 * δ_θ) θ)
    change (mkNullVec4 _ _ _) 0 ∈ _ ∧ (mkNullVec4 _ _ _) 1 ∈ _ ∧
      ((mkNullVec4 _ _ _) 2, (mkNullVec4 _ _ _) 3) ∈ _
    rw [h0, h1, h2, h3, Prod.mk.eta]
    exact ⟨clamp1D_mem u_0 (by positivity) r, hV, clamp2D_mem θ_0 (by positivity) θ⟩
  have hz_clamp_targ : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ r : ℝ, ∀ θ : ℝ × ℝ,
      z_clamp V r θ ∈ H.c_ch.target := by
    intro V hV r θ
    obtain ⟨h0, h1, h23⟩ := hz_clamp_box V hV r θ
    rw [H.htarget_eq]
    exact ⟨hu4_sub h0, h1, hθ4_sub h23⟩
  let B_clamp : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun V r θ =>
    if V ∈ Set.Ioo (-H.V_0) 0 then
      (H.b_shift (z_clamp V r θ) 0, H.b_shift (z_clamp V r θ) 1)
    else (0, 0)
  have hB_cont_rθ : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      Continuous (fun q : ℝ × (ℝ × ℝ) => B_clamp V q.1 q.2) := by
    intro V hV
    have hz_Vq : Continuous (fun q : ℝ × (ℝ × ℝ) => z_clamp V q.1 q.2) := by
      dsimp only [z_clamp, mkNullVec4]
      have c0 : Continuous (fun q : ℝ × (ℝ × ℝ) => clamp1D u_0 (4 * δ_u) q.1) :=
        (clamp1D_continuous u_0 (4 * δ_u)).comp continuous_fst
      have c23 : Continuous (fun q : ℝ × (ℝ × ℝ) => clamp2D θ_0 (4 * δ_θ) q.2) :=
        (clamp2D_continuous θ_0 (4 * δ_θ)).comp continuous_snd
      exact (((c0.smul continuous_const).add continuous_const).add
        ((continuous_fst.comp c23).smul continuous_const)).add
        ((continuous_snd.comp c23).smul continuous_const)
    have hc0 : Continuous (fun q : ℝ × (ℝ × ℝ) => H.b_shift (z_clamp V q.1 q.2) 0) :=
      (H.hb_smooth 0).continuousOn.comp_continuous hz_Vq (fun q => hz_clamp_targ V hV q.1 q.2)
    have hc1 : Continuous (fun q : ℝ × (ℝ × ℝ) => H.b_shift (z_clamp V q.1 q.2) 1) :=
      (H.hb_smooth 1).continuousOn.comp_continuous hz_Vq (fun q => hz_clamp_targ V hV q.1 q.2)
    have heq : (fun q : ℝ × (ℝ × ℝ) => B_clamp V q.1 q.2) =
        fun q => (H.b_shift (z_clamp V q.1 q.2) 0, H.b_shift (z_clamp V q.1 q.2) 1) := by
      ext q <;> dsimp [B_clamp] <;> simp only [hV, ↓reduceIte]
    rw [heq]
    exact hc0.prodMk hc1
  have hB_norm : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ r : ℝ, ∀ θ : ℝ × ℝ,
      ‖B_clamp V r θ‖ ≤ C_K := by
    intro V hV r θ
    obtain ⟨h0, h1, h23⟩ := hz_clamp_box V hV r θ
    have hb := (hb_bound (z_clamp V r θ) h0 h1 h23).1
    dsimp [B_clamp]; simp only [hV, ↓reduceIte, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg (H.b_shift (z_clamp V r θ) 1)])
      (by linarith [abs_nonneg (H.b_shift (z_clamp V r θ) 0)])
  have hderiv_coord : ∀ (a : Fin 2) (μ : Fin 4) (z₀ : Vec4) (t : ℝ),
      z₀ + t • basisVec4 μ ∈ H.c_ch.target →
      HasDerivAt (fun s : ℝ => H.b_shift (z₀ + s • basisVec4 μ) a)
        (pderiv4 μ (fun w => H.b_shift w a) (z₀ + t • basisVec4 μ)) t := by
    intro a μ z₀ t hmem
    let γ_line : ℝ → Vec4 := fun s => z₀ + s • basisVec4 μ
    have hba : DifferentiableAt ℝ (fun w => H.b_shift w a) (γ_line t) :=
      (((H.hb_smooth a).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hmem)).differentiableAt
        one_ne_zero
    have hline : HasDerivAt γ_line (basisVec4 μ) t := by
      simpa [γ_line] using ((hasDerivAt_id t).smul_const (basisVec4 μ)).const_add z₀
    exact hba.hasFDerivAt.comp_hasDerivAt t hline
  have hdb_entry : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
      ∀ a : Fin 2,
        |pderiv4 1 (fun w => H.b_shift w a) z| ≤ C_K ∧
        |pderiv4 2 (fun w => H.b_shift w a) z| ≤ C_K ∧
        |pderiv4 3 (fun w => H.b_shift w a) z| ≤ C_K := by
    intro z h0 h1 h23 a
    have h := (hb_bound z h0 h1 h23).2
    simp only [Fin.sum_univ_two] at h
    have a10 := abs_nonneg (pderiv4 1 (fun w => H.b_shift w 0) z)
    have a20 := abs_nonneg (pderiv4 2 (fun w => H.b_shift w 0) z)
    have a30 := abs_nonneg (pderiv4 3 (fun w => H.b_shift w 0) z)
    have a11 := abs_nonneg (pderiv4 1 (fun w => H.b_shift w 1) z)
    have a21 := abs_nonneg (pderiv4 2 (fun w => H.b_shift w 1) z)
    have a31 := abs_nonneg (pderiv4 3 (fun w => H.b_shift w 1) z)
    fin_cases a
    · change |pderiv4 1 (fun w => H.b_shift w 0) z| ≤ C_K ∧
        |pderiv4 2 (fun w => H.b_shift w 0) z| ≤ C_K ∧
        |pderiv4 3 (fun w => H.b_shift w 0) z| ≤ C_K
      exact ⟨by linarith only [h, a20, a30, a11, a21, a31],
        by linarith only [h, a10, a30, a11, a21, a31],
        by linarith only [h, a10, a20, a11, a21, a31]⟩
    · change |pderiv4 1 (fun w => H.b_shift w 1) z| ≤ C_K ∧
        |pderiv4 2 (fun w => H.b_shift w 1) z| ≤ C_K ∧
        |pderiv4 3 (fun w => H.b_shift w 1) z| ≤ C_K
      exact ⟨by linarith only [h, a10, a20, a30, a21, a31],
        by linarith only [h, a10, a20, a30, a11, a31],
        by linarith only [h, a10, a20, a30, a11, a21]⟩
  have hB_lip_θ : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ r : ℝ, ∀ θ₁ θ₂ : ℝ × ℝ,
      ‖B_clamp V r θ₁ - B_clamp V r θ₂‖ ≤ 2 * C_K * dist θ₁ θ₂ := by
    intro V hV r θ₁ θ₂
    dsimp [B_clamp]; simp only [hV, ↓reduceIte]
    let u_c := clamp1D u_0 (4 * δ_u) r
    have hu_c : u_c ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) := clamp1D_mem u_0 (by positivity) r
    let w₁ := clamp2D θ_0 (4 * δ_θ) θ₁
    let w₂ := clamp2D θ_0 (4 * δ_θ) θ₂
    have hw₁ : w₁ ∈ Metric.closedBall θ_0 (4 * δ_θ) := clamp2D_mem θ_0 (by positivity) θ₁
    have hw₂ : w₂ ∈ Metric.closedBall θ_0 (4 * δ_θ) := clamp2D_mem θ_0 (by positivity) θ₂
    have hw₁_1 : w₁.1 ∈ Set.Icc (θ_0.1 - 4 * δ_θ) (θ_0.1 + 4 * δ_θ) :=
      clamp1D_mem θ_0.1 (by positivity) θ₁.1
    have hw₂_1 : w₂.1 ∈ Set.Icc (θ_0.1 - 4 * δ_θ) (θ_0.1 + 4 * δ_θ) :=
      clamp1D_mem θ_0.1 (by positivity) θ₂.1
    have hw₁_2 : w₁.2 ∈ Set.Icc (θ_0.2 - 4 * δ_θ) (θ_0.2 + 4 * δ_θ) :=
      clamp1D_mem θ_0.2 (by positivity) θ₁.2
    have hw₂_2 : w₂.2 ∈ Set.Icc (θ_0.2 - 4 * δ_θ) (θ_0.2 + 4 * δ_θ) :=
      clamp1D_mem θ_0.2 (by positivity) θ₂.2
    have hcomp : ∀ a : Fin 2,
        |H.b_shift (mkNullVec4 u_c V w₁) a - H.b_shift (mkNullVec4 u_c V w₂) a| ≤
          2 * C_K * dist θ₁ θ₂ := by
      intro a
      let z_base1 := u_c • basisVec4 0 + V • basisVec4 1 + w₁.2 • basisVec4 3
      have hz_b1_eq : ∀ s : ℝ, z_base1 + s • basisVec4 2 = mkNullVec4 u_c V (s, w₁.2) := by
        intro s; dsimp [z_base1, mkNullVec4]; abel
      have hstep1 : |H.b_shift (mkNullVec4 u_c V (w₁.1, w₁.2)) a -
          H.b_shift (mkNullVec4 u_c V (w₂.1, w₁.2)) a| ≤ C_K * |w₁.1 - w₂.1| := by
        let J₁ := Set.Icc (θ_0.1 - 4 * δ_θ) (θ_0.1 + 4 * δ_θ)
        have hmem_J1 : ∀ s ∈ J₁, (s, w₁.2) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
          intro s hs
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
          exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
            ⟨by linarith [hw₁_2.1], by linarith [hw₁_2.2]⟩⟩
        have hd1 : ∀ s ∈ J₁, HasDerivWithinAt (fun t => H.b_shift (z_base1 + t • basisVec4 2) a)
            (pderiv4 2 (fun w => H.b_shift w a) (z_base1 + s • basisVec4 2)) J₁ s := by
          intro s hs
          refine (hderiv_coord a 2 z_base1 s ?_).hasDerivWithinAt
          rw [hz_b1_eq s, H.htarget_eq]
          obtain ⟨c0, c1, c2, c3⟩ := mkNullVec4_apply u_c V (s, w₁.2)
          show (mkNullVec4 u_c V (s, w₁.2)) 0 ∈ H.I_u ∧
            (mkNullVec4 u_c V (s, w₁.2)) 1 ∈ Set.Ioo (-H.V_0) 0 ∧
            ((mkNullVec4 u_c V (s, w₁.2)) 2, (mkNullVec4 u_c V (s, w₁.2)) 3) ∈ H.W_ang
          rw [c0, c1, c2, c3]; exact ⟨hu4_sub hu_c, hV, hθ4_sub (hmem_J1 s hs)⟩
        have hb1 : ∀ s ∈ J₁, ‖pderiv4 2 (fun w => H.b_shift w a) (z_base1 + s • basisVec4 2)‖ ≤ C_K := by
          intro s hs; rw [hz_b1_eq s, Real.norm_eq_abs]
          obtain ⟨c0, c1, c2, c3⟩ := mkNullVec4_apply u_c V (s, w₁.2)
          exact (hdb_entry _ (c0.symm ▸ hu_c) (c1.symm ▸ hV)
            (by rw [c2, c3]; exact hmem_J1 s hs) a).2.1
        have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hb1 hw₂_1 hw₁_1
        simpa only [hz_b1_eq, Real.norm_eq_abs] using hmvt
      let z_base2 := u_c • basisVec4 0 + V • basisVec4 1 + w₂.1 • basisVec4 2
      have hz_b2_eq : ∀ s : ℝ, z_base2 + s • basisVec4 3 = mkNullVec4 u_c V (w₂.1, s) := by
        intro s; rfl
      have hstep2 : |H.b_shift (mkNullVec4 u_c V (w₂.1, w₁.2)) a -
          H.b_shift (mkNullVec4 u_c V (w₂.1, w₂.2)) a| ≤ C_K * |w₁.2 - w₂.2| := by
        let J₂ := Set.Icc (θ_0.2 - 4 * δ_θ) (θ_0.2 + 4 * δ_θ)
        have hmem_J2 : ∀ s ∈ J₂, (w₂.1, s) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
          intro s hs
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
          exact ⟨⟨by linarith [hw₂_1.1], by linarith [hw₂_1.2]⟩,
            ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
        have hd2 : ∀ s ∈ J₂, HasDerivWithinAt (fun t => H.b_shift (z_base2 + t • basisVec4 3) a)
            (pderiv4 3 (fun w => H.b_shift w a) (z_base2 + s • basisVec4 3)) J₂ s := by
          intro s hs
          refine (hderiv_coord a 3 z_base2 s ?_).hasDerivWithinAt
          rw [hz_b2_eq s, H.htarget_eq]
          obtain ⟨c0, c1, c2, c3⟩ := mkNullVec4_apply u_c V (w₂.1, s)
          show (mkNullVec4 u_c V (w₂.1, s)) 0 ∈ H.I_u ∧
            (mkNullVec4 u_c V (w₂.1, s)) 1 ∈ Set.Ioo (-H.V_0) 0 ∧
            ((mkNullVec4 u_c V (w₂.1, s)) 2, (mkNullVec4 u_c V (w₂.1, s)) 3) ∈ H.W_ang
          rw [c0, c1, c2, c3]; exact ⟨hu4_sub hu_c, hV, hθ4_sub (hmem_J2 s hs)⟩
        have hb2 : ∀ s ∈ J₂, ‖pderiv4 3 (fun w => H.b_shift w a) (z_base2 + s • basisVec4 3)‖ ≤ C_K := by
          intro s hs; rw [hz_b2_eq s, Real.norm_eq_abs]
          obtain ⟨c0, c1, c2, c3⟩ := mkNullVec4_apply u_c V (w₂.1, s)
          exact (hdb_entry _ (c0.symm ▸ hu_c) (c1.symm ▸ hV)
            (by rw [c2, c3]; exact hmem_J2 s hs) a).2.2
        have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hb2 hw₂_2 hw₁_2
        simpa only [hz_b2_eq, Real.norm_eq_abs] using hmvt
      have htri : |H.b_shift (mkNullVec4 u_c V w₁) a - H.b_shift (mkNullVec4 u_c V w₂) a| ≤
          |H.b_shift (mkNullVec4 u_c V (w₁.1, w₁.2)) a -
            H.b_shift (mkNullVec4 u_c V (w₂.1, w₁.2)) a| +
          |H.b_shift (mkNullVec4 u_c V (w₂.1, w₁.2)) a -
            H.b_shift (mkNullVec4 u_c V (w₂.1, w₂.2)) a| :=
        abs_sub_le (H.b_shift (mkNullVec4 u_c V (w₁.1, w₁.2)) a)
          (H.b_shift (mkNullVec4 u_c V (w₂.1, w₁.2)) a)
          (H.b_shift (mkNullVec4 u_c V (w₂.1, w₂.2)) a)
      have hd_w : dist w₁ w₂ ≤ dist θ₁ θ₂ := clamp2D_dist_le θ_0 (4 * δ_θ) θ₁ θ₂
      have hw_1_le : |w₁.1 - w₂.1| ≤ dist θ₁ θ₂ :=
        (le_max_left _ _).trans (by simpa only [Prod.dist_eq, Real.dist_eq] using hd_w)
      have hw_2_le : |w₁.2 - w₂.2| ≤ dist θ₁ θ₂ :=
        (le_max_right _ _).trans (by simpa only [Prod.dist_eq, Real.dist_eq] using hd_w)
      have hm1 := mul_le_mul_of_nonneg_left hw_1_le hC_K_nn
      have hm2 := mul_le_mul_of_nonneg_left hw_2_le hC_K_nn
      linarith only [htri, hstep1, hstep2, hm1, hm2]
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hcomp 0) (hcomp 1)
  have hB_lip_V : ∀ V₁ ∈ Set.Ioo (-H.V_0) 0, ∀ V₂ ∈ Set.Ioo (-H.V_0) 0,
      ∀ r : ℝ, ∀ θ : ℝ × ℝ,
      ‖B_clamp V₁ r θ - B_clamp V₂ r θ‖ ≤ C_K * |V₁ - V₂| := by
    intro V₁ hV₁ V₂ hV₂ r θ
    dsimp [B_clamp]; simp only [hV₁, hV₂, ↓reduceIte]
    let u_c := clamp1D u_0 (4 * δ_u) r
    have hu_c : u_c ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) := clamp1D_mem u_0 (by positivity) r
    let w := clamp2D θ_0 (4 * δ_θ) θ
    have hw : w ∈ Metric.closedBall θ_0 (4 * δ_θ) := clamp2D_mem θ_0 (by positivity) θ
    let JV := Set.Icc (min V₁ V₂) (max V₁ V₂)
    have hJV_sub : JV ⊆ Set.Ioo (-H.V_0) 0 := fun v hv =>
      ⟨lt_of_lt_of_le (lt_min hV₁.1 hV₂.1) hv.1, lt_of_le_of_lt hv.2 (max_lt hV₁.2 hV₂.2)⟩
    have hcomp : ∀ a : Fin 2,
        |H.b_shift (mkNullVec4 u_c V₁ w) a - H.b_shift (mkNullVec4 u_c V₂ w) a| ≤
          C_K * |V₁ - V₂| := by
      intro a
      let z_baseV := u_c • basisVec4 0 + w.1 • basisVec4 2 + w.2 • basisVec4 3
      have hz_bV_eq : ∀ v : ℝ, z_baseV + v • basisVec4 1 = mkNullVec4 u_c v w := by
        intro v; dsimp [z_baseV, mkNullVec4]; abel
      have hdV : ∀ v ∈ JV, HasDerivWithinAt (fun t => H.b_shift (z_baseV + t • basisVec4 1) a)
          (pderiv4 1 (fun q => H.b_shift q a) (z_baseV + v • basisVec4 1)) JV v := by
        intro v hv
        refine (hderiv_coord a 1 z_baseV v ?_).hasDerivWithinAt
        rw [hz_bV_eq v, H.htarget_eq]
        obtain ⟨c0, c1, c2, c3⟩ := mkNullVec4_apply u_c v w
        show (mkNullVec4 u_c v w) 0 ∈ H.I_u ∧
          (mkNullVec4 u_c v w) 1 ∈ Set.Ioo (-H.V_0) 0 ∧
          ((mkNullVec4 u_c v w) 2, (mkNullVec4 u_c v w) 3) ∈ H.W_ang
        rw [c0, c1, c2, c3]; exact ⟨hu4_sub hu_c, hJV_sub hv, hθ4_sub hw⟩
      have hbV : ∀ v ∈ JV, ‖pderiv4 1 (fun q => H.b_shift q a) (z_baseV + v • basisVec4 1)‖ ≤ C_K := by
        intro v hv; rw [hz_bV_eq v, Real.norm_eq_abs]
        obtain ⟨c0, c1, c2, c3⟩ := mkNullVec4_apply u_c v w
        exact (hdb_entry _ (c0.symm ▸ hu_c) (c1.symm ▸ hJV_sub hv)
          (by rw [c2, c3]; exact hw) a).1
      have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hdV hbV
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      simpa only [hz_bV_eq, Real.norm_eq_abs] using hmvt
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hcomp 0) (hcomp 1)
  have hB_outside : ∀ V ∉ Set.Ioo (-H.V_0) 0, ∀ r θ, B_clamp V r θ = (0, 0) := by
    intro V hV r θ; dsimp [B_clamp]; simp only [hV, ↓reduceIte]
  have hB_inside : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ r ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u),
      ∀ θ ∈ Metric.closedBall θ_0 (4 * δ_θ),
        B_clamp V r θ = (H.b_shift (mkNullVec4 r V θ) 0, H.b_shift (mkNullVec4 r V θ) 1) := by
    intro V hV r hr θ hθ
    dsimp [B_clamp, z_clamp]
    simp only [hV, ↓reduceIte, clamp1D_eq_of_mem hr, clamp2D_eq_of_mem hθ]
  exact ⟨B_clamp, hB_outside, hB_inside, hB_cont_rθ, hB_norm, hB_lip_θ, hB_lip_V⟩

/-- **Volterra Null-Shift Rectification on a Localized Small Box (`exists_volterra_nullShiftFlow_box2`):**
On a localized box `I_3 = [u_0 - 3 δ_u, u_0 + 3 δ_u]`, `B_3 = closedBall θ_0 (3 δ_θ)` satisfying
`32 * (1 + C_K) * δ_u ≤ min δ_θ (1 / 4)`, the backward characteristic flow of `∂_u + b_shift · ∂_θ`
produces a rectified map `Y_ext : ℝ → (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)` and a `V → 0⁻` boundary limit
`Y_0 : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)` that are globally `2 (1 + C_K)`-Lipschitz in `(u, θ)`, slicewise
`(1/2, 2)`-bi-Lipschitz in `θ`, `1`-Lipschitz in `V`, `P`-invariant under `lineDeriv` for every
Lipschitz test function `Ψ : ℝ × ℝ → ℝ`, and preserve transverse shear up to `1 + 2 F_shear`. -/
theorem exists_volterra_nullShiftFlow_box2
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ C_K : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ) (hC_K_nn : 0 ≤ C_K)
    (hsmall_δu : 32 * (1 + C_K) * δ_u ≤ min δ_θ (1 / 4))
    (hu4_sub : Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ H.I_u)
    (hθ4_sub : Metric.closedBall θ_0 (4 * δ_θ) ⊆ H.W_ang)
    (hb_bound : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) ∧
        (screenMatAbsSum2
            (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
              H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
              H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
            C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z)))) :
    ∃ (Y_ext : ℝ → (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)) (Y_0 : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)),
      ContinuousOn (fun p : ℝ × (ℝ × (ℝ × ℝ)) => Y_ext p.1 p.2)
        (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0,
        LipschitzWith (Real.toNNReal (2 * (1 + C_K))) (Y_ext V)) ∧
      LipschitzWith (Real.toNNReal (2 * (1 + C_K))) Y_0 ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ θ : ℝ × ℝ, Y_ext V (u_0, θ) = θ) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ u : ℝ, ∀ θ : ℝ × ℝ,
        dist (Y_ext V (u, θ)) θ ≤ δ_θ) ∧
      (∀ u : ℝ, ∀ θ : ℝ × ℝ, dist (Y_0 (u, θ)) θ ≤ δ_θ) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ x : ℝ × (ℝ × ℝ),
        dist (Y_ext V x) (Y_0 x) ≤ -V) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0,
        ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
        ∀ θ₁ θ₂ : ℝ × ℝ,
          (1 / 2 : ℝ) * dist θ₁ θ₂ ≤ dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) ∧
          dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) ≤ 2 * dist θ₁ θ₂) ∧
      (∀ {C_Ψ : ℝ≥0} {Ψ : ℝ × ℝ → ℝ}, LipschitzWith C_Ψ Ψ →
        ∀ V ∈ Set.Ioo (-H.V_0) 0,
        ∀ u ∈ Set.Ioo (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
        ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
          let z := mkNullVec4 u V θ
          lineDeriv ℝ (fun x : ℝ × (ℝ × ℝ) => Ψ (Y_ext V x)) (u, θ)
            (1, (H.b_shift z 0, H.b_shift z 1)) = 0) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0,
        ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
        ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
          let z := mkNullVec4 u V θ
          let z₀ := mkNullVec4 u_0 V (Y_ext V (u, θ))
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z₀) ≤
            1 + 2 * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z)) := by
  classical
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h12_CK_small1 : 12 * C_K * δ_u ≤ (1 / 2 : ℝ) := by
    have h1 : 32 * (1 + C_K) * δ_u ≤ (1 / 4 : ℝ) := hsmall_δu.trans (min_le_right _ _)
    nlinarith only [h1, hC_K_nn, hδ_u_pos]
  have h6_CK_δθ : 6 * C_K * δ_u ≤ δ_θ := by
    have h1 : 32 * (1 + C_K) * δ_u ≤ δ_θ := hsmall_δu.trans (min_le_left _ _)
    nlinarith only [h1, hC_K_nn, hδ_u_pos]
  obtain ⟨B_clamp, hB_outside, hB_inside, hB_cont_rθ, hB_norm, hB_lip_θ, hB_lip_V⟩ :=
    exists_clamped_shiftField_box2 H hδ_u_pos hδ_θ_pos hC_K_nn hu4_sub hθ4_sub
      (fun z h0 h1 h23 => ⟨(hb_bound z h0 h1 h23).1, (hb_bound z h0 h1 h23).2.1⟩)
  let I_3 : Set ℝ := Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)
  have hu0_I3 : u_0 ∈ I_3 := ⟨by linarith only [hδ_u_pos], by linarith only [hδ_u_pos]⟩
  have : Nonempty ↥I_3 := ⟨⟨u_0, hu0_I3⟩⟩
  have : CompactSpace ↥I_3 := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp_I3 : ℝ → ↥I_3 := fun r => ⟨clamp1D u_0 (3 * δ_u) r, clamp1D_mem u_0 (by positivity) r⟩
  have hclamp_I3_cont : Continuous clamp_I3 := (clamp1D_continuous u_0 (3 * δ_u)).subtype_mk _
  let g_rhs : ℝ → ContinuousMap ↥I_3 (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun V η r =>
    B_clamp V r (η (clamp_I3 r))
  have hg_rhs_cont : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ η : ContinuousMap ↥I_3 (ℝ × ℝ),
      Continuous (g_rhs V η) := fun V hV η =>
    (hB_cont_rθ V hV).comp (continuous_id.prodMk (η.continuous.comp hclamp_I3_cont))
  have hg_rhs_zero : ∀ V ∉ Set.Ioo (-H.V_0) 0, ∀ η : ContinuousMap ↥I_3 (ℝ × ℝ),
      g_rhs V η = fun _ => (0, 0) := by
    intro V hV η; ext r <;> simp [g_rhs, hB_outside V hV]
  have hg_rhs_all_cont : ∀ V : ℝ, ∀ η : ContinuousMap ↥I_3 (ℝ × ℝ),
      Continuous (g_rhs V η) := by
    intro V η
    by_cases hV : V ∈ Set.Ioo (-H.V_0) 0
    · exact hg_rhs_cont V hV η
    · rw [hg_rhs_zero V hV η]; exact continuous_const
  let T_op : ℝ → ℝ → (ℝ × ℝ) → ContinuousMap ↥I_3 (ℝ × ℝ) → ContinuousMap ↥I_3 (ℝ × ℝ) :=
    fun V u θ η =>
      ⟨fun s : ↥I_3 => θ + ∫ r in (clamp1D u_0 (3 * δ_u) u)..(s : ℝ), g_rhs V η r,
        continuous_const.add
          (((intervalIntegral.continuous_primitive
              (fun a b => (hg_rhs_all_cont V η).intervalIntegrable a b)
              (clamp1D u_0 (3 * δ_u) u))).comp continuous_subtype_val)⟩
  have hT_contract : ∀ (V u : ℝ) (θ : ℝ × ℝ),
      ContractingWith (1 / 2 : ℝ≥0) (T_op V u θ) := by
    intro V u θ
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun η₁ η₂ => ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ContinuousMap.dist_le (by positivity)]
    intro s
    dsimp [T_op]
    rw [dist_add_left, dist_eq_norm,
      ← intervalIntegral.integral_sub
        ((hg_rhs_all_cont V η₁).intervalIntegrable _ _)
        ((hg_rhs_all_cont V η₂).intervalIntegrable _ _)]
    have hlen : |(s : ℝ) - clamp1D u_0 (3 * δ_u) u| ≤ 6 * δ_u := by
      have hs := s.2
      have hu := clamp1D_mem u_0 (by positivity : 0 ≤ 3 * δ_u) u
      rw [abs_le]; exact ⟨by linarith only [hs.1, hu.2], by linarith only [hs.2, hu.1]⟩
    by_cases hV : V ∈ Set.Ioo (-H.V_0) 0
    · have hpt : ∀ r ∈ Set.uIoc (clamp1D u_0 (3 * δ_u) u) (s : ℝ),
          ‖g_rhs V η₁ r - g_rhs V η₂ r‖ ≤ 2 * C_K * dist η₁ η₂ := fun r _ =>
        (hB_lip_θ V hV r _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by positivity))
      calc
        ‖∫ r in (clamp1D u_0 (3 * δ_u) u)..(s : ℝ), (g_rhs V η₁ r - g_rhs V η₂ r)‖
          ≤ (2 * C_K * dist η₁ η₂) * |(s : ℝ) - clamp1D u_0 (3 * δ_u) u| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ ≤ (2 * C_K * dist η₁ η₂) * (6 * δ_u) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (12 * C_K * δ_u) * dist η₁ η₂ := by ring
        _ ≤ (1 / 2 : ℝ) * dist η₁ η₂ :=
            mul_le_mul_of_nonneg_right h12_CK_small1 dist_nonneg
    · simp only [hg_rhs_zero V hV, sub_self, intervalIntegral.integral_zero, norm_zero]
      positivity
  let η_sol : ℝ → ℝ → (ℝ × ℝ) → ContinuousMap ↥I_3 (ℝ × ℝ) := fun V u θ =>
    ContractingWith.fixedPoint (T_op V u θ) (hT_contract V u θ)
  have hη_fp : ∀ V u θ s,
      η_sol V u θ s =
        θ + ∫ r in (clamp1D u_0 (3 * δ_u) u)..(s : ℝ), g_rhs V (η_sol V u θ) r := by
    intro V u θ s
    have h := ContractingWith.fixedPoint_isFixedPt (hT_contract V u θ)
    exact congrArg (fun f : ContinuousMap ↥I_3 (ℝ × ℝ) => f s) h.symm
  let Y_ext : ℝ → (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) := fun V x =>
    η_sol V x.1 x.2 ⟨u_0, hu0_I3⟩
  have hY_base : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ θ : ℝ × ℝ, Y_ext V (u_0, θ) = θ := by
    intro V _ θ
    dsimp [Y_ext]
    rw [hη_fp, clamp1D_eq_of_mem hu0_I3, intervalIntegral.integral_same, add_zero]
  have hη_drift : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ (u : ℝ) (θ : ℝ × ℝ) (s : ↥I_3),
      dist (η_sol V u θ s) θ ≤ δ_θ := by
    intro V hV u θ s
    rw [hη_fp, dist_eq_norm, add_sub_cancel_left]
    have hlen : |(s : ℝ) - clamp1D u_0 (3 * δ_u) u| ≤ 6 * δ_u := by
      have hs := s.2
      have hu := clamp1D_mem u_0 (by positivity : 0 ≤ 3 * δ_u) u
      rw [abs_le]; exact ⟨by linarith only [hs.1, hu.2], by linarith only [hs.2, hu.1]⟩
    calc
      ‖∫ r in (clamp1D u_0 (3 * δ_u) u)..(s : ℝ), g_rhs V (η_sol V u θ) r‖
        ≤ C_K * |(s : ℝ) - clamp1D u_0 (3 * δ_u) u| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hB_norm V hV r _
      _ ≤ C_K * (6 * δ_u) := mul_le_mul_of_nonneg_left hlen hC_K_nn
      _ = 6 * C_K * δ_u := by ring
      _ ≤ δ_θ := h6_CK_δθ
  have hη_semigroup : ∀ (V : ℝ) {u : ℝ} (hu : u ∈ I_3) (θ : ℝ × ℝ) (s₁ : ↥I_3),
      η_sol V (s₁ : ℝ) (η_sol V u θ s₁) = η_sol V u θ := by
    intro V u hu θ s₁
    symm
    refine (hT_contract V (s₁ : ℝ) (η_sol V u θ s₁)).fixedPoint_unique ?_
    apply ContinuousMap.ext; intro s
    dsimp [T_op]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hg_rhs_all_cont V (η_sol V u θ)).intervalIntegrable (μ := MeasureTheory.volume)
        (clamp1D u_0 (3 * δ_u) u) (s₁ : ℝ))
      ((hg_rhs_all_cont V (η_sol V u θ)).intervalIntegrable (μ := MeasureTheory.volume)
        (s₁ : ℝ) (s : ℝ))
    rw [hη_fp V u θ s₁, clamp1D_eq_of_mem s₁.2, add_assoc, hadj, ← hη_fp V u θ s]
  have hη_param_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ (u₁ u₂ : ℝ) (θ₁ θ₂ : ℝ × ℝ),
      dist (η_sol V u₁ θ₁) (η_sol V u₂ θ₂) ≤ 2 * dist θ₁ θ₂ + 2 * C_K * |u₁ - u₂| := by
    intro V hV u₁ u₂ θ₁ θ₂
    let D := dist (η_sol V u₁ θ₁) (η_sol V u₂ θ₂)
    have hD_le : D ≤ dist θ₁ θ₂ + C_K * |u₁ - u₂| + (1 / 2 : ℝ) * D := by
      refine (ContinuousMap.dist_le (by positivity)).mpr fun s => ?_
      rw [hη_fp V u₁ θ₁ s, hη_fp V u₂ θ₂ s]
      let uc₁ := clamp1D u_0 (3 * δ_u) u₁
      let uc₂ := clamp1D u_0 (3 * δ_u) u₂
      let g₁ := g_rhs V (η_sol V u₁ θ₁)
      let g₂ := g_rhs V (η_sol V u₂ θ₂)
      have hsplit : (θ₁ + ∫ r in uc₁..(s : ℝ), g₁ r) - (θ₂ + ∫ r in uc₂..(s : ℝ), g₂ r) =
          (θ₁ - θ₂) + (∫ r in uc₁..uc₂, g₁ r) + (∫ r in uc₂..(s : ℝ), (g₁ r - g₂ r)) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((hg_rhs_cont V hV (η_sol V u₁ θ₁)).intervalIntegrable (μ := MeasureTheory.volume) uc₁ uc₂)
          ((hg_rhs_cont V hV (η_sol V u₁ θ₁)).intervalIntegrable (μ := MeasureTheory.volume) uc₂ (s : ℝ))
        have hsub := intervalIntegral.integral_sub
          ((hg_rhs_cont V hV (η_sol V u₁ θ₁)).intervalIntegrable (μ := MeasureTheory.volume) uc₂ (s : ℝ))
          ((hg_rhs_cont V hV (η_sol V u₂ θ₂)).intervalIntegrable (μ := MeasureTheory.volume) uc₂ (s : ℝ))
        rw [← hadj, hsub]; abel
      rw [dist_eq_norm, hsplit]
      have htri : ‖(θ₁ - θ₂) + (∫ r in uc₁..uc₂, g₁ r) + (∫ r in uc₂..(s : ℝ), (g₁ r - g₂ r))‖ ≤
          ‖θ₁ - θ₂‖ + ‖∫ r in uc₁..uc₂, g₁ r‖ + ‖∫ r in uc₂..(s : ℝ), (g₁ r - g₂ r)‖ := norm_add₃_le
      have hb1 : ‖θ₁ - θ₂‖ = dist θ₁ θ₂ := (dist_eq_norm θ₁ θ₂).symm
      have hb2 : ‖∫ r in uc₁..uc₂, g₁ r‖ ≤ C_K * |u₁ - u₂| :=
        (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hB_norm V hV r _).trans
          (mul_le_mul_of_nonneg_left (clamp1D_abs_sub_le u_0 (3 * δ_u) u₂ u₁ |>.trans_eq
            (abs_sub_comm u₂ u₁)) hC_K_nn)
      have hlen : |(s : ℝ) - uc₂| ≤ 6 * δ_u := by
        have hs := s.2; have hu := clamp1D_mem u_0 (by positivity : 0 ≤ 3 * δ_u) u₂
        rw [abs_le]; exact ⟨by linarith only [hs.1, hu.2], by linarith only [hs.2, hu.1]⟩
      have hb3 : ‖∫ r in uc₂..(s : ℝ), (g₁ r - g₂ r)‖ ≤ (1 / 2 : ℝ) * D := by
        calc ‖∫ r in uc₂..(s : ℝ), (g₁ r - g₂ r)‖
            ≤ (2 * C_K * D) * |(s : ℝ) - uc₂| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun r _ =>
                (hB_lip_θ V hV r _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by positivity))
          _ ≤ (2 * C_K * D) * (6 * δ_u) := mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = (12 * C_K * δ_u) * D := by ring
          _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right h12_CK_small1 dist_nonneg
      linarith only [htri, hb1, hb2, hb3]
    linarith only [hD_le]
  have hY_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      LipschitzWith (Real.toNNReal (2 * (1 + C_K))) (Y_ext V) := by
    intro V hV
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 := (ContinuousMap.dist_apply_le_dist ⟨u_0, hu0_I3⟩).trans
      (hη_param_lip V hV x₁.1 x₂.1 x₁.2 x₂.2)
    have hd1 : |x₁.1 - x₂.1| ≤ dist x₁ x₂ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : dist x₁.2 x₂.2 ≤ dist x₁ x₂ := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have hm1 := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ 2 * C_K by positivity)
    linarith only [h1, hd2, hm1, dist_nonneg (x := x₁) (y := x₂)]
  have hY_bilip : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ u ∈ I_3, ∀ θ₁ θ₂ : ℝ × ℝ,
      (1 / 2 : ℝ) * dist θ₁ θ₂ ≤ dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) ∧
      dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) ≤ 2 * dist θ₁ θ₂ := by
    intro V hV u hu θ₁ θ₂
    have hup : dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) ≤ 2 * dist θ₁ θ₂ := by
      have h := (ContinuousMap.dist_apply_le_dist ⟨u_0, hu0_I3⟩).trans
        (hη_param_lip V hV u u θ₁ θ₂)
      simpa only [sub_self, abs_zero, mul_zero, add_zero] using h
    have hinv : ∀ θ : ℝ × ℝ, η_sol V u_0 (Y_ext V (u, θ)) ⟨u, hu⟩ = θ := by
      intro θ
      have hsg := hη_semigroup V hu θ ⟨u_0, hu0_I3⟩
      have h1 := congrArg (fun f : ContinuousMap ↥I_3 (ℝ × ℝ) => f ⟨u, hu⟩) hsg
      dsimp only [Y_ext]
      rw [h1, hη_fp V u θ ⟨u, hu⟩, clamp1D_eq_of_mem hu, intervalIntegral.integral_same, add_zero]
    have hlo : dist θ₁ θ₂ ≤ 2 * dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) := by
      calc dist θ₁ θ₂
          = dist (η_sol V u_0 (Y_ext V (u, θ₁)) ⟨u, hu⟩)
              (η_sol V u_0 (Y_ext V (u, θ₂)) ⟨u, hu⟩) := by rw [hinv θ₁, hinv θ₂]
        _ ≤ dist (η_sol V u_0 (Y_ext V (u, θ₁))) (η_sol V u_0 (Y_ext V (u, θ₂))) :=
            ContinuousMap.dist_apply_le_dist _
        _ ≤ 2 * dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) + 2 * C_K * |u_0 - u_0| :=
            hη_param_lip V hV u_0 u_0 _ _
        _ = 2 * dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)) := by simp
    exact ⟨by linarith only [hlo], hup⟩
  have hη_V_lip : ∀ V₁ ∈ Set.Ioo (-H.V_0) 0, ∀ V₂ ∈ Set.Ioo (-H.V_0) 0,
      ∀ (u : ℝ) (θ : ℝ × ℝ),
      dist (η_sol V₁ u θ) (η_sol V₂ u θ) ≤ |V₁ - V₂| := by
    intro V₁ hV₁ V₂ hV₂ u θ
    let DV := dist (η_sol V₁ u θ) (η_sol V₂ u θ)
    have hDV_le : DV ≤ (1 / 2 : ℝ) * |V₁ - V₂| + (1 / 2 : ℝ) * DV := by
      refine (ContinuousMap.dist_le (by positivity)).mpr fun s => ?_
      rw [hη_fp V₁ u θ s, hη_fp V₂ u θ s, dist_add_left, dist_eq_norm,
        ← intervalIntegral.integral_sub
          ((hg_rhs_cont V₁ hV₁ (η_sol V₁ u θ)).intervalIntegrable _ _)
          ((hg_rhs_cont V₂ hV₂ (η_sol V₂ u θ)).intervalIntegrable _ _)]
      have hlen : |(s : ℝ) - clamp1D u_0 (3 * δ_u) u| ≤ 6 * δ_u := by
        have hs := s.2; have hu := clamp1D_mem u_0 (by positivity : 0 ≤ 3 * δ_u) u
        rw [abs_le]; exact ⟨by linarith only [hs.1, hu.2], by linarith only [hs.2, hu.1]⟩
      have hpt : ∀ r ∈ Set.uIoc (clamp1D u_0 (3 * δ_u) u) (s : ℝ),
          ‖g_rhs V₁ (η_sol V₁ u θ) r - g_rhs V₂ (η_sol V₂ u θ) r‖ ≤
            C_K * |V₁ - V₂| + 2 * C_K * DV := by
        intro r _
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (B_clamp V₁ r (η_sol V₁ u θ (clamp_I3 r)))
          (B_clamp V₂ r (η_sol V₁ u θ (clamp_I3 r)))
          (B_clamp V₂ r (η_sol V₂ u θ (clamp_I3 r)))
        have h1 := hB_lip_V V₁ hV₁ V₂ hV₂ r (η_sol V₁ u θ (clamp_I3 r))
        have h2 : ‖B_clamp V₂ r (η_sol V₁ u θ (clamp_I3 r)) -
            B_clamp V₂ r (η_sol V₂ u θ (clamp_I3 r))‖ ≤ 2 * C_K * DV :=
          (hB_lip_θ V₂ hV₂ r _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (clamp_I3 r)) (by positivity))
        linarith only [htri, h1, h2]
      calc ‖∫ r in (clamp1D u_0 (3 * δ_u) u)..(s : ℝ),
            (g_rhs V₁ (η_sol V₁ u θ) r - g_rhs V₂ (η_sol V₂ u θ) r)‖
          ≤ (C_K * |V₁ - V₂| + 2 * C_K * DV) * |(s : ℝ) - clamp1D u_0 (3 * δ_u) u| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ ≤ (C_K * |V₁ - V₂| + 2 * C_K * DV) * (6 * δ_u) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (6 * C_K * δ_u) * |V₁ - V₂| + (12 * C_K * δ_u) * DV := by ring
        _ ≤ (1 / 2 : ℝ) * |V₁ - V₂| + (1 / 2 : ℝ) * DV := by
            have m1 := mul_le_mul_of_nonneg_right
              (by linarith only [h12_CK_small1, hC_K_nn, hδ_u_pos] : 6 * C_K * δ_u ≤ 1 / 2)
              (abs_nonneg (V₁ - V₂))
            have m2 : (12 * C_K * δ_u) * DV ≤ (1 / 2 : ℝ) * DV := mul_le_mul_of_nonneg_right h12_CK_small1 dist_nonneg
            linarith only [m1, m2]
    linarith only [hDV_le]
  have hY_joint_cont : ContinuousOn (fun p : ℝ × (ℝ × (ℝ × ℝ)) => Y_ext p.1 p.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let L_x : ℝ := 2 * (1 + C_K)
    refine ⟨min (ε / 2) (ε / (2 * L_x)), lt_min (half_pos hε) (div_pos hε (by positivity)), ?_⟩
    intro p hp hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hV_d : |p.1 - p₀.1| < ε / 2 :=
      lt_of_lt_of_le (by simpa only [Real.dist_eq] using hdist.1) (min_le_left _ _)
    have hx_d : dist p.2 p₀.2 < ε / (2 * L_x) :=
      lt_of_lt_of_le hdist.2 (min_le_right _ _)
    have h1 : dist (Y_ext p.1 p.2) (Y_ext p₀.1 p.2) ≤ |p.1 - p₀.1| :=
      (ContinuousMap.dist_apply_le_dist ⟨u_0, hu0_I3⟩).trans (hη_V_lip p.1 hp.1 p₀.1 hp₀.1 p.2.1 p.2.2)
    have h2 : dist (Y_ext p₀.1 p.2) (Y_ext p₀.1 p₀.2) ≤ L_x * dist p.2 p₀.2 := by
      have hlip := (hY_lip p₀.1 hp₀.1).dist_le_mul p.2 p₀.2
      rwa [Real.coe_toNNReal _ (by positivity)] at hlip
    have h2' : L_x * dist p.2 p₀.2 < ε / 2 := by
      have hLx_pos : 0 < L_x := by dsimp [L_x]; positivity
      calc L_x * dist p.2 p₀.2 < L_x * (ε / (2 * L_x)) :=
            mul_lt_mul_of_pos_left hx_d hLx_pos
        _ = ε / 2 := by field_simp [hLx_pos.ne']
    exact lt_of_le_of_lt (dist_triangle _ (Y_ext p₀.1 p.2) _) (by linarith only [h1, hV_d, h2, h2'])
  let V_seq0 : ℕ → ℝ := fun k => -H.V_0 / ((k : ℝ) + 2)
  have hV_seq_mem : ∀ k : ℕ, V_seq0 k ∈ Set.Ioo (-H.V_0) 0 := by
    intro k
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨?_, ?_⟩
    · dsimp [V_seq0]; rw [lt_div_iff₀ (by positivity)]; nlinarith [H.hV_0_pos, hk2]
    · dsimp [V_seq0]; exact div_neg_of_neg_of_pos (neg_neg_of_pos H.hV_0_pos) (by positivity)
  have hV_seq_tend : Filter.Tendsto V_seq0 Filter.atTop (𝓝 (0 : ℝ)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [V_seq0, div_eq_mul_inv] using h1.const_mul (-H.V_0)
  have hY0_cauchy : ∀ x : ℝ × (ℝ × ℝ), CauchySeq (fun k : ℕ => Y_ext (V_seq0 k) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hV_seq_tend) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm0 := hN m hm; rw [Real.dist_eq, sub_zero] at hm0
    have hn0 := hN n hn; rw [Real.dist_eq, sub_zero] at hn0
    calc dist (Y_ext (V_seq0 m) x) (Y_ext (V_seq0 n) x)
        ≤ |V_seq0 m - V_seq0 n| :=
          (ContinuousMap.dist_apply_le_dist ⟨u_0, hu0_I3⟩).trans
            (hη_V_lip _ (hV_seq_mem m) _ (hV_seq_mem n) x.1 x.2)
      _ ≤ |V_seq0 m| + |V_seq0 n| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add hm0 hn0
      _ = ε := add_halves ε
  let Y_0 : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) := fun x =>
    limUnder Filter.atTop (fun k : ℕ => Y_ext (V_seq0 k) x)
  have hY0_tend : ∀ x : ℝ × (ℝ × ℝ),
      Filter.Tendsto (fun k : ℕ => Y_ext (V_seq0 k) x) Filter.atTop (𝓝 (Y_0 x)) :=
    fun x => (hY0_cauchy x).tendsto_limUnder
  have hY0_lip : LipschitzWith (Real.toNNReal (2 * (1 + C_K))) Y_0 := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    exact le_of_tendsto ((hY0_tend x₁).dist (hY0_tend x₂))
      (Filter.Eventually.of_forall fun k => (hY_lip _ (hV_seq_mem k)).dist_le_mul x₁ x₂)
  have hY0_drift : ∀ u : ℝ, ∀ θ : ℝ × ℝ, dist (Y_0 (u, θ)) θ ≤ δ_θ := fun u θ =>
    le_of_tendsto ((hY0_tend (u, θ)).dist tendsto_const_nhds)
      (Filter.Eventually.of_forall fun k => hη_drift _ (hV_seq_mem k) u θ ⟨u_0, hu0_I3⟩)

  have hY_to_Y0' : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ x : ℝ × (ℝ × ℝ),
      dist (Y_ext V x) (Y_0 x) ≤ -V := by
    intro V hV x
    have hlim_rhs : Filter.Tendsto (fun k : ℕ => |V - V_seq0 k|) Filter.atTop (𝓝 (-V)) := by
      simpa only [sub_zero, abs_of_neg hV.2] using
        ((tendsto_const_nhds (x := V)).sub hV_seq_tend).abs
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hY0_tend x)) hlim_rhs
      (Filter.Eventually.of_forall fun k =>
        (ContinuousMap.dist_apply_le_dist ⟨u_0, hu0_I3⟩).trans (hη_V_lip V hV _ (hV_seq_mem k) x.1 x.2))
  have hY_P_inv : ∀ {C_Ψ : ℝ≥0} {Ψ : ℝ × ℝ → ℝ}, LipschitzWith C_Ψ Ψ →
      ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Ioo (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
        let z := mkNullVec4 u V θ
        lineDeriv ℝ (fun x : ℝ × (ℝ × ℝ) => Ψ (Y_ext V x)) (u, θ)
          (1, (H.b_shift z 0, H.b_shift z 1)) = 0 := by
    intro C_Ψ Ψ hΨ V hV u hu_open θ hθ2 z
    have hu : u ∈ I_3 := ⟨hu_open.1.le, hu_open.2.le⟩
    let b_pt : ℝ × ℝ := (H.b_shift z 0, H.b_shift z 1)
    let γ_ext : ℝ → ℝ × ℝ := fun s =>
      θ + ∫ r in u..s, g_rhs V (η_sol V u θ) r
    have hγ_u : γ_ext u = θ := by simp [γ_ext]
    have hg_at_u : g_rhs V (η_sol V u θ) u = b_pt := by
      dsimp [g_rhs, clamp_I3]
      have hη_u : η_sol V u θ ⟨clamp1D u_0 (3 * δ_u) u, clamp1D_mem u_0 (by positivity) u⟩ = θ := by
        have heq_sub : (⟨clamp1D u_0 (3 * δ_u) u, clamp1D_mem u_0 (by positivity) u⟩ : ↥I_3) = ⟨u, hu⟩ :=
          Subtype.ext (clamp1D_eq_of_mem hu)
        rw [heq_sub, hη_fp V u θ ⟨u, hu⟩, clamp1D_eq_of_mem hu, intervalIntegral.integral_same, add_zero]
      rw [hη_u]
      exact hB_inside V hV u ⟨by linarith [hu.1, hδ_u_pos], by linarith [hu.2, hδ_u_pos]⟩ θ
        (Metric.closedBall_subset_closedBall (by linarith [hδ_θ_pos]) hθ2)
    have hγ_deriv : HasDerivAt γ_ext b_pt u := by
      have hd := intervalIntegral.integral_hasDerivAt_right
        ((hg_rhs_cont V hV (η_sol V u θ)).intervalIntegrable u u)
        ((hg_rhs_cont V hV (η_sol V u θ)).stronglyMeasurableAtFilter _ _)
        (hg_rhs_cont V hV (η_sol V u θ)).continuousAt
      rw [hg_at_u] at hd
      simpa [γ_ext] using hd.const_add θ
    have hγ_t_deriv : HasDerivAt (fun t : ℝ => γ_ext (u + t)) b_pt 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add u
      have h2 : HasDerivAt γ_ext b_pt (u + 0) := by simpa only [add_zero] using hγ_deriv
      have hs := h2.scomp (0 : ℝ) h1; rw [one_smul] at hs; exact hs
    have hsl : Filter.Tendsto (fun t : ℝ => t⁻¹ • (γ_ext (u + t) - θ - t • b_pt))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
      have ht := tendsto_sub_nhds_zero_iff.mpr (hasDerivAt_iff_tendsto_slope_zero.mp hγ_t_deriv)
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht0
      have hne : t ≠ 0 := ht0
      simp only [zero_add, add_zero, hγ_u, smul_sub, inv_smul_smul₀ hne]
    let F_Ψ : ℝ × (ℝ × ℝ) → ℝ := fun x => Ψ (Y_ext V x)
    have hF_lip : LipschitzWith (C_Ψ * Real.toNNReal (2 * (1 + C_K))) F_Ψ :=
      hΨ.comp (hY_lip V hV)
    let L_tot : ℝ := ((C_Ψ * Real.toNNReal (2 * (1 + C_K)) : ℝ≥0) : ℝ)
    have hline_0 : HasLineDerivAt ℝ F_Ψ 0 (u, θ) (1, b_pt) := by
      rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
      have hnhds : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), u + t ∈ I_3 := by
        have hcont : ContinuousAt (fun t : ℝ => u + t) 0 :=
          (continuous_const.add continuous_id).continuousAt
        have ho : Set.Ioo (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∈ 𝓝 (u + 0) := by
          rw [add_zero]; exact isOpen_Ioo.mem_nhds hu_open
        exact Filter.mem_of_superset (nhdsWithin_le_nhds (hcont.preimage_mem_nhds ho))
          fun t ht => ⟨ht.1.le, ht.2.le⟩
      have hnorm_tend : Filter.Tendsto
          (fun t : ℝ => L_tot * ‖t⁻¹ • (γ_ext (u + t) - θ - t • b_pt)‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (hsl.norm.const_mul L_tot)
      refine squeeze_zero_norm' ?_ hnorm_tend
      filter_upwards [self_mem_nhdsWithin, hnhds] with t ht0 hut
      have hY_const : F_Ψ (u + t, γ_ext (u + t)) = F_Ψ (u, θ) := by
        dsimp [F_Ψ]
        congr 1
        have hγ_eq : γ_ext (u + t) = η_sol V u θ ⟨u + t, hut⟩ := by
          dsimp [γ_ext]
          rw [hη_fp V u θ ⟨u + t, hut⟩, clamp1D_eq_of_mem hu]
        rw [hγ_eq]
        have hsg := congrArg (fun f : ContinuousMap ↥I_3 (ℝ × ℝ) => f ⟨u_0, hu0_I3⟩)
          (hη_semigroup V hu θ ⟨u + t, hut⟩)
        exact hsg
      have hpt_eq : (u, θ) + t • ((1 : ℝ), b_pt) = (u + t, θ + t • b_pt) := by
        ext <;> simp
      simp only [zero_add, zero_smul, add_zero]
      rw [hpt_eq, ← hY_const, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |t⁻¹| * |F_Ψ (u + t, θ + t • b_pt) - F_Ψ (u + t, γ_ext (u + t))|
          ≤ |t⁻¹| * (L_tot * dist (u + t, θ + t • b_pt) (u + t, γ_ext (u + t))) :=
            mul_le_mul_of_nonneg_left
              (by rw [← Real.dist_eq]; exact hF_lip.dist_le_mul _ _) (abs_nonneg _)
        _ = L_tot * (|t⁻¹| * ‖γ_ext (u + t) - θ - t • b_pt‖) := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm,
              sub_sub]
            ring
        _ = L_tot * ‖t⁻¹ • (γ_ext (u + t) - θ - t • b_pt)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
    exact hline_0.lineDeriv
  have hY_shear : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ u ∈ I_3, ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
      let z := mkNullVec4 u V θ
      let z₀ := mkNullVec4 u_0 V (Y_ext V (u, θ))
      screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z₀) ≤
        1 + 2 * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) := by
    intro V hV u hu θ hθ2 z z₀
    let γ_ext : ℝ → ℝ × ℝ := fun s =>
      θ + ∫ r in u..s, g_rhs V (η_sol V u θ) r
    have hγ_eq_I3 : ∀ s : ℝ, ∀ hs : s ∈ I_3, γ_ext s = η_sol V u θ ⟨s, hs⟩ := by
      intro s hs
      dsimp [γ_ext]; rw [hη_fp V u θ ⟨s, hs⟩, clamp1D_eq_of_mem hu]
    have hγ_in_B3 : ∀ s ∈ I_3, γ_ext s ∈ Metric.closedBall θ_0 (3 * δ_θ) := by
      intro s hs
      rw [hγ_eq_I3 s hs]
      rw [Metric.mem_closedBall] at hθ2 ⊢
      exact (dist_triangle _ θ θ_0).trans (by linarith [hη_drift V hV u θ ⟨s, hs⟩, hθ2])
    let z_c : ℝ → Vec4 := fun s => mkNullVec4 s V (γ_ext s)
    have hzc_box4 : ∀ s ∈ I_3,
        (z_c s) 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ∧
        (z_c s) 1 ∈ Set.Ioo (-H.V_0) 0 ∧
        ((z_c s) 2, (z_c s) 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
      intro s hs
      obtain ⟨c0, c1, c2, c3⟩ := mkNullVec4_apply s V (γ_ext s)
      dsimp only [z_c]; rw [c0, c1, c2, c3, Prod.mk.eta]
      exact ⟨⟨by linarith [hs.1, hδ_u_pos], by linarith [hs.2, hδ_u_pos]⟩, hV,
        Metric.closedBall_subset_closedBall (by linarith [hδ_θ_pos]) (hγ_in_B3 s hs)⟩
    have hzc_targ : ∀ s ∈ I_3, z_c s ∈ H.c_ch.target := by
      intro s hs
      obtain ⟨c0, c1, c23⟩ := hzc_box4 s hs
      rw [H.htarget_eq]; exact ⟨hu4_sub c0, c1, hθ4_sub c23⟩
    have hγ_deriv_I3 : ∀ s ∈ I_3,
        HasDerivAt γ_ext (H.b_shift (z_c s) 0, H.b_shift (z_c s) 1) s := by
      intro s hs
      have hd := intervalIntegral.integral_hasDerivAt_right
        ((hg_rhs_cont V hV (η_sol V u θ)).intervalIntegrable u s)
        ((hg_rhs_cont V hV (η_sol V u θ)).stronglyMeasurableAtFilter _ _)
        (hg_rhs_cont V hV (η_sol V u θ)).continuousAt
      have hg_s : g_rhs V (η_sol V u θ) s = (H.b_shift (z_c s) 0, H.b_shift (z_c s) 1) := by
        dsimp [g_rhs, clamp_I3]
        have hsub : (⟨clamp1D u_0 (3 * δ_u) s, clamp1D_mem u_0 (by positivity) s⟩ : ↥I_3) = ⟨s, hs⟩ :=
          Subtype.ext (clamp1D_eq_of_mem hs)
        rw [hsub, ← hγ_eq_I3 s hs]
        exact hB_inside V hV s ⟨by linarith [hs.1, hδ_u_pos], by linarith [hs.2, hδ_u_pos]⟩
          (γ_ext s) (Metric.closedBall_subset_closedBall (by linarith [hδ_θ_pos]) (hγ_in_B3 s hs))
      rw [hg_s] at hd
      simpa [γ_ext] using hd.const_add θ
    have hzc_deriv : ∀ s ∈ I_3,
        HasDerivAt z_c
          (basisVec4 0 + H.b_shift (z_c s) 0 • basisVec4 2 + H.b_shift (z_c s) 1 • basisVec4 3) s := by
      intro s hs
      have hdγ := hγ_deriv_I3 s hs
      have hd1 : HasDerivAt (fun r : ℝ => (γ_ext r).1) (H.b_shift (z_c s) 0) s := hdγ.fst
      have hd2 : HasDerivAt (fun r : ℝ => (γ_ext r).2) (H.b_shift (z_c s) 1) s := hdγ.snd
      have h0 : HasDerivAt (fun r : ℝ => r • basisVec4 0) (basisVec4 0) s := by
        simpa using (hasDerivAt_id s).smul_const (basisVec4 0)
      have h1 : HasDerivAt (fun _ : ℝ => V • basisVec4 1) 0 s := hasDerivAt_const s _
      have h2 : HasDerivAt (fun r : ℝ => (γ_ext r).1 • basisVec4 2)
          (H.b_shift (z_c s) 0 • basisVec4 2) s := hd1.smul_const (basisVec4 2)
      have h3 : HasDerivAt (fun r : ℝ => (γ_ext r).2 • basisVec4 3)
          (H.b_shift (z_c s) 1 • basisVec4 3) s := hd2.smul_const (basisVec4 3)
      simpa only [z_c, mkNullVec4, add_zero] using (((h0.fun_add h1).fun_add h2).fun_add h3)
    let F_sh : ℝ → ℝ := fun s => screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (z_c s))
    have hzc_cont : ContinuousOn z_c I_3 := fun s hs =>
      (hzc_deriv s hs).continuousAt.continuousWithinAt
    have hF_sh_cont : ContinuousOn F_sh I_3 := by
      refine continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ => ?_
      have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun w => H.γ_ch w a b)) H.c_ch.target :=
        contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)
      exact (hsm.continuousOn.comp hzc_cont hzc_targ).abs
    obtain ⟨s_max, hs_max, hF_max⟩ := isCompact_Icc.exists_isMaxOn ⟨u_0, hu0_I3⟩ hF_sh_cont
    let M_max : ℝ := F_sh s_max
    have hM_ge : ∀ s ∈ I_3, F_sh s ≤ M_max := fun s hs => isMaxOn_iff.mp hF_max s hs
    have hM_nn : 0 ≤ M_max :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hg_ab_diff : ∀ (a b : Fin 2) (s : ℝ), s ∈ I_3 →
        |pderiv4 1 (fun w => H.γ_ch w a b) (z_c s) -
          pderiv4 1 (fun w => H.γ_ch w a b) (z_c u)| ≤
          6 * C_K * δ_u * (1 + M_max) := by
      intro a b s hs
      let φ_ab : Vec4 → ℝ := pderiv4 1 (fun w => H.γ_ch w a b)
      have hφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ_ab H.c_ch.target :=
        contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)
      have hd_ab : ∀ r ∈ I_3, HasDerivWithinAt (fun t => φ_ab (z_c t))
          (pderiv4 0 φ_ab (z_c r) +
            H.b_shift (z_c r) 0 * pderiv4 2 φ_ab (z_c r) +
            H.b_shift (z_c r) 1 * pderiv4 3 φ_ab (z_c r)) I_3 r := by
        intro r hr
        have hdiff_φ : DifferentiableAt ℝ φ_ab (z_c r) :=
          ((hφ_sm.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds (hzc_targ r hr))).differentiableAt
            one_ne_zero
        have hcomp : HasDerivAt (fun t => φ_ab (z_c t))
            ((fderiv ℝ φ_ab (z_c r))
              (basisVec4 0 + H.b_shift (z_c r) 0 • basisVec4 2 +
                H.b_shift (z_c r) 1 • basisVec4 3)) r :=
          hdiff_φ.hasFDerivAt.comp_hasDerivAt r (hzc_deriv r hr)
        have hval : (fderiv ℝ φ_ab (z_c r))
            (basisVec4 0 + H.b_shift (z_c r) 0 • basisVec4 2 +
              H.b_shift (z_c r) 1 • basisVec4 3) =
            pderiv4 0 φ_ab (z_c r) +
              H.b_shift (z_c r) 0 * pderiv4 2 φ_ab (z_c r) +
              H.b_shift (z_c r) 1 * pderiv4 3 φ_ab (z_c r) := by
          rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
        rw [hval] at hcomp
        exact hcomp.hasDerivWithinAt
      have hb_ab : ∀ r ∈ I_3,
          ‖pderiv4 0 φ_ab (z_c r) +
            H.b_shift (z_c r) 0 * pderiv4 2 φ_ab (z_c r) +
            H.b_shift (z_c r) 1 * pderiv4 3 φ_ab (z_c r)‖ ≤ C_K * (1 + M_max) := by
        intro r hr
        rw [Real.norm_eq_abs]
        obtain ⟨c0, c1, c23⟩ := hzc_box4 r hr
        have hcross := (hb_bound (z_c r) c0 c1 c23).2.2
        have hle_sum : |pderiv4 0 φ_ab (z_c r) +
            H.b_shift (z_c r) 0 * pderiv4 2 φ_ab (z_c r) +
            H.b_shift (z_c r) 1 * pderiv4 3 φ_ab (z_c r)| ≤
            screenMatAbsSum2
              (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) (z_c r) +
                H.b_shift (z_c r) 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) (z_c r) +
                H.b_shift (z_c r) 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) (z_c r)) := by
          let M_cr := pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) (z_c r) +
            H.b_shift (z_c r) 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) (z_c r) +
            H.b_shift (z_c r) 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) (z_c r)
          have hent : M_cr a b = pderiv4 0 φ_ab (z_c r) +
              H.b_shift (z_c r) 0 * pderiv4 2 φ_ab (z_c r) +
              H.b_shift (z_c r) 1 * pderiv4 3 φ_ab (z_c r) := by
            simp [M_cr, pderivScreenMat4, φ_ab]
          rw [← hent]
          exact (Finset.single_le_sum (f := fun d : Fin 2 => |M_cr a d|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
            (Finset.single_le_sum (f := fun c : Fin 2 => ∑ d : Fin 2, |M_cr c d|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
        exact hle_sum.trans (hcross.trans (mul_le_mul_of_nonneg_left
          (by linarith only [hM_ge r hr] : 1 + F_sh r ≤ 1 + M_max) hC_K_nn))
      have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd_ab hb_ab hu hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hlen : |s - u| ≤ 6 * δ_u := by
        rw [abs_le]; exact ⟨by linarith only [hs.1, hu.2], by linarith only [hs.2, hu.1]⟩
      calc |φ_ab (z_c s) - φ_ab (z_c u)|
          ≤ C_K * (1 + M_max) * |s - u| := hmvt
        _ ≤ C_K * (1 + M_max) * (6 * δ_u) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 6 * C_K * δ_u * (1 + M_max) := by ring
    have hF_step : ∀ s ∈ I_3, F_sh s ≤ F_sh u + 24 * C_K * δ_u * (1 + M_max) := by
      intro s hs
      have heach : ∀ a b : Fin 2,
          |pderiv4 1 (fun w => H.γ_ch w a b) (z_c s)| ≤
            |pderiv4 1 (fun w => H.γ_ch w a b) (z_c u)| + 6 * C_K * δ_u * (1 + M_max) := by
        intro a b
        have h1 := abs_add_le
          (pderiv4 1 (fun w => H.γ_ch w a b) (z_c s) - pderiv4 1 (fun w => H.γ_ch w a b) (z_c u))
          (pderiv4 1 (fun w => H.γ_ch w a b) (z_c u))
        rw [sub_add_cancel] at h1
        linarith only [h1, hg_ab_diff a b s hs]
      have hsum : F_sh s ≤
          ∑ a : Fin 2, ∑ b : Fin 2,
            (|pderiv4 1 (fun w => H.γ_ch w a b) (z_c u)| + 6 * C_K * δ_u * (1 + M_max)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => heach a b
      simp only [Fin.sum_univ_two] at hsum
      have hFu : F_sh u =
          (|pderiv4 1 (fun w => H.γ_ch w 0 0) (z_c u)| +
            |pderiv4 1 (fun w => H.γ_ch w 0 1) (z_c u)|) +
          (|pderiv4 1 (fun w => H.γ_ch w 1 0) (z_c u)| +
            |pderiv4 1 (fun w => H.γ_ch w 1 1) (z_c u)|) := by
        simp [F_sh, screenMatAbsSum2, pderivScreenMat4, Fin.sum_univ_two]
      linarith only [hsum, hFu]
    have hM_bound : M_max ≤ 1 + 2 * F_sh u := by
      have h1 : M_max ≤ F_sh u + 24 * C_K * δ_u * (1 + M_max) := hF_step s_max hs_max
      have h24 : 24 * C_K * δ_u ≤ (1 / 4 : ℝ) := by
        have hs1 : 32 * (1 + C_K) * δ_u ≤ (1 / 4 : ℝ) := hsmall_δu.trans (min_le_right _ _)
        nlinarith only [hs1, hC_K_nn, hδ_u_pos]
      have h2 : 24 * C_K * δ_u * (1 + M_max) ≤ (1 / 4 : ℝ) * (1 + M_max) :=
        mul_le_mul_of_nonneg_right h24 (by positivity)
      have hFu_nn : 0 ≤ F_sh u :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith only [h1, h2, hFu_nn]
    have hz_u : z_c u = z := by
      dsimp [z_c, z, γ_ext]; rw [intervalIntegral.integral_same, add_zero]
    have hz_0 : z_c u_0 = z₀ := by
      dsimp [z_c, z₀, Y_ext]; rw [hγ_eq_I3 u_0 hu0_I3]
    calc screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z₀)
        = F_sh u_0 := by dsimp [F_sh]; rw [hz_0]
      _ ≤ M_max := hM_ge u_0 hu0_I3
      _ ≤ 1 + 2 * F_sh u := hM_bound
      _ = 1 + 2 * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) := by dsimp [F_sh]; rw [hz_u]
  exact ⟨Y_ext, Y_0, hY_joint_cont, hY_lip, hY0_lip, hY_base,
    fun V hV u θ => hη_drift V hV u θ ⟨u_0, hu0_I3⟩, hY0_drift, hY_to_Y0',
    hY_bilip, fun hΨ => hY_P_inv hΨ, hY_shear⟩

/-- **Main Theorem 1A (One-Sided Unpolarized Cauchy-Horizon Curvature-Driven `C⁰ ∩ W^{1,s}_{loc}`
Collar Inextendibility for Every `1 < s < ∞`, Including `s = 2`):**
Let `(M, g, T)` be a smooth four-dimensional time-oriented Hausdorff Lorentzian manifold satisfying
`HasCompactCausalDiamonds4 g T` and equipped with a one-sided unpolarized Cauchy-horizon collar
`H : OneSidedCauchyHorizonCollar4 g T` satisfying `HasRedshiftCurvatureTailBlowUp4 H`. Then for
every `s > 1` (in particular `s = 2`, `C⁰ ∩ W^{1,2}_{loc}`) and every proper `C⁰ ∩ W^{1,s}_{loc}`
Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` into any connected Hausdorff smooth
four-manifold `(M_ext, g_ext)` (with no symmetry and no field equation imposed on `(M_ext, g_ext)`),
`cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅`. -/
theorem cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (hs_gt1 : 1 < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hext : IsProperC0W1pLocExtension4 g s g_ext ι) :
    cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅ := by
  sorry

/-- **Main Theorem 1B (Global One-Sided Cauchy-Horizon Curvature-Driven Future
`C⁰ ∩ W^{1,s}_{loc}` Inextendibility for Every `1 < s < ∞`, Including `s = 2`):**
If `H : OneSidedCauchyHorizonCollar4 g T` satisfies `HasRedshiftCurvatureTailBlowUp4 H` and
`IsGlobalOneSidedCauchyHorizon4 H` on a Hausdorff smooth four-manifold `(M, g, T)` with
`HasCompactCausalDiamonds4 g T`, then `(M, g, T)` is future `C⁰ ∩ W^{1,s}_{loc}`-inextendible
(`¬ IsFutureC0W1pLocExtendible4 g T s`) for every `s > 1` (in particular at `s = 2`,
`¬ IsFutureC0W1pLocExtendible4 g T 2`). -/
theorem not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hglob : IsGlobalOneSidedCauchyHorizon4 H)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (hs_gt1 : 1 < s) :
    ¬ IsFutureC0W1pLocExtendible4 g T s := by
  sorry

end TruthMines.StrongCosmicCensorship

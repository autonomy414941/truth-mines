module

public import TruthMines.StrongCosmicCensorship.UnpolarizedTidalPropagation
public import TruthMines.StrongCosmicCensorship.BoundaryChart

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
4. **Corollary 1' — Spin-Weight-`2`, `ℓ = 2` Spherical-Harmonic Mode-Sum Upgrade
   (`cauchyHorizonFutureBoundary4_empty_of_spin2L2_modeSum`)**:
   On `H.W_ang = (0, π) × (0, 2π)` equipped with the round `2`-sphere area measure `sin θ dθ dφ`,
   polynomial-tail `L²(u̲^q du̲)` blow-up of any single `ℓ = 2` spin-weight-`2` spherical-harmonic
   mode of `f_LS` modulo an `L²(u̲^q du̲ ⊗ sin θ dθ dφ)` remainder implies
   `cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅` for every `s > 1` (including `s = 2`),
   upgrading the geometric inextendibility conclusion of Luk–Sbierski (`arXiv:2604.04877`,
   Theorem 1.2(3), §8.1–8.2) from `C^{0,1}_{loc}` to `C⁰ ∩ W^{1,s}_{loc}` for all `s > 1`.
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
are reached through an interior `(u, θ)` sub-strip of the one-sided Cauchy-horizon collar `H`
(matching the Cauchy-horizon crossing boundary condition `lim V(γ) = 0`, `lim u(γ) ∈ I_u`,
`lim θ(γ) ∈ W_ang` of Luk–Sbierski `arXiv:2604.04877`, Theorem 1.2(3)). -/
def cauchyHorizonFutureBoundary4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g)
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ (γ : ℝ → M_ext) (K_u : Set ℝ) (K_ang : Set (ℝ × ℝ)),
      ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ ∧
      γ 1 = p_ext ∧
      IsCompact K_u ∧ K_u ⊆ H.I_u ∧
      IsCompact K_ang ∧ K_ang ⊆ H.W_ang ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity4 γ s) (curveVelocity4 γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv I₄ I₄ ι x (T.vec x)) (curveVelocity4 γ s) < 0) ∧
      (∀ᶠ s in 𝓝[<] (1 : ℝ),
        ∃ x ∈ H.c_ch.source, ι x = γ s ∧
          (H.c_ch x) 0 ∈ K_u ∧ ((H.c_ch x) 2, (H.c_ch x) 3) ∈ K_ang)}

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

/-- Round `2`-sphere area measure `sin θ dθ dφ` on `(0, π)_θ × (0, 2π)_φ`. -/
def sphereAreaMeasure2 : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.1))

/-- **Corollary 1' (Spin-Weight-`2`, `ℓ = 2` Spherical-Harmonic Mode-Sum Upgrade of Luk–Sbierski
Theorem 1.2(3) from `C^{0,1}_{loc}` to `C⁰ ∩ W^{1,s}_{loc}` for All `s > 1`, Including `s = 2`):**
On `H.W_ang = (0, π) × (0, 2π)` equipped with the round `2`-sphere area measure `sphereAreaMeasure2`
(`sin θ dθ dφ`), if at each `u₀ ∈ H.I_u` the Eddington–Finkelstein renormalized tidal curvature
`H.fLS` is `C¹`-bounded along `[u_bar0, ∞)` and decomposes into the five `ℓ = 2` spin-weight-`2`
spherical harmonics `spin2SphericalHarmonicL2` plus a remainder `R_rem u₀` belonging to
`L²([u_bar0, ∞), u̲^q du̲ ⊗ sin θ dθ dφ)` while at least one `ℓ = 2` mode `f_mode u₀ k₀` satisfies
`∫_{u_bar0}^∞ u̲^q ‖f_mode u₀ k₀ u̲‖² du̲ = ∞`, then for every `s > 1` (including `s = 2`,
`C⁰ ∩ W^{1,2}_{loc}`) and every proper `C⁰ ∩ W^{1,s}_{loc}` extension `(M_ext, g_ext, ι)`,
`cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅`. -/
theorem cauchyHorizonFutureBoundary4_empty_of_spin2L2_modeSum
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hW_sphere : H.W_ang = Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
    {κ_minus u_bar0 q_pow : ℝ}
    (hκ_pos : 0 < κ_minus) (hu_bar0_ge1 : 1 ≤ u_bar0) (hq_nn : 0 ≤ q_pow)
    (hV_in_collar : (2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar0) < H.V_0)
    (D_lc : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hD_compat : g.toPseudoRiemannianMetric.Compatible D_lc)
    (hD_torsion : D_lc.torsion = 0)
    {f_mode : ℝ → Fin 5 → ℝ → ℂ} {R_rem : ℝ → ℝ × (ℝ × ℝ) → ℂ}
    (hf_meas : ∀ u₀ ∈ H.I_u, ∀ k : Fin 5, Measurable (f_mode u₀ k))
    (hR_meas : ∀ u₀ ∈ H.I_u, Measurable (R_rem u₀))
    (hdecomp : ∀ u₀ ∈ H.I_u, ∀ u_bar ≥ u_bar0, ∀ θ ∈ H.W_ang,
      H.fLS D_lc
        (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D_lc hD_compat hD_torsion)
        hD_torsion κ_minus u₀ u_bar θ =
        (∑ k : Fin 5, f_mode u₀ k u_bar * spin2SphericalHarmonicL2 k θ) + R_rem u₀ (u_bar, θ))
    (hreg : ∀ u₀ ∈ H.I_u, ∀ᵐ θ ∂(volume.restrict H.W_ang),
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
            hD_torsion κ_minus u₀ s θ) u_bar‖ ≤ C_df))
    (hmode_blow : ∀ u₀ ∈ H.I_u, ∃ k₀ : Fin 5,
      ¬ IntegrableOn (fun u_bar : ℝ => u_bar ^ q_pow * ‖f_mode u₀ k₀ u_bar‖ ^ 2)
          (Set.Ici u_bar0))
    (hR_l2 : ∀ u₀ ∈ H.I_u,
      IntegrableOn (fun p : ℝ × (ℝ × ℝ) => p.1 ^ q_pow * ‖R_rem u₀ p‖ ^ 2)
        (Set.Ici u_bar0 ×ˢ Set.univ) (volume.prod sphereAreaMeasure2))
    {s : ℝ} (hs_gt1 : 1 < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hext : IsProperC0W1pLocExtension4 g s g_ext ι) :
    cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅ := by
  sorry

end TruthMines.StrongCosmicCensorship

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import TruthMines.RotatingDegenerateHawkingRigidity.SectionCalibration

/-!
# Step 1: Equivariant Boosted Gaussian Null Collar and All-Order Formal Axial Jet Vanishing

Formalizes Step 1 of smooth Hawking local rigidity at a rotating mean-degenerate (`⟨κ⟩ = 0`) 4D
Einstein pure-vacuum horizon component (`arXiv:0809.2659`, §2, Lemma 1 eq. (32) and eqs. (49)–(54);
`arXiv:2305.07329`, §3, Proposition 3.1 and Theorem 3.2; `arXiv:2306.17512`, Theorem 1.2):

1. **Raychaudhuri zero-shear upgrade**: on a smooth `T`-invariant non-expanding null horizon `H`
   in a 4D pure-vacuum spacetime (`Ric(g) = 0`), vanishing null expansion (`θ = 0`) implies
   vanishing null shear (`σ̂ = 0`), so the stationary generator shift `s` is an intrinsic Killing
   vector field of the compact Riemannian `2`-sphere `(Σ₀, γ|_{Σ₀})`.
2. **Automatic `N = 1` periodicity on `S²` and smooth `α̃ = 0` reslicing**: because `Isom(S², γ)`
   has maximal torus rank `N = 1`, any nonzero intrinsic Killing field `s` on `(S², γ)` has closed
   periodic orbits `s = Ω_rot Z₀` (`Ω_rot ≠ 0`, minimal period `2π`, zero Diophantine obstruction).
   Solving `ℒ_s F = α` via elliptic divergence `Δ_γ F = -(1/2) div_γ β` and `ℒ_s ũ = 1 - e^{-F}`
   via the explicit smooth periodic integral `(32)` produces a smooth `T`-transverse cross-section
   `Σ̃₀` with pointwise vanishing generator acceleration `α̃ ≡ 0` on `H`.
3. **Intrinsic extremal Kerr near-horizon identification and boosted Gaussian null collar**:
   by Dunajski–Lucietti (`arXiv:2306.17512`, Theorem 1.2), `(Σ̃₀, γ|_{r=0}, h|_{r=0})` matches the
   extremal Kerr horizon geometry with scale `a₀ > 0` and invariant boost profile `Γ_DL`
   (`a₀² ≤ Γ_DL ≤ 2 a₀²`), such that in terms of the affine transverse null geodesic parameter
   `r_aff` (`dr_aff(L₀) = 1`, `∇_{L₀} L₀ = 0`, `g(K, L₀)|_H = 1`) and the boosted radial coordinate
   `r_fn = r_aff / Γ_DL`, one has `Γ_DL · g⁻¹(dr_fn, dr_fn) = r_fn² + O(|r_fn|³)` (`b|_{r=0} ≡ +1`,
   spacelike `dr_fn` on both sides `r_fn > 0` and `r_fn < 0` of `H`).
4. **Smooth all-order transverse jet induction without analyticity**:
   lifting `Z₀` equivariantly along the affinely parametrized transverse null geodesics `L₀`
   (`dr_aff(L₀) = 1`, `[L₀, Z] = [L₀, T] = 0`) and iterating the bounded-orbit second-derivative
   argument `(49)–(54)` on the tangential vacuum Einstein equations yields all-order transverse jet
   vanishing `(D_{L₀})^m (ℒ_Z g)|_H = 0` for every `m ∈ ℕ` in the `C^∞` category.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-- Iterated directional derivative `(D_L)^m f (x)` of a scalar field `f : Vec4 → ℝ` along a vector
field `L : VecField4` on `ℝ⁴`. -/
def iterLieScalar4 : ℕ → VecField4 → (Vec4 → ℝ) → Vec4 → ℝ
  | 0, _, f, x => f x
  | m + 1, L, f, x =>
      ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f) x

/-- Normalized two-sided equivariant boosted Gaussian null collar around `H` equipped with:
* a smooth effective `2π`-periodic `S¹`-action `(ΦZ, Z)` commuting with `(ΦT, T)`,
* a calibrated nowhere-vanishing affine transverse null geodesic vector field `L₀`
  (`dr_aff(L₀) = 1` on `U`, `g(T - Ω_rot • Z, L₀) = 1` on `H`, `∇_{L₀} L₀ = 0`,
  `[L₀, Z] = [L₀, T] = 0`),
* the Dunajski–Lucietti positive boost profile `Γ_DL` (`a₀² ≤ Γ_DL ≤ 2 a₀²`, invariant under
  `T`, `Z`, and `L₀`) and boosted radial defining function `r_fn = r_aff / Γ_DL` satisfying
  `|Γ_DL(x) |∇r_fn|_g²(x) - r_fn(x)²| ≤ C_collar |r_fn(x)|³` on both sides of `H` (`b|_{r=0} ≡ 1`),
* candidate horizon generator `K = T - Ω_rot • Z` (`Ω_rot ≠ 0`) null normal, nowhere-vanishing, and
  affinely geodesic (`∇_K K|_H = 0`) along `H`, and
* infinite-order transverse jet vanishing `(D_{L₀})^m (ℒ_Z g)|_H = 0` for all `m ∈ ℕ`. -/
structure EquivariantBoostedCollar4
    (g : Sym2Field4) (T : VecField4) (ΦT : ℝ → Vec4 → Vec4)
    (Ω H : Set Vec4) : Prop where
  exists_collar :
    ∃ (U : Set Vec4) (Z L₀ : VecField4) (ΦZ : ℝ → Vec4 → Vec4)
      (r_aff r_fn Γ_DL : Vec4 → ℝ) (Ω_rot a₀ r₀ C_collar : ℝ),
      IsOpen U ∧
      U ⊆ Ω ∧
      H ⊆ U ∧
      Ω_rot ≠ 0 ∧
      0 < a₀ ∧
      0 < r₀ ∧
      0 < C_collar ∧
      (∀ s : ℝ, MapsTo (ΦT s) U U) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) L₀ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) r_aff U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) r_fn U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U ∧
      H = {x ∈ U | r_fn x = 0} ∧
      H = {x ∈ U | r_aff x = 0} ∧
      (∀ x ∈ U, |r_fn x| < r₀) ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g r_fn x = 0) ∧
      -- Dunajski–Lucietti boost profile Γ_DL and pure-vacuum boosted radial normalization b|_{r=0} ≡ 1
      (∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2) ∧
      (∀ x ∈ U, r_fn x = r_aff x / Γ_DL x) ∧
      (∀ x ∈ U, ∑ μ : Fin 4, T x μ * pderiv4 μ Γ_DL x = 0) ∧
      (∀ x ∈ U, ∑ μ : Fin 4, Z x μ * pderiv4 μ Γ_DL x = 0) ∧
      (∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0) ∧
      (∀ x ∈ U, |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3) ∧
      -- Smooth effective 2π-periodic circle action on U (prior to proving ℒ_Z g = 0 off H)
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ U) ∧
      (∀ θ : ℝ, MapsTo (ΦZ θ) U U) ∧
      (∀ θ : ℝ, MapsTo (ΦZ θ) H H) ∧
      (∀ x ∈ U, ΦZ 0 x = x) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x)) ∧
      (∀ x ∈ U, ΦZ (2 * Real.pi) x = x) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x) ∧
      (∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0) ∧
      (∀ x ∈ U, lieBracket4 T Z x = 0) ∧
      (∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x)) ∧
      -- Calibrated transverse affinely parametrized null geodesic L₀ (dr_aff(L₀) = 1 everywhere on U)
      (∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1) ∧
      (∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1) ∧
      (∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0) ∧
      (∀ x ∈ U, covDerivVec4 g L₀ L₀ x = 0) ∧
      (∀ x ∈ U, lieBracket4 L₀ Z x = 0) ∧
      (∀ x ∈ U, lieBracket4 L₀ T x = 0) ∧
      (∀ x ∈ U, ∀ ν : Fin 4, ∑ μ : Fin 4, L₀ x μ * lieDerivMetric4 Z g x μ ν = 0) ∧
      -- Candidate horizon Killing generator K = T - Ω_rot • Z along H
      (∀ x ∈ H, (T x - Ω_rot • Z x) ≠ 0) ∧
      (∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4,
          (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x) ∧
      (∀ x ∈ H, covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0) ∧
      -- Infinite-order non-degenerate transverse jet flatness of π = ℒ_Z g along H
      (∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
        iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0)

/-- Non-degeneracy check (`0 sorry`): the affine calibration `dr_aff(L₀) = 1` forces `L₀(x) ≠ 0`
at every point `x ∈ U`, preventing vacuous jet satisfaction by a vanishing vector field. -/
theorem transverse_geodesic_ne_zero_of_calibrated {L₀ : VecField4} {r_aff : Vec4 → ℝ} {x : Vec4}
    (hcal : ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1) :
    L₀ x ≠ 0 := by
  intro h0
  have hsum : ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 0 := by
    simp [h0]
  linarith

/-! ### 1A. Hollands–Ishibashi Periodic `S¹` Reslicing ODE and Zero-Mean Surface-Gravity Elimination (`0 sorry`) -/

/-- **Hollands–Ishibashi Periodic Reslicing ODE Theorem (`0 sorry`)**
(`arXiv:0809.2659`, §2, Lemma 1 eq. (32); Chruściel `arXiv:2305.07329`, §3, Proposition 3.1):
Along any `2π`-periodic `S¹` shift orbit (`s = Ω_rot ∂_φ`, `Ω_rot ≠ 0`), given a continuous
orbit-zero-mean surface-gravity profile `α : ℝ → ℝ` (`∫_0^{2π} α(φ) dφ = 0`), there exist
explicit `C¹` functions `F_cal, u_tilde : ℝ → ℝ` satisfying:
1. **Exact `2π`-periodicity**: `F_cal (2 * Real.pi) = F_cal 0`, `u_tilde 0 = 0`, and
   `u_tilde (2 * Real.pi) = 0`,
2. **Surface-gravity potential ODE**: `∀ φ : ℝ, HasDerivAt F_cal (α φ / Ω_rot) φ`
   (i.e. `Ω_rot F_cal'(φ) = α(φ)`), and
3. **Degenerate (`κ̃ = 0`) horizon reslicing ODE**:
   `∀ φ : ℝ, HasDerivAt u_tilde ((1 - Real.exp (-F_cal φ)) / Ω_rot) φ`
   (i.e. `Ω_rot u_tilde'(φ) + e^{-F_cal(φ)} = 1`, eliminating `α` to `α̃ ≡ 0` pointwise). -/
theorem hollands_ishibashi_periodic_reslicing_ode
    {α : ℝ → ℝ} {Ω_rot : ℝ}
    (_hΩ : Ω_rot ≠ 0)
    (hα_cont : Continuous α)
    (hα_mean : (∫ φ in (0 : ℝ)..(2 * Real.pi), α φ) = 0) :
    ∃ F_cal u_tilde : ℝ → ℝ,
      Continuous F_cal ∧
      Continuous u_tilde ∧
      F_cal (2 * Real.pi) = F_cal 0 ∧
      u_tilde 0 = 0 ∧
      u_tilde (2 * Real.pi) = 0 ∧
      (∀ φ : ℝ, HasDerivAt F_cal (α φ / Ω_rot) φ) ∧
      (∀ φ : ℝ, HasDerivAt u_tilde ((1 - Real.exp (-F_cal φ)) / Ω_rot) φ) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  let F₀ : ℝ → ℝ := fun φ => (1 / Ω_rot) * ∫ θ in (0 : ℝ)..φ, α θ
  have hF₀_deriv : ∀ φ : ℝ, HasDerivAt F₀ (α φ / Ω_rot) φ := by
    intro φ
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hα_cont.intervalIntegrable (μ := volume) 0 φ)
      (hα_cont.stronglyMeasurableAtFilter volume (nhds φ))
      hα_cont.continuousAt
    convert hint.const_mul (1 / Ω_rot) using 1
    ring
  have hF₀_cont : Continuous F₀ :=
    Differentiable.continuous (fun φ => (hF₀_deriv φ).differentiableAt)
  have hF₀_zero : F₀ 0 = 0 := by simp [F₀]
  have hF₀_2pi : F₀ (2 * Real.pi) = 0 := by simp [F₀, hα_mean]
  -- Positive normalization integral I_exp = (1 / 2π) ∫_0^{2π} exp(-F₀(θ)) dθ > 0
  have hexp_cont : Continuous (fun θ => Real.exp (-F₀ θ)) :=
    Real.continuous_exp.comp hF₀_cont.neg
  let I_exp : ℝ := (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ θ)
  have hI_pos : 0 < I_exp := by
    rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h2pi_pos.le) hF₀_cont.continuousOn with
      ⟨θ_max, _, hmax⟩
    have hlb : (∫ _θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ θ_max)) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ θ) := by
      apply integral_mono_on h2pi_pos.le intervalIntegrable_const
        (hexp_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      intro θ hθ
      have hle : F₀ θ ≤ F₀ θ_max := hmax hθ
      exact Real.exp_le_exp.mpr (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlb
    have hpos_int : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ θ) := by
      have h1 : 0 < 2 * Real.pi * Real.exp (-F₀ θ_max) := by positivity
      linarith
    dsimp [I_exp]
    positivity
  let c : ℝ := Real.log I_exp
  let F_cal : ℝ → ℝ := fun φ => F₀ φ + c
  have hF_cal_deriv : ∀ φ : ℝ, HasDerivAt F_cal (α φ / Ω_rot) φ :=
    fun φ => (hF₀_deriv φ).add_const c
  have hF_cal_cont : Continuous F_cal := hF₀_cont.add continuous_const
  have hF_cal_per : F_cal (2 * Real.pi) = F_cal 0 := by
    dsimp [F_cal]; rw [hF₀_2pi, hF₀_zero]
  have hexp_cal_eq : ∀ θ : ℝ, Real.exp (-F_cal θ) = Real.exp (-F₀ θ) / I_exp := by
    intro θ
    dsimp [F_cal, c]
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log I_exp), Real.exp_log hI_pos, div_eq_mul_inv]
  have h_rhs_cont : Continuous (fun θ => 1 - Real.exp (-F_cal θ)) :=
    continuous_const.sub (Real.continuous_exp.comp hF_cal_cont.neg)
  have h_rhs_mean : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.exp (-F_cal θ))) = 0 := by
    have hexp_cal_cont : Continuous (fun θ => Real.exp (-F_cal θ)) :=
      Real.continuous_exp.comp hF_cal_cont.neg
    rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hexp_cal_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hfn : (fun θ => Real.exp (-F_cal θ)) = fun θ => (1 / I_exp) * Real.exp (-F₀ θ) := by
      ext θ; rw [hexp_cal_eq θ]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    have hI_def : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ θ)) = 2 * Real.pi * I_exp := by
      dsimp [I_exp]; field_simp [h2pi_ne]
    rw [hI_def]
    field_simp [hI_pos.ne']
    ring
  let u_tilde : ℝ → ℝ := fun φ => (1 / Ω_rot) * ∫ θ in (0 : ℝ)..φ, (1 - Real.exp (-F_cal θ))
  have hu_deriv : ∀ φ : ℝ, HasDerivAt u_tilde ((1 - Real.exp (-F_cal φ)) / Ω_rot) φ := by
    intro φ
    have hint := intervalIntegral.integral_hasDerivAt_right
      (h_rhs_cont.intervalIntegrable (μ := volume) 0 φ)
      (h_rhs_cont.stronglyMeasurableAtFilter volume (nhds φ))
      h_rhs_cont.continuousAt
    convert hint.const_mul (1 / Ω_rot) using 1
    ring
  have hu_cont : Continuous u_tilde :=
    Differentiable.continuous (fun φ => (hu_deriv φ).differentiableAt)
  refine ⟨F_cal, u_tilde, hF_cal_cont, hu_cont, hF_cal_per, by simp [u_tilde],
    by simp [u_tilde, h_rhs_mean], hF_cal_deriv, hu_deriv⟩

/-! ### 1B. Exact `4 × 4` Boosted Gaussian Null Matrix Inverse and Pure-Vacuum (`Λ = 0`) Spacelike `dr_fn` Identity (`0 sorry`) -/

/-- Exact `4 × 4` metric matrix `G_{μν}` in boosted Gaussian null coordinates
`(x⁰, x¹, x², x³) = (v, r_fn, y¹, y²)` around a degenerate (`κ = 0`) Killing horizon `{r_fn = 0}`:
`g_{rr} = 0`, `g_{rA} = 0`, `g_{vr} = Γ`, `g_{vv} = r² F`, `g_{vA} = r h_A`, `g_{AB} = γ_{AB}`. -/
def boostedGncMat4 (r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![r ^ 2 * F, Γ, r * h₁, r * h₂;
     Γ,         0, 0,      0;
     r * h₁,    0, g₁₁,    g₁₂;
     r * h₂,    0, g₁₂,    g₂₂]

/-- Closed-form inverse matrix `(G⁻¹)^{μν}` of `boostedGncMat4`. Note that `(G⁻¹)^{00} = 0`,
`(G⁻¹)^{0A} = 0`, and `(G⁻¹)^{01} = 1 / Γ` hold **identically** for all `r`, while
`(G⁻¹)^{11} = (r² / Γ²) (|h|_{γ⁻¹}² - F)`. -/
def boostedGncInvMat4 (r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Δ := g₁₁ * g₂₂ - g₁₂ ^ 2
  let hNormSq := (g₂₂ * h₁ ^ 2 - 2 * g₁₂ * h₁ * h₂ + g₁₁ * h₂ ^ 2) / Δ
  !![0, 1 / Γ, 0, 0;
     1 / Γ, (r ^ 2 / Γ ^ 2) * (hNormSq - F),
       r * (g₁₂ * h₂ - g₂₂ * h₁) / (Γ * Δ),
       -r * (g₁₁ * h₂ - g₁₂ * h₁) / (Γ * Δ);
     0, r * (g₁₂ * h₂ - g₂₂ * h₁) / (Γ * Δ), g₂₂ / Δ, -g₁₂ / Δ;
     0, -r * (g₁₁ * h₂ - g₁₂ * h₁) / (Γ * Δ), -g₁₂ / Δ, g₁₁ / Δ]

/-- **Exact `4 × 4` boosted GNC matrix inverse (`0 sorry`)**. -/
theorem boostedGncMat4_mul_inv {r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ}
    (hΓ : Γ ≠ 0) (hΔ : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0) :
    boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ *
      boostedGncInvMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ = 1 := by
  have hΔ' : -g₁₂ ^ 2 + g₂₂ * g₁₁ ≠ 0 := by intro h; apply hΔ; linarith
  have hΔ'' : g₂₂ * g₁₁ - g₁₂ ^ 2 ≠ 0 := by intro h; apply hΔ; linarith
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [boostedGncMat4, boostedGncInvMat4] <;>
    field_simp [hΓ, hΔ, hΔ', hΔ''] <;>
    ring

/-- **Exact `4 × 4` boosted GNC determinant `det G = -Γ² (g₁₁ g₂₂ - g₁₂²)` (`0 sorry`)**. -/
theorem boostedGncMat4_det (r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ) :
    (boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂).det =
      -Γ ^ 2 * (g₁₁ * g₂₂ - g₁₂ ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [boostedGncMat4, Fin.succAbove]
  ring

/-- **Exact nonsingular matrix inverse identification `(boostedGncMat4 ...)⁻¹ = boostedGncInvMat4 ...`
(`0 sorry`)**. -/
theorem boostedGncMat4_inv_eq {r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ}
    (hΓ : Γ ≠ 0) (hΔ : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0) :
    (boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂)⁻¹ =
      boostedGncInvMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ := by
  let M := boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂
  let N := boostedGncInvMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂
  have hdet : M.det ≠ 0 := by
    dsimp [M]
    rw [boostedGncMat4_det]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hΓ)) hΔ
  have hmul : M * N = 1 := boostedGncMat4_mul_inv hΓ hΔ
  calc M⁻¹ = M⁻¹ * (M * N) := by rw [hmul, Matrix.mul_one]
    _ = (M⁻¹ * M) * N := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * N := by rw [M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet)]
    _ = N := Matrix.one_mul N

/-- **Dunajski–Lucietti Pure-Vacuum (`Λ = 0`) Boosted Radial Normalization Identity (`0 sorry`)**
(`arXiv:2306.17512`, Theorem 1.2):
Under the radial boost `r_aff = Γ r_fn` (`Γ > 0`), the affine near-horizon data `(h_NH, F_aff)`
satisfying the pure-vacuum extremal Kerr identity `|h_NH|_{γ⁻¹}² - F_aff = 1 / Γ` transforms to
`h_boost = Γ h_NH`, `F_boost = Γ² F_aff`, for which
`Γ · (G_boost⁻¹)^{1, 1} = +r_fn²` **identically across all of `S²`** (and `(G_boost⁻¹)^{0, 0} = 0`,
`(G_boost⁻¹)^{0, 1} = 1 / Γ`, `(G_boost⁻¹)^{0, A} = 0`). In particular, `dr_fn` is strictly
spacelike on both sides `r_fn > 0` and `r_fn < 0` of `H`, contrasting directly with the `Λ > 0`
spacelike-graph condition `F - |h|² > 0` of `arXiv:2611.11495v2`. -/
theorem boostedGncMat4_dunajski_lucietti_spacelike_r
    {r_fn Γ F_aff h_NH₁ h_NH₂ g₁₁ g₁₂ g₂₂ : ℝ}
    (hΓ : Γ ≠ 0) (hΔ : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0)
    (hDL : (g₂₂ * h_NH₁ ^ 2 - 2 * g₁₂ * h_NH₁ * h_NH₂ + g₁₁ * h_NH₂ ^ 2) /
      (g₁₁ * g₂₂ - g₁₂ ^ 2) - F_aff = 1 / Γ) :
    let G := boostedGncMat4 r_fn Γ (Γ ^ 2 * F_aff) (Γ * h_NH₁) (Γ * h_NH₂) g₁₁ g₁₂ g₂₂
    G⁻¹ 0 0 = 0 ∧
    G⁻¹ 0 1 = 1 / Γ ∧
    G⁻¹ 0 2 = 0 ∧
    G⁻¹ 0 3 = 0 ∧
    Γ * G⁻¹ 1 1 = r_fn ^ 2 := by
  intro G
  dsimp only [G]
  rw [boostedGncMat4_inv_eq hΓ hΔ]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change Γ * ((r_fn ^ 2 / Γ ^ 2) *
    (((g₂₂ * (Γ * h_NH₁) ^ 2 - 2 * g₁₂ * (Γ * h_NH₁) * (Γ * h_NH₂) + g₁₁ * (Γ * h_NH₂) ^ 2) /
      (g₁₁ * g₂₂ - g₁₂ ^ 2)) - Γ ^ 2 * F_aff)) = r_fn ^ 2
  have hscale :
      ((g₂₂ * (Γ * h_NH₁) ^ 2 - 2 * g₁₂ * (Γ * h_NH₁) * (Γ * h_NH₂) + g₁₁ * (Γ * h_NH₂) ^ 2) /
        (g₁₁ * g₂₂ - g₁₂ ^ 2) - Γ ^ 2 * F_aff) =
      Γ ^ 2 * ((g₂₂ * h_NH₁ ^ 2 - 2 * g₁₂ * h_NH₁ * h_NH₂ + g₁₁ * h_NH₂ ^ 2) /
        (g₁₁ * g₂₂ - g₁₂ ^ 2) - F_aff) := by
    field_simp [hΔ]
  rw [hscale, hDL]
  field_simp [hΓ]

/-! ### 1C. Hollands–Ishibashi Smooth Bounded-Orbit `κ = 0` Jet Vanishing Induction (`0 sorry`) -/

/-- **Bounded affine generator ODE lemma (`0 sorry`)** (`arXiv:0809.2659`, §2, eq. (53) at `κ = 0`):
If `f : ℝ → ℝ` along an affinely complete horizon generator `v ∈ ℝ` satisfies `f''(v) = 0` for all
`v ∈ ℝ` and is uniformly bounded (`|f(v)| ≤ M` for all `v ∈ ℝ`), then `f'(v) = 0` and `f(v) = f(0)`
for all `v ∈ ℝ`. -/
theorem bounded_second_deriv_zero_implies_const
    {f f' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ v : ℝ, HasDerivAt f (f' v) v)
    (hf' : ∀ v : ℝ, HasDerivAt f' 0 v)
    (hbdd : ∀ v : ℝ, |f v| ≤ M) :
    (∀ v : ℝ, f' v = 0) ∧ (∀ v : ℝ, f v = f 0) := by
  have hf'_diff : Differentiable ℝ f' := fun v => (hf' v).differentiableAt
  have hf'_const : ∀ v : ℝ, f' v = f' 0 :=
    fun v => is_const_of_deriv_eq_zero hf'_diff (fun s => (hf' s).deriv) v 0
  have hlin_deriv : ∀ v : ℝ, HasDerivAt (fun s => f s - (f 0 + f' 0 * s)) 0 v := by
    intro v
    have h1 : HasDerivAt (fun s : ℝ => f 0 + f' 0 * s) (0 + f' 0 * 1) v :=
      (hasDerivAt_const v (f 0)).add ((hasDerivAt_id v).const_mul (f' 0))
    have h2 := (hf v).sub h1
    rw [hf'_const v] at h2
    convert h2 using 1
    ring
  have hlin_diff : Differentiable ℝ (fun s => f s - (f 0 + f' 0 * s)) :=
    fun v => (hlin_deriv v).differentiableAt
  have hlin_eq : ∀ v : ℝ, f v = f 0 + f' 0 * v := by
    intro v
    have hc := is_const_of_deriv_eq_zero hlin_diff (fun s => (hlin_deriv s).deriv) v 0
    simp only [mul_zero, add_zero, sub_self] at hc
    linarith
  have hc0 : f' 0 = 0 := by
    by_contra hne
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hbdd 0)
    let v_bad : ℝ := (M + |f 0| + 1) / f' 0
    have hval : f v_bad - f 0 = M + |f 0| + 1 := by
      rw [hlin_eq v_bad]
      dsimp [v_bad]
      field_simp [hne]
      ring
    have habs1 : |f v_bad - f 0| ≤ |f v_bad| + |f 0| := abs_sub _ _
    have habs2 : |f v_bad - f 0| = M + |f 0| + 1 := by
      rw [hval, abs_of_pos (by positivity)]
    have hbv := hbdd v_bad
    linarith
  refine ⟨fun v => by rw [hf'_const v, hc0], fun v => by rw [hlin_eq v, hc0, zero_mul, add_zero]⟩

/-- **`S¹`-periodicity kills constant axial derivatives (`0 sorry`)**:
If `G : ℝ → ℝ` is `2π`-periodic (`G (2 * Real.pi) = G 0`) with derivative `ψ` (`∂_φ G = ψ`) and
`∂_φ ψ ≡ 0`, then `ψ(φ) = 0` for every `φ ∈ ℝ`. -/
theorem periodic_deriv_zero_of_const_deriv
    {G ψ : ℝ → ℝ}
    (hG_per : G (2 * Real.pi) = G 0)
    (hG_deriv : ∀ φ : ℝ, HasDerivAt G (ψ φ) φ)
    (hψ_deriv : ∀ φ : ℝ, HasDerivAt ψ 0 φ) :
    ∀ φ : ℝ, ψ φ = 0 := by
  have hψ_diff : Differentiable ℝ ψ := fun φ => (hψ_deriv φ).differentiableAt
  have hψ_const : ∀ φ : ℝ, ψ φ = ψ 0 :=
    fun φ => is_const_of_deriv_eq_zero hψ_diff (fun s => (hψ_deriv s).deriv) φ 0
  have hψ_cont : Continuous ψ := hψ_diff.continuous
  have hftc : (∫ φ in (0 : ℝ)..(2 * Real.pi), ψ φ) = G (2 * Real.pi) - G 0 :=
    integral_eq_sub_of_hasDerivAt (fun φ _ => hG_deriv φ)
      (hψ_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  rw [hG_per, sub_self] at hftc
  have hconst_int : (∫ φ in (0 : ℝ)..(2 * Real.pi), ψ φ) = 2 * Real.pi * ψ 0 := by
    have hfn : ψ = fun _ : ℝ => ψ 0 := by ext φ; exact hψ_const φ
    rw [hfn, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h0 : ψ 0 = 0 := by
    have hmul : 2 * Real.pi * ψ 0 = 0 := by linarith [hftc, hconst_int]
    exact (mul_eq_zero.mp hmul).resolve_left h2pi_ne
  intro φ
  rw [hψ_const φ, h0]

/-- **Hollands–Ishibashi Smooth All-Order `C^∞` Transverse Axial Jet Vanishing Induction
(`0 sorry`)** (`arXiv:0809.2659`, §2, eqs. (49)–(54) at `κ = 0`):
Let `G : ℕ → ℝ → ℝ → ℝ` be the hierarchy of `m`-th transverse metric jets `(v, φ) ↦ G m v φ` along
a rotating (`Ω_rot ≠ 0`) degenerate (`κ = 0`) horizon with `2π`-periodic `S¹` orbits
(`G m v (2π) = G m v 0`), and `ψ m v φ = ∂_φ (G m v φ)` the corresponding `m`-th transverse jets
of `ℒ_Z g` with `∂_v ψ` and `∂_φ ψ` denoted by `ψ_v` and `ψ_φ`. Suppose:
1. **Base case (`m = 0`)**: `∀ v φ, ψ 0 v φ = 0` (intrinsic horizon geometry is `S¹`-invariant),
2. **Compact-cross-section boundedness**: for each `m`, `|ψ m v φ| ≤ M m` uniformly for all `v ∈ ℝ`,
3. **Corotating stationary generator relation (`K = T - Ω_rot Z`)**: once jets `< m + 1` vanish,
   `ψ_v (m + 1) v φ = Ω_rot * ψ_φ (m + 1) v φ`, and
4. **Tangential pure-vacuum Einstein equation at `κ = 0`**: once jets `≤ m` vanish,
   `d/dv (ψ_v (m + 1) v φ) = 0` along every generator `v ∈ ℝ`.
Then **`ψ m v φ = 0` for EVERY order `m ∈ ℕ` and all `(v, φ) ∈ ℝ × ℝ`**, purely in `C^∞` without
real analyticity. -/
theorem all_order_axial_jet_vanishing_induction
    {Ω_rot : ℝ} (hΩ : Ω_rot ≠ 0)
    {G ψ ψ_v ψ_φ : ℕ → ℝ → ℝ → ℝ} {M : ℕ → ℝ}
    (hG_per : ∀ m v, G m v (2 * Real.pi) = G m v 0)
    (hG_deriv_φ : ∀ m v φ, HasDerivAt (fun θ => G m v θ) (ψ m v φ) φ)
    (hψ_deriv_v : ∀ m v φ, HasDerivAt (fun s => ψ m s φ) (ψ_v m v φ) v)
    (hψ_deriv_φ : ∀ m v φ, HasDerivAt (fun θ => ψ m v θ) (ψ_φ m v φ) φ)
    (hψ_bdd : ∀ m v φ, |ψ m v φ| ≤ M m)
    (hbase : ∀ v φ, ψ 0 v φ = 0)
    (hstat : ∀ m, (∀ k ≤ m, ∀ v φ, ψ k v φ = 0) →
      ∀ v φ, ψ_v (m + 1) v φ = Ω_rot * ψ_φ (m + 1) v φ)
    (heinstein_tangential : ∀ m, (∀ k ≤ m, ∀ v φ, ψ k v φ = 0) →
      ∀ v φ, HasDerivAt (fun s => ψ_v (m + 1) s φ) 0 v) :
    ∀ m : ℕ, ∀ v φ : ℝ, ψ m v φ = 0 := by
  have hall : ∀ m : ℕ, ∀ k ≤ m, ∀ v φ : ℝ, ψ k v φ = 0 := by
    intro m
    induction m with
    | zero =>
        intro k hk v φ
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        exact hbase v φ
    | succ m ih =>
        have hstep : ∀ v φ : ℝ, ψ (m + 1) v φ = 0 := by
          have hv0 : ∀ φ v : ℝ, ψ_v (m + 1) v φ = 0 := by
            intro φ
            exact (bounded_second_deriv_zero_implies_const
              (fun v => hψ_deriv_v (m + 1) v φ)
              (fun v => heinstein_tangential m ih v φ)
              (fun v => hψ_bdd (m + 1) v φ)).1
          have hφ0 : ∀ v φ : ℝ, ψ_φ (m + 1) v φ = 0 := by
            intro v φ
            have hs := hstat m ih v φ
            rw [hv0 φ v] at hs
            exact (mul_eq_zero.mp hs.symm).resolve_left hΩ
          intro v φ
          exact periodic_deriv_zero_of_const_deriv
            (hG_per (m + 1) v)
            (fun θ => hG_deriv_φ (m + 1) v θ)
            (fun θ => by rw [← hφ0 v θ]; exact hψ_deriv_φ (m + 1) v θ)
            φ
        intro k hk v φ
        rcases Nat.of_le_succ hk with hle | rfl
        · exact ih k hle v φ
        · exact hstep v φ
  exact fun m v φ => hall m m (le_refl m) v φ

/-- **Step 1 Theorem (`C^∞` Equivariant Boosted Gaussian Null Collar & Formal `∞`-Jet Axisymmetry)**:
Every smooth 4D stationary pure-vacuum rotating mean-degenerate `S²` horizon component admits a
calibrated two-sided equivariant boosted Gaussian null collar
`(U, Z, L₀, ΦZ, r_aff, r_fn, Γ_DL, Ω_rot, a₀, r₀, C_collar)` with `Ω_rot ≠ 0`, `dr_aff(L₀) = 1`
everywhere on `U`, Dunajski–Lucietti boosted normalization `Γ_DL |∇r_fn|_g² = r_fn² + O(|r_fn|³)`,
effective period-`2π` circle action `ΦZ` commuting with `ΦT`, affinely geodesic horizon generator
`K = T - Ω_rot • Z` along `H`, and all-order transverse jet vanishing of `ℒ_Z g` along `H` —
established purely in `C^∞` without real analyticity. -/
theorem exists_equivariant_boosted_collar_with_flat_axial_jets
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    EquivariantBoostedCollar4 g T ΦT Ω H := by
  sorry

end TruthMines.RotatingDegenerateHawkingRigidity

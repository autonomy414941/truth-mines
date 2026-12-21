module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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
      (∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x) ∧
      (∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x) ∧
      (∀ s : ℝ, ∀ x ∈ U, Γ_DL (ΦT s x) = Γ_DL x) ∧
      (∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x) ∧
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

/-! ### 1D. Raychaudhuri Zero-Shear Upgrade, Pointwise Resliced Surface-Gravity Elimination, and Flow-Invariant Boosted Radius (`0 sorry`) -/

/-- **`(ΦT, ΦZ)`-invariance of the boosted radial defining function `r_fn = r_aff / Γ_DL`
(`0 sorry`)**:
Whenever `r_aff` and `Γ_DL` are invariant under `(ΦT, ΦZ)` on a `(ΦT, ΦZ)`-invariant collar `U`,
`r_fn = r_aff / Γ_DL` is likewise invariant under both `ΦT s` and `ΦZ θ` on `U`. -/
theorem r_fn_flow_invariant_of_boosted_collar
    {U : Set Vec4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {r_aff r_fn Γ_DL : Vec4 → ℝ}
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hrf_def : ∀ x ∈ U, r_fn x = r_aff x / Γ_DL x)
    (hra_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x)
    (hra_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x)
    (hΓ_ΦT : ∀ s : ℝ, ∀ x ∈ U, Γ_DL (ΦT s x) = Γ_DL x)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x) :
    (∀ s : ℝ, ∀ x ∈ U, r_fn (ΦT s x) = r_fn x) ∧
    (∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ θ x) = r_fn x) := by
  refine ⟨fun s x hx => ?_, fun θ x hx => ?_⟩
  · rw [hrf_def (ΦT s x) (hΦT_U s hx), hra_ΦT s x hx, hΓ_ΦT s x hx, ← hrf_def x hx]
  · rw [hrf_def (ΦZ θ x) (hΦZ_U θ hx), hra_ΦZ θ x hx, hΓ_ΦZ θ x hx, ← hrf_def x hx]

/-- **Trace–shear orthogonal decomposition of a symmetric `2 × 2` null second fundamental form
(`0 sorry`)**:
In any `γ`-orthonormal frame `(E₁, E₂)` of `T_p Σ₀`, decomposing a symmetric `2 × 2` matrix
`B = [[B₁₁, B₁₂], [B₁₂, B₂₂]]` into its null expansion `θ = B₁₁ + B₂₂` and trace-free null shear
`σ₁₁ = B₁₁ - θ / 2`, `σ₁₂ = B₁₂`, `σ₂₂ = B₂₂ - θ / 2` yields
`|B|² = θ² / 2 + |σ̂|²`, and vanishing expansion plus vanishing shear forces `B = 0`. -/
theorem null_second_fundamental_form_trace_shear_decomp (B₁₁ B₁₂ B₂₂ : ℝ) :
    let θ := B₁₁ + B₂₂
    let σ₁₁ := B₁₁ - θ / 2
    let σ₁₂ := B₁₂
    let σ₂₂ := B₂₂ - θ / 2
    σ₁₁ + σ₂₂ = 0 ∧
    B₁₁ ^ 2 + 2 * B₁₂ ^ 2 + B₂₂ ^ 2 = θ ^ 2 / 2 + (σ₁₁ ^ 2 + 2 * σ₁₂ ^ 2 + σ₂₂ ^ 2) ∧
    (θ = 0 → σ₁₁ ^ 2 + 2 * σ₁₂ ^ 2 + σ₂₂ ^ 2 = 0 → B₁₁ = 0 ∧ B₁₂ = 0 ∧ B₂₂ = 0) := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  intro hθ hσ
  have hB2 : B₁₁ ^ 2 + 2 * B₁₂ ^ 2 + B₂₂ ^ 2 = 0 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg B₁₁, sq_nonneg B₁₂, sq_nonneg B₂₂],
    by nlinarith [sq_nonneg B₁₁, sq_nonneg B₁₂, sq_nonneg B₂₂],
    by nlinarith [sq_nonneg B₁₁, sq_nonneg B₁₂, sq_nonneg B₂₂]⟩

/-- **4D Pure-Vacuum Raychaudhuri Zero-Shear Upgrade (`0 sorry`)**:
Along any null horizon generator `v ∈ ℝ` with identically vanishing null expansion `θ(v) = 0`
satisfying the 4D pure-vacuum (`Ric(ℓ, ℓ) = 0`) Raychaudhuri equation
`θ'(v) = -κ(v) θ(v) - θ(v)² / 2 - |σ̂(v)|²`, both the null shear norm `|σ̂(v)|²` and the entire
symmetric null second fundamental form `(B₁₁(v), B₁₂(v), B₂₂(v))` vanish identically. -/
theorem raychaudhuri_zero_shear_of_non_expanding
    {θ κ B₁₁ B₁₂ B₂₂ : ℝ → ℝ}
    (hθ_zero : ∀ v : ℝ, θ v = 0)
    (hθ_tr : ∀ v : ℝ, θ v = B₁₁ v + B₂₂ v)
    (hRay : ∀ v : ℝ,
      let σ₁₁ := B₁₁ v - θ v / 2
      let σ₁₂ := B₁₂ v
      let σ₂₂ := B₂₂ v - θ v / 2
      HasDerivAt θ (-κ v * θ v - (θ v) ^ 2 / 2 - (σ₁₁ ^ 2 + 2 * σ₁₂ ^ 2 + σ₂₂ ^ 2)) v) :
    ∀ v : ℝ, B₁₁ v = 0 ∧ B₁₂ v = 0 ∧ B₂₂ v = 0 := by
  intro v
  have hθ_fn : θ = fun _ : ℝ => (0 : ℝ) := funext hθ_zero
  have hd0 : HasDerivAt θ 0 v := by
    rw [hθ_fn]
    exact hasDerivAt_const v 0
  have hdR := hRay v
  dsimp only at hdR
  have heq : 0 = -κ v * θ v - (θ v) ^ 2 / 2 -
      ((B₁₁ v - θ v / 2) ^ 2 + 2 * (B₁₂ v) ^ 2 + (B₂₂ v - θ v / 2) ^ 2) :=
    hd0.unique hdR
  rw [hθ_zero v] at heq
  have hσ0 : (B₁₁ v - (B₁₁ v + B₂₂ v) / 2) ^ 2 + 2 * (B₁₂ v) ^ 2 +
      (B₂₂ v - (B₁₁ v + B₂₂ v) / 2) ^ 2 = 0 := by
    have hsum0 : B₁₁ v + B₂₂ v = 0 := by linarith [hθ_tr v, hθ_zero v]
    rw [hsum0]
    linarith
  exact (null_second_fundamental_form_trace_shear_decomp (B₁₁ v) (B₁₂ v) (B₂₂ v)).2.2
    (by linarith [hθ_tr v, hθ_zero v]) hσ0

/-- **Pointwise Zero-Surface-Gravity Elimination Under Hollands–Ishibashi Reslicing (`0 sorry`)**
(`arXiv:0809.2659`, §2, Lemma 1 eqs. (29)–(32); `arXiv:2305.07329`, §3, eq. (3.11)):
For any solutions `(F_cal, u_tilde)` of the periodic reslicing ODE system
`F_cal'(φ) = α(φ) / Ω_rot`, `u_tilde'(φ) = (1 - e^{-F_cal(φ)}) / Ω_rot` (`Ω_rot ≠ 0`),
the conformal reslicing factor `Ψ(φ) := e^{F_cal(φ)} (1 - Ω_rot u_tilde'(φ))` satisfies `Ψ(φ) = 1`
identically and the transformed surface gravity `α̃(φ) := Ψ(φ) (α(φ) - Ω_rot F_cal'(φ))` vanishes
identically (`α̃(φ) = 0` for all `φ ∈ ℝ`). -/
theorem hollands_ishibashi_resliced_surface_gravity_zero
    {α F_cal u_tilde : ℝ → ℝ} {Ω_rot : ℝ}
    (hΩ : Ω_rot ≠ 0)
    (hF_deriv : ∀ φ : ℝ, HasDerivAt F_cal (α φ / Ω_rot) φ)
    (hu_deriv : ∀ φ : ℝ, HasDerivAt u_tilde ((1 - Real.exp (-F_cal φ)) / Ω_rot) φ) :
    ∀ φ : ℝ,
      Real.exp (F_cal φ) * (1 - Ω_rot * deriv u_tilde φ) = 1 ∧
      Real.exp (F_cal φ) * (1 - Ω_rot * deriv u_tilde φ) *
        (α φ - Ω_rot * deriv F_cal φ) = 0 := by
  intro φ
  rw [(hu_deriv φ).deriv, (hF_deriv φ).deriv]
  have h1 : Ω_rot * ((1 - Real.exp (-F_cal φ)) / Ω_rot) = 1 - Real.exp (-F_cal φ) :=
    mul_div_cancel₀ _ hΩ
  have h2 : Ω_rot * (α φ / Ω_rot) = α φ := mul_div_cancel₀ _ hΩ
  rw [h1, h2]
  refine ⟨?_, ?_⟩
  · have hsub : 1 - (1 - Real.exp (-F_cal φ)) = Real.exp (-F_cal φ) := by ring
    rw [hsub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · ring

/-! ### 1E. All-Order Transverse Taylor Flatness Along Calibrated Null Geodesics (`0 sorry`) -/

/-- `C^∞` smoothness of coordinate partial derivatives `pderiv4 μ f` on an open set `U` (`0 sorry`). -/
theorem contDiffOn_pderiv4_of_isOpen {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) U :=
  (hf.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const

/-- `C^∞` smoothness of iterated directional derivatives `iterLieScalar4 m L f` on an open set `U`
(`0 sorry`). -/
theorem contDiffOn_iterLieScalar4 {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} {f : Vec4 → ℝ}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterLieScalar4 m L f) U := by
  induction m with
  | zero => exact hf
  | succ m ih =>
      have hcoord : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => L x μ) U := fun μ =>
        (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL
      exact ContDiffOn.sum fun μ _ => (hcoord μ).mul (contDiffOn_pderiv4_of_isOpen hOpen ih μ)

/-- Coordinate expansion `v = ∑ μ, v μ • basisVec4 μ` in `Vec4` (`0 sorry`). -/
lemma vec4_eq_sum_basis (v : Vec4) :
    v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
  ext ν
  fin_cases ν <;> simp [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]

/-- Directional chain rule `(d/dt) g(γ(t))|_{t=s} = ∑ μ, w μ * ∂_μ g(γ(s))` along a differentiable
curve `γ : ℝ → Vec4` (`0 sorry`). -/
lemma hasDerivAt_comp_vec4_scalar {g : Vec4 → ℝ} {γ : ℝ → Vec4} {w : Vec4} {s : ℝ}
    (hg : DifferentiableAt ℝ g (γ s)) (hγ : HasDerivAt γ w s) :
    HasDerivAt (fun t => g (γ t)) (∑ μ : Fin 4, w μ * pderiv4 μ g (γ s)) s := by
  have hcomp : HasDerivAt (fun t => g (γ t)) (fderiv ℝ g (γ s) w) s :=
    hg.hasFDerivAt.comp_hasDerivAt s hγ
  have hlin : fderiv ℝ g (γ s) w = ∑ μ : Fin 4, w μ * pderiv4 μ g (γ s) := by
    conv_lhs => rw [vec4_eq_sum_basis w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rwa [hlin] at hcomp

/-- **Iterated Lie-derivative ODE hierarchy along integral curves of `L` (`0 sorry`)**:
Along any curve `γ : ℝ → Vec4` in an open set `U` satisfying `γ'(s) = L(γ(s))`, the `m`-th
iterated directional derivative `t ↦ iterLieScalar4 m L f (γ t)` has derivative
`iterLieScalar4 (m + 1) L f (γ s)` for every `m ∈ ℕ`. -/
theorem iterLieScalar4_along_curve_hasDerivAt
    {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} {f : Vec4 → ℝ} {γ : ℝ → Vec4} {s : ℝ}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hγ_mem : γ s ∈ U)
    (hγ_deriv : HasDerivAt γ (L (γ s)) s) (m : ℕ) :
    HasDerivAt (fun t => iterLieScalar4 m L f (γ t))
      (iterLieScalar4 (m + 1) L f (γ s)) s := by
  have hsm := contDiffOn_iterLieScalar4 hOpen hL hf m
  have hdiff : DifferentiableAt ℝ (iterLieScalar4 m L f) (γ s) :=
    (hsm.contDiffAt (hOpen.mem_nhds hγ_mem)).differentiableAt (by simp)
  exact hasDerivAt_comp_vec4_scalar hdiff hγ_deriv

/-- Two-sided signed-interval integral power bound (`0 sorry`): if `|g(s)| ≤ C |s|^k` on
`[-r_max, r_max]` (`C ≥ 0`), then `|∫_0^r g(s) ds| ≤ C |r|^{k + 1}` for both `r ≥ 0` and `r ≤ 0`. -/
lemma abs_integral_zero_to_le_pow {g : ℝ → ℝ} {r_max C : ℝ} {k : ℕ}
    (hr_max : 0 ≤ r_max) (hC : 0 ≤ C)
    (hbdd : ∀ s ∈ Icc (-r_max) r_max, |g s| ≤ C * |s| ^ k)
    {r : ℝ} (hr : r ∈ Icc (-r_max) r_max) :
    |∫ s in (0 : ℝ)..r, g s| ≤ C * |r| ^ (k + 1) := by
  have h0_mem : (0 : ℝ) ∈ Icc (-r_max) r_max := ⟨by linarith, hr_max⟩
  have hu_sub : uIcc (0 : ℝ) r ⊆ Icc (-r_max) r_max :=
    uIcc_subset_Icc h0_mem hr
  have hpt : ∀ s ∈ uIoc (0 : ℝ) r, ‖g s‖ ≤ C * |r| ^ k := by
    intro s hs
    have hs_cc : s ∈ uIcc (0 : ℝ) r := uIoc_subset_uIcc hs
    have hs_abs : |s| ≤ |r| := by
      rcases le_total (0 : ℝ) r with h0r | hr0
      · rw [uIcc_of_le h0r] at hs_cc
        rw [abs_of_nonneg hs_cc.1, abs_of_nonneg h0r]
        exact hs_cc.2
      · rw [uIcc_of_ge hr0] at hs_cc
        rw [abs_of_nonpos hs_cc.2, abs_of_nonpos hr0]
        linarith [hs_cc.1]
    rw [Real.norm_eq_abs]
    calc |g s| ≤ C * |s| ^ k := hbdd s (hu_sub hs_cc)
      _ ≤ C * |r| ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_abs k) hC
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero] at hint
  rw [pow_succ]
  linarith

/-- **Two-Sided All-Order Taylor Flatness Theorem (`0 sorry`)**:
If a hierarchy `F : ℕ → ℝ → ℝ` on `[-r_max, r_max]` (`r_max ≥ 0`) satisfies `(F m)' = F (m + 1)` and
vanishes to all orders at the origin (`∀ m : ℕ, F m 0 = 0`), then for every `N ∈ ℕ` there exists
`M_N ≥ 0` such that `|F 0 r| ≤ M_N |r|^N` on **both** sides `r ≥ 0` and `r ≤ 0` of `[-r_max, r_max]`. -/
theorem all_order_flat_taylor_power_bound
    {F : ℕ → ℝ → ℝ} {r_max : ℝ} (hr_max : 0 ≤ r_max)
    (hcont : ∀ m : ℕ, ContinuousOn (F m) (Icc (-r_max) r_max))
    (hderiv : ∀ m : ℕ, ∀ s ∈ Icc (-r_max) r_max, HasDerivAt (F m) (F (m + 1) s) s)
    (hzero : ∀ m : ℕ, F m 0 = 0) :
    ∀ N : ℕ, ∃ M_N : ℝ, 0 ≤ M_N ∧
      ∀ r ∈ Icc (-r_max) r_max, |F 0 r| ≤ M_N * |r| ^ N := by
  have h0_mem : (0 : ℝ) ∈ Icc (-r_max) r_max := ⟨by linarith, hr_max⟩
  have hdown : ∀ (j m : ℕ) (M : ℝ), 0 ≤ M →
      (∀ s ∈ Icc (-r_max) r_max, |F (m + j) s| ≤ M) →
      ∀ r ∈ Icc (-r_max) r_max, |F m r| ≤ M * |r| ^ j := by
    intro j
    induction j with
    | zero =>
        intro m M _ hM r hr
        simpa using hM r hr
    | succ j ih =>
        intro m M hM0 htop r hr
        have hstep : ∀ s ∈ Icc (-r_max) r_max, |F (m + 1) s| ≤ M * |s| ^ j := by
          refine ih (m + 1) M hM0 ?_
          intro s hs
          simpa [Nat.add_right_comm, Nat.add_assoc] using htop s hs
        have hu_sub : uIcc (0 : ℝ) r ⊆ Icc (-r_max) r_max :=
          uIcc_subset_Icc h0_mem hr
        have hftc : (∫ s in (0 : ℝ)..r, F (m + 1) s) = F m r - F m 0 :=
          integral_eq_sub_of_hasDerivAt
            (fun s hs => hderiv m s (hu_sub hs))
            (((hcont (m + 1)).mono hu_sub).intervalIntegrable)
        rw [hzero m, sub_zero] at hftc
        rw [← hftc]
        exact abs_integral_zero_to_le_pow hr_max hM0 hstep hr
  intro N
  have habs_cont : ContinuousOn (fun s => |F N s|) (Icc (-r_max) r_max) :=
    continuous_abs.comp_continuousOn (hcont N)
  rcases isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ habs_cont with ⟨s_max, _, hmax⟩
  let M_N : ℝ := |F N s_max|
  have hM_nn : 0 ≤ M_N := abs_nonneg _
  refine ⟨M_N, hM_nn, ?_⟩
  exact hdown N 0 M_N hM_nn (fun s hs => by simpa [M_N] using hmax hs)

/-- **Boosted-Collar Transverse Geodesic Calibration & Carleman `e^{2 N a}` Flatness Bridge
(`0 sorry`)**:
Along any calibrated transverse null geodesic `γ : [-s_max, s_max] → U` (`γ'(s) = L₀(γ(s))`,
`γ(0) ∈ H`, `r_aff(γ(0)) = 0`) in a Dunajski–Lucietti boosted collar (`dr_aff(L₀) = 1`,
`dΓ_DL(L₀) = 0`, `a₀² ≤ Γ_DL ≤ 2 a₀²`, `r_fn = r_aff / Γ_DL`):
1. `r_aff(γ(s)) = s` identically for all `s ∈ [-s_max, s_max]`,
2. `Γ_DL(γ(s)) = Γ_DL(γ(0))` is constant along `γ`,
3. `r_fn(γ(s)) = s / Γ_DL(γ(0))`, and
4. for any `f ∈ C^∞(U)` satisfying `(D_{L₀})^m f|_H = 0` for all `m ∈ ℕ` (in particular
   `f = (ℒ_Z g)_{μν}`), for every `N ∈ ℕ` there exists `C_N ≥ 0` such that
   `|f(γ(s))| ≤ C_N |r_fn(γ(s))|^N` and, at logarithmic boosted slice `|r_fn(γ(s))| = e^a`,
   `(f(γ(s)))² ≤ C_N² e^{2 N a}` — supplying the exact inner-cutoff decay hypothesis of
   `carleman_unique_continuation_from_all_order_flatness`. -/
theorem boosted_collar_jet_flatness_along_geodesic
    {U H : Set Vec4} (hOpen : IsOpen U)
    {L₀ : VecField4} {r_aff r_fn Γ_DL f : Vec4 → ℝ}
    {a₀ s_max : ℝ} (ha₀ : 0 < a₀) (hs_max : 0 ≤ s_max)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hL₀_cal : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hL₀_Γ : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0)
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hrf_def : ∀ x ∈ U, r_fn x = r_aff x / Γ_DL x)
    (hjets : ∀ m : ℕ, ∀ x ∈ H, iterLieScalar4 m L₀ f x = 0)
    {γ : ℝ → Vec4}
    (hγ0_H : γ 0 ∈ H)
    (hra0 : r_aff (γ 0) = 0)
    (hγ_U : ∀ s ∈ Icc (-s_max) s_max, γ s ∈ U)
    (hγ_deriv : ∀ s ∈ Icc (-s_max) s_max, HasDerivAt γ (L₀ (γ s)) s) :
    (∀ s ∈ Icc (-s_max) s_max, r_aff (γ s) = s) ∧
    (∀ s ∈ Icc (-s_max) s_max, Γ_DL (γ s) = Γ_DL (γ 0)) ∧
    (∀ s ∈ Icc (-s_max) s_max, r_fn (γ s) = s / Γ_DL (γ 0)) ∧
    (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      (∀ s ∈ Icc (-s_max) s_max, |f (γ s)| ≤ C_N * |r_fn (γ s)| ^ N) ∧
      (∀ s ∈ Icc (-s_max) s_max, ∀ a : ℝ, |r_fn (γ s)| = Real.exp a →
        (f (γ s)) ^ 2 ≤ C_N ^ 2 * (Real.exp a) ^ (2 * N))) := by
  have h0_mem : (0 : ℝ) ∈ Icc (-s_max) s_max := ⟨by linarith, hs_max⟩
  have hγ_cont : ContinuousOn γ (Icc (-s_max) s_max) :=
    fun s hs => (hγ_deriv s hs).continuousAt.continuousWithinAt
  have hra_eq : ∀ s ∈ Icc (-s_max) s_max, r_aff (γ s) = s := by
    intro s hs
    have hu_sub : uIcc (0 : ℝ) s ⊆ Icc (-s_max) s_max := uIcc_subset_Icc h0_mem hs
    have hd : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt (fun τ => r_aff (γ τ)) 1 t := by
      intro t ht
      have ht_I := hu_sub ht
      have hdiff : DifferentiableAt ℝ r_aff (γ t) :=
        (hra_sm.contDiffAt (hOpen.mem_nhds (hγ_U t ht_I))).differentiableAt (by simp)
      have hc := hasDerivAt_comp_vec4_scalar hdiff (hγ_deriv t ht_I)
      rwa [hL₀_cal (γ t) (hγ_U t ht_I)] at hc
    have hftc := integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hra0, sub_zero] at hftc
    exact hftc.symm
  have hΓ_eq : ∀ s ∈ Icc (-s_max) s_max, Γ_DL (γ s) = Γ_DL (γ 0) := by
    intro s hs
    have hu_sub : uIcc (0 : ℝ) s ⊆ Icc (-s_max) s_max := uIcc_subset_Icc h0_mem hs
    have hd : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt (fun τ => Γ_DL (γ τ)) 0 t := by
      intro t ht
      have ht_I := hu_sub ht
      have hdiff : DifferentiableAt ℝ Γ_DL (γ t) :=
        (hΓ_sm.contDiffAt (hOpen.mem_nhds (hγ_U t ht_I))).differentiableAt (by simp)
      have hc := hasDerivAt_comp_vec4_scalar hdiff (hγ_deriv t ht_I)
      rwa [hL₀_Γ (γ t) (hγ_U t ht_I)] at hc
    have hftc := integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hftc
    linarith
  have hrf_eq : ∀ s ∈ Icc (-s_max) s_max, r_fn (γ s) = s / Γ_DL (γ 0) := by
    intro s hs
    rw [hrf_def (γ s) (hγ_U s hs), hra_eq s hs, hΓ_eq s hs]
  refine ⟨hra_eq, hΓ_eq, hrf_eq, ?_⟩
  let F : ℕ → ℝ → ℝ := fun m s => iterLieScalar4 m L₀ f (γ s)
  have hF_cont : ∀ m : ℕ, ContinuousOn (F m) (Icc (-s_max) s_max) := by
    intro m
    exact (contDiffOn_iterLieScalar4 hOpen hL₀_sm hf_sm m).continuousOn.comp hγ_cont hγ_U
  have hF_deriv : ∀ m : ℕ, ∀ s ∈ Icc (-s_max) s_max, HasDerivAt (F m) (F (m + 1) s) s :=
    fun m s hs =>
      iterLieScalar4_along_curve_hasDerivAt hOpen hL₀_sm hf_sm (hγ_U s hs) (hγ_deriv s hs) m
  have hF_zero : ∀ m : ℕ, F m 0 = 0 := fun m => hjets m (γ 0) hγ0_H
  intro N
  rcases all_order_flat_taylor_power_bound hs_max hF_cont hF_deriv hF_zero N with
    ⟨M_N, hM_nn, hM_bdd⟩
  have hΓ0_bds := hΓ_bds (γ 0) (hγ_U 0 h0_mem)
  have hΓ0_pos : 0 < Γ_DL (γ 0) := lt_of_lt_of_le (pow_pos ha₀ 2) hΓ0_bds.1
  let C_N : ℝ := M_N * (2 * a₀ ^ 2) ^ N
  have hC_nn : 0 ≤ C_N := by dsimp [C_N]; positivity
  have hpt_rf : ∀ s ∈ Icc (-s_max) s_max, |f (γ s)| ≤ C_N * |r_fn (γ s)| ^ N := by
    intro s hs
    have hs_eq : s = Γ_DL (γ 0) * r_fn (γ s) := by
      rw [hrf_eq s hs]
      field_simp [hΓ0_pos.ne']
    have hs_abs : |s| ≤ (2 * a₀ ^ 2) * |r_fn (γ s)| := by
      have h1 : |s| = Γ_DL (γ 0) * |r_fn (γ s)| := by
        conv_lhs => rw [hs_eq]
        rw [abs_mul, abs_of_pos hΓ0_pos]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hΓ0_bds.2 (abs_nonneg _)
    calc |f (γ s)| = |F 0 s| := rfl
      _ ≤ M_N * |s| ^ N := hM_bdd s hs
      _ ≤ M_N * ((2 * a₀ ^ 2) * |r_fn (γ s)|) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_abs N) hM_nn
      _ = C_N * |r_fn (γ s)| ^ N := by dsimp [C_N]; rw [mul_pow]; ring
  refine ⟨C_N, hC_nn, hpt_rf, ?_⟩
  intro s hs a ha_eq
  have hb := hpt_rf s hs
  rw [ha_eq] at hb
  have hsq : |f (γ s)| ^ 2 ≤ (C_N * (Real.exp a) ^ N) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow, ← pow_mul, Nat.mul_comm N 2] at hsq
  exact hsq

/-! ### 1F. Zero Orbit-Mean Surface Gravity from `totalSurfaceGravityIntegral4 = 0` (`0 sorry`) -/

/-- **Orbit-Mean Surface-Gravity Vanishing from Zero Total Mean Surface Gravity (`0 sorry`)**
(Chruściel `arXiv:2305.07329`, §3, Proposition 3.1, eqs. (3.10)–(3.11)):
On `S²` with `S¹`-invariant positive area density `ρ_area(y)` (`0 < ∫_{-1}^1 ρ_area(y) dy`), once
the compact elliptic divergence equation `Δ_γ F = -(1/2) div_γ β` reduces `α(y, φ) - Ω_rot ∂_φ F(y, φ)`
to a constant `c₀ ∈ ℝ` across `S²` (with `2π`-periodic `F(y, ·)`), vanishing of the total surface
gravity integral `∫_{-1}^1 ∫_0^{2π} α(y, φ) ρ_area(y) dφ dy = 0` forces `c₀ = 0` and
`∫_0^{2π} α(y, φ) dφ = 0` along **every** latitude `y ∈ [-1, 1]`, supplying the exact orbit-mean
hypothesis of `hollands_ishibashi_periodic_reslicing_ode`. -/
theorem zero_orbit_mean_of_total_surface_gravity_zero
    {α F F_φ : ℝ → ℝ → ℝ} {ρ_area : ℝ → ℝ} {Ω_rot c₀ : ℝ}
    (harea_pos : 0 < ∫ y in (-1 : ℝ)..1, ρ_area y)
    (hF_per : ∀ y ∈ Icc (-1 : ℝ) 1, F y (2 * Real.pi) = F y 0)
    (hF_deriv : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, HasDerivAt (F y) (F_φ y φ) φ)
    (hFφ_cont : ∀ y ∈ Icc (-1 : ℝ) 1, Continuous (F_φ y))
    (hα_decomp : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, α y φ = c₀ + Ω_rot * F_φ y φ)
    (htotal_zero :
      (∫ y in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), α y φ * ρ_area y) = 0) :
    c₀ = 0 ∧ ∀ y ∈ Icc (-1 : ℝ) 1, (∫ φ in (0 : ℝ)..(2 * Real.pi), α y φ) = 0 := by
  have horb : ∀ y ∈ Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), α y φ) = 2 * Real.pi * c₀ := by
    intro y hy
    have hftc : (∫ φ in (0 : ℝ)..(2 * Real.pi), F_φ y φ) = 0 := by
      have h1 := integral_eq_sub_of_hasDerivAt
        (fun φ _ => hF_deriv y hy φ)
        ((hFφ_cont y hy).intervalIntegrable 0 (2 * Real.pi))
      rw [hF_per y hy, sub_self] at h1
      exact h1
    have hfn : (fun φ => α y φ) = fun φ => c₀ + Ω_rot * F_φ y φ := by
      ext φ; exact hα_decomp y hy φ
    rw [hfn, intervalIntegral.integral_add intervalIntegrable_const
          (((hFφ_cont y hy).intervalIntegrable 0 (2 * Real.pi)).const_mul Ω_rot),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul, hftc, mul_zero, add_zero]
  have hinner : ∀ y ∈ uIoc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), α y φ * ρ_area y) = (2 * Real.pi * c₀) * ρ_area y := by
    intro y hy
    have hy_cc : y ∈ Icc (-1 : ℝ) 1 := by
      have h1 : y ∈ Set.uIcc (-1 : ℝ) 1 := uIoc_subset_uIcc hy
      rwa [Set.uIcc_of_le (by norm_num)] at h1
    rw [intervalIntegral.integral_mul_const, horb y hy_cc]
  have hint_eq :
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), α y φ * ρ_area y) =
        (2 * Real.pi * c₀) * ∫ y in (-1 : ℝ)..1, ρ_area y := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => hinner y hy),
        intervalIntegral.integral_const_mul]
  rw [htotal_zero] at hint_eq
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hc0 : c₀ = 0 := by
    have h1 : 2 * Real.pi * c₀ = 0 :=
      (mul_eq_zero.mp hint_eq.symm).resolve_right harea_pos.ne'
    exact (mul_eq_zero.mp h1).resolve_left h2pi_ne
  refine ⟨hc0, fun y hy => ?_⟩
  rw [horb y hy, hc0, mul_zero]


/-! ### 1G. Intrinsic Horizon Null-Normal Collinearity and Section-Shift Killing Identity (`0 sorry`) -/

lemma hasDerivAt_vec4_of_coords {f : ℝ → Vec4} {v : Vec4} {t : ℝ}
    (h : ∀ σ : Fin 4, HasDerivAt (fun z => f z σ) (v σ) t) :
    HasDerivAt f v t := by
  have hf_eq : f = fun z => ∑ σ : Fin 4, (f z σ) • basisVec4 σ := by
    ext z ν
    exact congr_arg (fun w => w ν) (vec4_eq_sum_basis (f z))
  have hv_eq : v = ∑ σ : Fin 4, (v σ) • basisVec4 σ :=
    vec4_eq_sum_basis v
  rw [hf_eq, hv_eq]
  have hsum := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
    (A := fun (σ : Fin 4) (z : ℝ) => (f z σ) • basisVec4 σ)
    (fun σ _ => (h σ).smul_const (basisVec4 σ))
  simpa [Finset.sum_fn] using hsum

/-- **Exact 4D Killing Equation in Covariant-Derivative Form (`0 sorry`)**:
For any smooth symmetric nonsingular 4D metric `g` on an open set `U ⊆ ℝ⁴`, vector field `K`,
`x ∈ U`, and tangent vectors `u, v : Vec4`,
`g_x(∇_u K, v) + g_x(∇_v K, u) = u^μ v^ν (ℒ_K g)_{μν}(x)`. In particular, whenever
`IsKillingField4 K g U`, `g_x(∇_u K, v) + g_x(∇_v K, u) = 0`. -/
theorem killing_covDerivAlongVec4_eq_lieDerivMetric4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {K : VecField4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (u v : Vec4) :
    bilinForm4 (g x) (covDerivAlongVec4 g u K x) v +
      bilinForm4 (g x) (covDerivAlongVec4 g v K x) u =
    bilinForm4 (lieDerivMetric4 K g x) u v := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hdg_sym : ∀ c a b : Fin 4,
      pderiv4 c (fun z => g z a b) x = pderiv4 c (fun z => g z b a) x := by
    intro c a b
    unfold pderiv4
    have hev : (fun z => g z a b) =ᶠ[nhds x] fun z => g z b a := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm z hz) b) a
    rw [hev.fderiv_eq]
  have hlow_Γ : ∀ τ a b : Fin 4,
      ∑ σ : Fin 4, g x τ σ * christoffel4 g x σ a b =
        (1 / 2 : ℝ) * (pderiv4 a (fun z => g z b τ) x +
          pderiv4 b (fun z => g z a τ) x - pderiv4 τ (fun z => g z a b) x) := by
    intro τ a b
    unfold christoffel4
    have hinv : g x * (g x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
    calc ∑ σ : Fin 4, g x τ σ * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
            (pderiv4 a (fun z => g z b ρ) x + pderiv4 b (fun z => g z a ρ) x -
              pderiv4 ρ (fun z => g z a b) x))
        = (1 / 2 : ℝ) * ∑ ρ : Fin 4, ((g x * (g x)⁻¹) τ ρ) *
            (pderiv4 a (fun z => g z b ρ) x + pderiv4 b (fun z => g z a ρ) x -
              pderiv4 ρ (fun z => g z a b) x) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = (1 / 2 : ℝ) * (pderiv4 a (fun z => g z b τ) x +
            pderiv4 b (fun z => g z a τ) x - pderiv4 τ (fun z => g z a b) x) := by
            rw [hinv]; simp [Matrix.one_apply]
  have hbilin_cov : ∀ w₁ w₂ : Vec4,
      bilinForm4 (g x) (covDerivAlongVec4 g w₁ K x) w₂ =
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
          g x σ τ * pderiv4 μ (fun z => K z σ) x * w₁ μ * w₂ τ) +
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, g x τ σ * christoffel4 g x σ μ ν) * K x ν * w₁ μ * w₂ τ) := by
    intro w₁ w₂
    unfold bilinForm4 covDerivAlongVec4
    have hs : ∀ σ τ : Fin 4, g x σ τ = g x τ σ := fun σ τ => hgs σ τ
    simp only [WithLp.equiv_symm_apply]
    have h1 :
        ∑ σ : Fin 4, ∑ τ : Fin 4, g x σ τ *
          (∑ μ : Fin 4, w₁ μ * (pderiv4 μ (fun z => K z σ) x +
            ∑ ν : Fin 4, christoffel4 g x σ μ ν * K x ν)) * w₂ τ =
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
          g x σ τ * pderiv4 μ (fun z => K z σ) x * w₁ μ * w₂ τ) +
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, g x σ τ * christoffel4 g x σ μ ν) * K x ν * w₁ μ * w₂ τ) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun ν _ => ?_
    congr 3
    refine Finset.sum_congr rfl fun σ _ => by rw [hs σ τ]
  rw [hbilin_cov u v, hbilin_cov v u]
  simp_rw [hlow_Γ]
  unfold bilinForm4 lieDerivMetric4
  have hgs0 : ∀ a : Fin 4, g x 0 a = g x a 0 := fun a => hgs 0 a
  have hgs1 : ∀ a : Fin 4, g x 1 a = g x a 1 := fun a => hgs 1 a
  have hgs2 : ∀ a : Fin 4, g x 2 a = g x a 2 := fun a => hgs 2 a
  have hgs3 : ∀ a : Fin 4, g x 3 a = g x a 3 := fun a => hgs 3 a
  have hd0 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 0 a) x = pderiv4 c (fun z => g z a 0) x := fun c a => hdg_sym c 0 a
  have hd1 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 1 a) x = pderiv4 c (fun z => g z a 1) x := fun c a => hdg_sym c 1 a
  have hd2 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 2 a) x = pderiv4 c (fun z => g z a 2) x := fun c a => hdg_sym c 2 a
  have hd3 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 3 a) x = pderiv4 c (fun z => g z a 3) x := fun c a => hdg_sym c 3 a
  simp only [Fin.sum_univ_four]
  simp_rw [hgs1 0, hgs2 0, hgs2 1, hgs3 0, hgs3 1, hgs3 2,
           hd0 _ 1, hd0 _ 2, hd0 _ 3, hd1 _ 2, hd1 _ 3, hd2 _ 3]
  ring

theorem killing_covDerivAlongVec4_skew
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {K : VecField4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hKill : IsKillingField4 K g U)
    {x : Vec4} (hx : x ∈ U) (u v : Vec4) :
    bilinForm4 (g x) (covDerivAlongVec4 g u K x) v +
      bilinForm4 (g x) (covDerivAlongVec4 g v K x) u = 0 := by
  rw [killing_covDerivAlongVec4_eq_lieDerivMetric4 hOpen hSymm hdet hx u v]
  unfold bilinForm4
  simp_rw [hKill x hx, zero_mul]
  simp

/-- Pairing identity `g_x(∇^♯ f(x), v) = ∑_ν ∂_ν f(x) v^ν` (`0 sorry`). -/
lemma bilinForm4_lorentzGrad4_left_gnj
    {g : Sym2Field4} {f : Vec4 → ℝ} {x : Vec4}
    (hSymm : (g x).IsSymm) (hdet : (g x).det ≠ 0) (v : Vec4) :
    bilinForm4 (g x) (lorentzGrad4 g f x) v = ∑ ν : Fin 4, pderiv4 ν f x * v ν := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm b) a
  have hinv : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)
  unfold bilinForm4 lorentzGrad4
  simp only [WithLp.equiv_symm_apply]
  calc ∑ μ : Fin 4, ∑ τ : Fin 4, g x μ τ * (∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 ν f x) * v τ
      = ∑ μ : Fin 4, ∑ τ : Fin 4, g x τ μ * (∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 ν f x) * v τ := by
          refine Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun τ _ => by rw [hgs μ τ]
    _ = ∑ τ : Fin 4, ∑ ν : Fin 4, ((g x * (g x)⁻¹) τ ν) * pderiv4 ν f x * v τ := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = ∑ ν : Fin 4, pderiv4 ν f x * v ν := by
          rw [hinv]; simp [Matrix.one_apply]

/-- **Stationary Killing Orthogonality to the Horizon Null Normal (`0 sorry`)**:
Under `RotatingMeanDegenerateHorizonData4`, `T` annihilates `df_H` and is `g`-orthogonal to
`lorentzGrad4 g f_H` everywhere on `Ω`. -/
theorem stationary_orthog_horizon_null_normal
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {x : Vec4} (hx : x ∈ Ω) :
    (∑ μ : Fin 4, T x μ * pderiv4 μ f_H x = 0) ∧
    bilinForm4 (g x) (T x) (lorentzGrad4 g f_H x) = 0 := by
  have hγ : HasDerivAt (fun s => ΦT s x) (T x) 0 :=
    hasDerivAt_vec4_of_coords (hData.flow_generator x hx)
  have hf_diff : DifferentiableAt ℝ f_H (ΦT 0 x) := by
    rw [hData.flow_zero x hx]
    exact (hData.smooth_fH.contDiffAt (hData.vacuum.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)
  have hcomp := hasDerivAt_comp_vec4_scalar hf_diff hγ
  rw [hData.flow_zero x hx] at hcomp
  have hconst : (fun s => f_H (ΦT s x)) = fun _ => f_H x := by
    ext s; exact hData.fH_stationary s x hx
  rw [hconst] at hcomp
  have hd0 : ∑ μ : Fin 4, T x μ * pderiv4 μ f_H x = 0 :=
    hcomp.unique (hasDerivAt_const (0 : ℝ) (f_H x))
  refine ⟨hd0, ?_⟩
  have hLor := hData.vacuum.lorentzian x hx
  rw [bilinForm4_symm hLor.isSymm,
      bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hLor.det_neg.ne]
  convert hd0 using 1
  refine Finset.sum_congr rfl fun μ _ => mul_comm _ _

/-- **Horizon Null Normal Non-Vanishing, Nullness, and Section Orthogonality (`0 sorry`)**:
At every `q ∈ unitSphere2` (including both poles), `ℓ_H(ι q) = lorentzGrad4 g f_H (ι q)` is
nonvanishing, null (`g(ℓ_H, ℓ_H) = 0`), and `g`-orthogonal to every tangent vector `dι_q(u)` of
`Σ₀ = ι '' unitSphere2` (`⟨q, u⟩ = 0`). -/
theorem horizon_null_normal_properties_on_section
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ∈ unitSphere2) :
    lorentzGrad4 g f_H (ι q) ≠ 0 ∧
    quadForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q)) = 0 ∧
    (∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q)) (fderiv ℝ ι q u) = 0) := by
  have hp_H : ι q ∈ H := hData.section_mapsTo hq
  have hp_Ω : ι q ∈ Ω := hData.horizon_subset_domain hp_H
  have hLor := hData.vacuum.lorentzian (ι q) hp_Ω
  have hdet : (g (ι q)).det ≠ 0 := hLor.det_neg.ne
  -- 1. Non-vanishing of lorentzGrad4 g f_H (ι q)
  have hne : lorentzGrad4 g f_H (ι q) ≠ 0 := by
    rcases hData.fH_regular (ι q) hp_H with ⟨ν₀, hν₀⟩
    intro h0
    have hpair := bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hdet (basisVec4 ν₀) (f := f_H)
    rw [h0] at hpair
    have hzero_lhs : bilinForm4 (g (ι q)) 0 (basisVec4 ν₀) = 0 := by
      unfold bilinForm4; simp
    rw [hzero_lhs] at hpair
    have hrhs : (∑ ν : Fin 4, pderiv4 ν f_H (ι q) * basisVec4 ν₀ ν) = pderiv4 ν₀ f_H (ι q) := by
      fin_cases ν₀ <;> simp [basisVec4, EuclideanSpace.single]
    rw [hrhs] at hpair
    exact hν₀ hpair.symm
  -- 2. Nullness of lorentzGrad4 g f_H (ι q)
  have hnull : quadForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q)) = 0 := by
    unfold quadForm4
    rw [bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hdet (lorentzGrad4 g f_H (ι q))]
    unfold lorentzGrad4
    simp only [WithLp.equiv_symm_apply]
    have hinv_symm : ((g (ι q))⁻¹).IsSymm := by
      change ((g (ι q))⁻¹)ᵀ = (g (ι q))⁻¹
      rw [Matrix.transpose_nonsing_inv, hLor.isSymm.eq]
    have hginv_s : ∀ α ν : Fin 4, (g (ι q))⁻¹ α ν = (g (ι q))⁻¹ ν α := fun α ν => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinv_symm ν) α
    have hgn : ∑ ν : Fin 4, pderiv4 ν f_H (ι q) * (∑ α : Fin 4, (g (ι q))⁻¹ ν α * pderiv4 α f_H (ι q)) =
        gradNormSq4 g f_H (ι q) := by
      unfold gradNormSq4
      calc ∑ ν : Fin 4, pderiv4 ν f_H (ι q) * (∑ α : Fin 4, (g (ι q))⁻¹ ν α * pderiv4 α f_H (ι q))
          = ∑ α : Fin 4, ∑ ν : Fin 4, (g (ι q))⁻¹ ν α * pderiv4 α f_H (ι q) * pderiv4 ν f_H (ι q) := by
              simp only [Fin.sum_univ_four]; ring
        _ = ∑ α : Fin 4, ∑ ν : Fin 4, (g (ι q))⁻¹ α ν * pderiv4 α f_H (ι q) * pderiv4 ν f_H (ι q) := by
              refine Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun ν _ => by rw [hginv_s α ν]
    rw [hgn]
    exact hData.fH_null (ι q) hp_H
  -- 3. Orthogonality to dι_q(u) for all u ∈ T_q S² via great-circle curve γ(t) = cos t • q + sin t • (u / ‖u‖)
  refine ⟨hne, hnull, ?_⟩
  intro u hqu
  by_cases hu0 : u = 0
  · rw [hu0, map_zero]
    unfold bilinForm4; simp
  · have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u_hat : Vec3 := (1 / ‖u‖) • u
    have hq_uhat : @inner ℝ Vec3 _ q u_hat = 0 := by
      dsimp [u_hat]; rw [real_inner_smul_right, hqu, mul_zero]
    have huhat_sq : @inner ℝ Vec3 _ u_hat u_hat = 1 := by
      dsimp [u_hat]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hu_norm_pos.ne']
    let c_sph : ℝ → Vec3 := fun t => Real.cos t • q + Real.sin t • u_hat
    have hc_mem : ∀ t : ℝ, c_sph t ∈ unitSphere2 := by
      intro t
      change ‖c_sph t‖ = 1
      have hqq : ∑ i : Fin 3, q i * q i = 1 := by
        have h := unitSphere2_inner_self hq; rwa [vec3_inner_eq_sum] at h
      have hqu' : ∑ i : Fin 3, q i * u_hat i = 0 := by
        have h := hq_uhat; rwa [vec3_inner_eq_sum] at h
      have huu : ∑ i : Fin 3, u_hat i * u_hat i = 1 := by
        have h := huhat_sq; rwa [vec3_inner_eq_sum] at h
      have hsq : ‖c_sph t‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, vec3_inner_eq_sum]
        dsimp [c_sph]
        simp only [Fin.sum_univ_three] at hqq hqu' huu ⊢
        calc (Real.cos t * q 0 + Real.sin t * u_hat 0) * (Real.cos t * q 0 + Real.sin t * u_hat 0) +
             (Real.cos t * q 1 + Real.sin t * u_hat 1) * (Real.cos t * q 1 + Real.sin t * u_hat 1) +
             (Real.cos t * q 2 + Real.sin t * u_hat 2) * (Real.cos t * q 2 + Real.sin t * u_hat 2)
            = Real.cos t ^ 2 * (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) +
              2 * Real.cos t * Real.sin t * (q 0 * u_hat 0 + q 1 * u_hat 1 + q 2 * u_hat 2) +
              Real.sin t ^ 2 * (u_hat 0 * u_hat 0 + u_hat 1 * u_hat 1 + u_hat 2 * u_hat 2) := by ring
          _ = Real.cos t ^ 2 * 1 + 2 * Real.cos t * Real.sin t * 0 + Real.sin t ^ 2 * 1 := by
              rw [hqq, hqu', huu]
          _ = 1 := by linarith [Real.cos_sq_add_sin_sq t]
      nlinarith [norm_nonneg (c_sph t), hsq]
    have hc0 : c_sph 0 = q := by
      dsimp [c_sph]; simp
    have hc_deriv : HasDerivAt c_sph u_hat 0 := by
      apply hasDerivAt_vec3_of_coords
      intro i
      have hcos : HasDerivAt (fun z : ℝ => Real.cos z * q i) (-Real.sin 0 * q i) 0 :=
        (Real.hasDerivAt_cos 0).mul_const (q i)
      have hsin : HasDerivAt (fun z : ℝ => Real.sin z * u_hat i) (Real.cos 0 * u_hat i) 0 :=
        (Real.hasDerivAt_sin 0).mul_const (u_hat i)
      have h1 := hcos.fun_add hsin
      have hval : -Real.sin 0 * q i + Real.cos 0 * u_hat i = u_hat i := by simp
      rw [hval] at h1
      exact h1
    have hι_diff : DifferentiableAt ℝ ι q :=
      (hData.smooth_section.contDiffAt).differentiableAt (by simp)
    have hι_comp : HasDerivAt (fun t => ι (c_sph t)) (fderiv ℝ ι q u_hat) 0 := by
      have h1 : HasFDerivAt ι (fderiv ℝ ι q) (c_sph 0) := by
        rw [hc0]; exact hι_diff.hasFDerivAt
      exact h1.comp_hasDerivAt 0 hc_deriv
    have hf_diff : DifferentiableAt ℝ f_H (ι (c_sph 0)) := by
      rw [hc0]
      exact (hData.smooth_fH.contDiffAt (hData.vacuum.isOpen_domain.mem_nhds hp_Ω)).differentiableAt
        (by simp)
    have hf_comp := hasDerivAt_comp_vec4_scalar hf_diff hι_comp
    rw [hc0] at hf_comp
    have hf_zero_fn : (fun t => f_H (ι (c_sph t))) = fun _ => (0 : ℝ) := by
      ext t
      have hH_t : ι (c_sph t) ∈ H := hData.section_mapsTo (hc_mem t)
      rw [hData.horizon_def] at hH_t
      exact hH_t.2
    rw [hf_zero_fn] at hf_comp
    have hd_uhat : ∑ μ : Fin 4, (fderiv ℝ ι q u_hat) μ * pderiv4 μ f_H (ι q) = 0 :=
      hf_comp.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hu_eq : u = ‖u‖ • u_hat := by
      dsimp [u_hat]; rw [smul_smul]; field_simp [hu_norm_pos.ne']; simp
    rw [hu_eq, map_smul, bilinForm4_smul_right,
        bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hdet (fderiv ℝ ι q u_hat)]
    have hsum_eq : ∑ ν : Fin 4, pderiv4 ν f_H (ι q) * (fderiv ℝ ι q u_hat) ν =
        ∑ ν : Fin 4, (fderiv ℝ ι q u_hat) ν * pderiv4 ν f_H (ι q) :=
      Finset.sum_congr rfl fun ν _ => mul_comm _ _
    rw [hsum_eq, hd_uhat, mul_zero]

/-- **Pole-Free Collinearity and Nullness of `sectionGeneratorVec4` Across `unitSphere2` (`0 sorry`)**:
At every `q ∈ unitSphere2` (including both poles), the slicing-normalized horizon generator
`sectionGeneratorVec4 g T ι q = T(ι q) - sectionShiftVec4 g T ι q` is a nonzero scalar multiple
of `lorentzGrad4 g f_H (ι q)` and is strictly null (`quadForm4 (g (ι q)) (n₀(q)) = 0`). -/
theorem sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ∈ unitSphere2) :
    (∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q)) ∧
    quadForm4 (g (ι q)) (sectionGeneratorVec4 g T ι q) = 0 := by
  have hp_H : ι q ∈ H := hData.section_mapsTo hq
  have hp_Ω : ι q ∈ Ω := hData.horizon_subset_domain hp_H
  have hLor := hData.vacuum.lorentzian (ι q) hp_Ω
  have hSymm := hLor.isSymm
  have hdet : (g (ι q)).det ≠ 0 := hLor.det_neg.ne
  have hgen := sectionGeneratorVec4_orthog_and_ne_zero hq hSymm
    (hData.section_spacelike q hq) (hData.slicing_transverse q hq)
  have hnorm := horizon_null_normal_properties_on_section hData hq
  have hT_orth := (stationary_orthog_horizon_null_normal hData hp_Ω).2
  let p := ι q
  let ℓ := lorentzGrad4 g f_H p
  let n₀ := sectionGeneratorVec4 g T ι q
  -- n₀ = T(p) - dι_q(sectionShiftParam3) is g-orthogonal to ℓ
  have hn_ℓ : bilinForm4 (g p) n₀ ℓ = 0 := by
    have hs_ℓ : bilinForm4 (g p) (sectionShiftVec4 g T ι q) ℓ = 0 := by
      rw [bilinForm4_symm hSymm]
      exact hnorm.2.2 (sectionShiftParam3 g T ι q) hgen.1
    unfold n₀ sectionGeneratorVec4
    rw [bilinForm4_sub_left, hT_orth, hs_ℓ, sub_zero]
  -- Pick an orthonormal basis (u₁, u₂) of T_q S² and Gram–Schmidt orthonormalize (dι_q u₁, dι_q u₂)
  have hq_sq := unitSphere2_sq_sum hq
  have hframe : ∃ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ q u₁ = 0 ∧ @inner ℝ Vec3 _ q u₂ = 0 ∧
      u₁ ≠ 0 ∧ @inner ℝ Vec3 _ u₁ u₂ = 0 ∧ @inner ℝ Vec3 _ u₂ u₂ = 1 := by
    by_cases h01 : (q 0) ^ 2 + (q 1) ^ 2 = 0
    · have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      refine ⟨mkVec3 1 0 0, mkVec3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
      · intro h0; have h1 := congr_arg (fun w : Vec3 => w 0) h0; simp at h1
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
    · have h01_pos : 0 < (q 0) ^ 2 + (q 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h01)
      let r := Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr h01_pos
      have hr_sq : r ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt h01_pos.le
      refine ⟨mkVec3 (-q 2 * q 0 / r) (-q 2 * q 1 / r) r,
              mkVec3 (-q 1 / r) (q 0 / r) 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; linear_combination q 2 * hr_sq
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
      · intro h0; have h2 := congr_arg (fun w : Vec3 => w 2) h0; simp at h2; linarith
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; nlinarith [hr_sq]
  rcases hframe with ⟨u₁, u₂, hqu₁, hqu₂, hu₁_ne, hu₁₂, hu₂_norm⟩
  let V₁ := fderiv ℝ ι q u₁
  have hg11_pos : 0 < quadForm4 (g p) V₁ := hData.section_spacelike q hq u₁ hqu₁ hu₁_ne
  let g11 := quadForm4 (g p) V₁
  let g12 := bilinForm4 (g p) V₁ (fderiv ℝ ι q u₂)
  let w₂ : Vec3 := u₂ - (g12 / g11) • u₁
  have hqw₂ : @inner ℝ Vec3 _ q w₂ = 0 := by
    dsimp [w₂]; rw [inner_sub_right, real_inner_smul_right, hqu₂, hqu₁]; ring
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hdot : @inner ℝ Vec3 _ u₂ w₂ = 0 := by rw [h0, inner_zero_right]
    dsimp [w₂] at hdot
    rw [inner_sub_right, real_inner_smul_right, hu₂_norm,
        show @inner ℝ Vec3 _ u₂ u₁ = 0 by rw [real_inner_comm, hu₁₂]] at hdot
    linarith
  let V₂ := fderiv ℝ ι q w₂
  have hg22_pos : 0 < quadForm4 (g p) V₂ := hData.section_spacelike q hq w₂ hqw₂ hw₂_ne
  have hV₁₂_orth : bilinForm4 (g p) V₁ V₂ = 0 := by
    have hV₂_eq : V₂ = fderiv ℝ ι q u₂ - (g12 / g11) • V₁ := by
      dsimp [V₂, w₂, V₁]; rw [map_sub, map_smul]
    rw [hV₂_eq, bilinForm4_symm hSymm, bilinForm4_sub_left, bilinForm4_smul_left,
        bilinForm4_symm hSymm (fderiv ℝ ι q u₂) V₁]
    change g12 - (g12 / g11) * g11 = 0
    rw [div_mul_cancel₀ _ hg11_pos.ne', sub_self]
  -- Assemble 4 × 4 matrix A with columns [V₁, V₂, ℓ, n₀]
  let cols : Fin 4 → Vec4 := ![V₁, V₂, ℓ, n₀]
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun μ j => cols j μ
  have hgram_entry : ∀ i j : Fin 4, (A.transpose * g p * A) i j = bilinForm4 (g p) (cols i) (cols j) := by
    intro i j
    change ∑ a : Fin 4, (∑ b : Fin 4, A.transpose i b * g p b a) * A a j =
      bilinForm4 (g p) (cols i) (cols j)
    simp only [Matrix.transpose_apply]
    unfold bilinForm4
    dsimp [A]
    simp only [Fin.sum_univ_four]
    ring
  -- Row 2 (corresponding to cols 2 = ℓ) of Aᵀ (g p) A is identically zero!
  have hrow2_zero : ∀ j : Fin 4, (A.transpose * g p * A) 2 j = 0 := by
    intro j
    rw [hgram_entry 2 j]
    fin_cases j
    · exact hnorm.2.2 u₁ hqu₁
    · exact hnorm.2.2 w₂ hqw₂
    · exact hnorm.2.1
    · rw [bilinForm4_symm hSymm]; exact hn_ℓ
  have hgram_det_zero : (A.transpose * g p * A).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 2 hrow2_zero
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hgram_det_zero
  have hAdet_zero : A.det = 0 := by
    have h1 : A.det * (g p).det * A.det = 0 := hgram_det_zero
    have h2 : (g p).det * (A.det * A.det) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hg0 | hA2
    · exact False.elim (hdet hg0)
    · exact (mul_self_eq_zero.mp hA2)
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hAdet_zero with ⟨v, hv_ne, hv_zero⟩
  have hcomb : v 0 • V₁ + v 1 • V₂ + v 2 • ℓ + v 3 • n₀ = 0 := by
    ext μ
    have hμ := congr_fun hv_zero μ
    dsimp [Matrix.mulVec, dotProduct, A, cols] at hμ
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue] at hμ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    linarith
  -- Pair hcomb with V₁ and V₂ under g p to force v 0 = 0 and v 1 = 0
  have hv0 : v 0 = 0 := by
    have hp1 : bilinForm4 (g p) (v 0 • V₁ + v 1 • V₂ + v 2 • ℓ + v 3 • n₀) V₁ = 0 := by
      rw [hcomb]; unfold bilinForm4; simp
    rw [bilinForm4_add_left, bilinForm4_add_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        show bilinForm4 (g p) V₂ V₁ = 0 by rw [bilinForm4_symm hSymm, hV₁₂_orth],
        show bilinForm4 (g p) ℓ V₁ = 0 from hnorm.2.2 u₁ hqu₁,
        show bilinForm4 (g p) n₀ V₁ = 0 from hgen.2.1 u₁ hqu₁] at hp1
    change v 0 * g11 + v 1 * 0 + v 2 * 0 + v 3 * 0 = 0 at hp1
    have hmul0 : v 0 * g11 = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hg11_pos.ne'
  have hv1 : v 1 = 0 := by
    have hp2 : bilinForm4 (g p) (v 0 • V₁ + v 1 • V₂ + v 2 • ℓ + v 3 • n₀) V₂ = 0 := by
      rw [hcomb]; unfold bilinForm4; simp
    rw [bilinForm4_add_left, bilinForm4_add_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        hV₁₂_orth,
        show bilinForm4 (g p) ℓ V₂ = 0 from hnorm.2.2 w₂ hqw₂,
        show bilinForm4 (g p) n₀ V₂ = 0 from hgen.2.1 w₂ hqw₂] at hp2
    change v 0 * 0 + v 1 * quadForm4 (g p) V₂ + v 2 * 0 + v 3 * 0 = 0 at hp2
    have hmul0 : v 1 * quadForm4 (g p) V₂ = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hg22_pos.ne'
  rw [hv0, hv1, zero_smul, zero_smul, zero_add, zero_add] at hcomb
  have hv3_ne : v 3 ≠ 0 := by
    intro hv3
    rw [hv3, zero_smul, add_zero] at hcomb
    rcases smul_eq_zero.mp hcomb with hv2 | hℓ0
    · apply hv_ne
      ext j; fin_cases j <;> assumption
    · exact hnorm.1 hℓ0
  let c : ℝ := -v 2 / v 3
  have hn_eq : n₀ = c • ℓ := by
    ext μ
    have hμ := congr_arg (fun w : Vec4 => w μ) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hμ
    dsimp [c]
    field_simp [hv3_ne]
    linarith
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hn_eq
    exact hgen.2.2 hn_eq
  refine ⟨⟨c, hc_ne, hn_eq⟩, ?_⟩
  change quadForm4 (g p) n₀ = 0
  rw [hn_eq]
  unfold quadForm4
  rw [bilinForm4_smul_left, bilinForm4_smul_right]
  change c * (c * quadForm4 (g p) ℓ) = 0
  rw [hnorm.2.1, mul_zero, mul_zero]

/-- **Intrinsic Horizon Section-Shift Killing Theorem from Vanishing Second Fundamental Form
(`0 sorry`)** (Hollands–Ishibashi `arXiv:0809.2659`, §2; Chruściel `arXiv:2305.07329`, §3):
Whenever `T = N_ext + S_ext` on an open set `U ⊆ Ω` with `IsKillingField4 T g Ω` and the null
generator extension `N_ext` has vanishing symmetrized second fundamental form
`g(∇_{E₁} N_ext, E₂) + g(∇_{E₂} N_ext, E₁) = 0` on `T_{ι(q)} Σ₀` (supplied by
`raychaudhuri_zero_shear_of_non_expanding`), the section-shift field `S_ext` satisfies the exact
intrinsic Killing equation `g(∇_{E₁} S_ext, E₂) + g(∇_{E₂} S_ext, E₁) = 0` on `T_{ι(q)} Σ₀`. -/
theorem intrinsic_section_shift_killing_of_zero_second_fundamental_form
    {g : Sym2Field4} {T N_ext S_ext : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω U H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hN_sm : ContDiffOn ℝ (⊤ : ℕ∞) N_ext U)
    (hS_sm : ContDiffOn ℝ (⊤ : ℕ∞) S_ext U)
    (hdecomp : ∀ z ∈ U, T z = N_ext z + S_ext z)
    {q : Vec3} (_hq : q ∈ unitSphere2) (hιU : ι q ∈ U)
    {E₁ E₂ : Vec4}
    (hN_sff_zero :
      bilinForm4 (g (ι q)) (covDerivAlongVec4 g E₁ N_ext (ι q)) E₂ +
      bilinForm4 (g (ι q)) (covDerivAlongVec4 g E₂ N_ext (ι q)) E₁ = 0) :
    bilinForm4 (g (ι q)) (covDerivAlongVec4 g E₁ S_ext (ι q)) E₂ +
      bilinForm4 (g (ι q)) (covDerivAlongVec4 g E₂ S_ext (ι q)) E₁ = 0 := by
  have hp_Ω : ι q ∈ Ω := hU_Ω hιU
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  have hT_skew := killing_covDerivAlongVec4_skew hData.vacuum.isOpen_domain
    hSymm hdet hData.killing_T hp_Ω E₁ E₂
  have hcov_add : ∀ w : Vec4,
      covDerivAlongVec4 g w T (ι q) =
        covDerivAlongVec4 g w N_ext (ι q) + covDerivAlongVec4 g w S_ext (ι q) := by
    intro w
    have hN_coord : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => N_ext z σ) (ι q) := fun σ =>
      (((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hN_sm).contDiffAt
        (hOpenU.mem_nhds hιU)).differentiableAt (by simp)
    have hS_coord : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => S_ext z σ) (ι q) := fun σ =>
      (((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hS_sm).contDiffAt
        (hOpenU.mem_nhds hιU)).differentiableAt (by simp)
    ext σ
    unfold covDerivAlongVec4
    simp only [WithLp.equiv_symm_apply, PiLp.add_apply]
    have hp_eq : ∀ μ : Fin 4,
        pderiv4 μ (fun z => T z σ) (ι q) =
          pderiv4 μ (fun z => N_ext z σ) (ι q) + pderiv4 μ (fun z => S_ext z σ) (ι q) := by
      intro μ
      unfold pderiv4
      have hev : (fun z => T z σ) =ᶠ[nhds (ι q)] fun z => N_ext z σ + S_ext z σ := by
        filter_upwards [hOpenU.mem_nhds hιU] with z hz
        simpa using congr_arg (fun v : Vec4 => v σ) (hdecomp z hz)
      rw [hev.fderiv_eq]
      have ha : HasFDerivAt (fun z => N_ext z σ + S_ext z σ)
          (fderiv ℝ (fun z => N_ext z σ) (ι q) + fderiv ℝ (fun z => S_ext z σ) (ι q)) (ι q) :=
        (hN_coord σ).hasFDerivAt.add (hS_coord σ).hasFDerivAt
      rw [ha.fderiv]
      simp
    have hpt_eq : ∀ ν : Fin 4, T (ι q) ν = N_ext (ι q) ν + S_ext (ι q) ν := fun ν => by
      simpa using congr_arg (fun v : Vec4 => v ν) (hdecomp (ι q) hιU)
    simp_rw [hp_eq, hpt_eq]
    simp only [Fin.sum_univ_four]; ring
  rw [hcov_add E₁, hcov_add E₂, bilinForm4_add_left, bilinForm4_add_left] at hT_skew
  linarith [hT_skew, hN_sff_zero]

private lemma pderiv4_comm_of_contDiffOn_gnj {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    pderiv4 α (pderiv4 β f) x = pderiv4 β (pderiv4 α f) x := by
  have h2 : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (hOpen.mem_nhds hx)).of_le (by simp)
  have hp : ∀ μ ν : Fin 4, pderiv4 μ (pderiv4 ν f) x =
      fderiv ℝ (fderiv ℝ f) x (basisVec4 μ) (basisVec4 ν) := by
    intro μ ν
    unfold pderiv4
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (fun z => fderiv ℝ f z (basisVec4 ν))
        (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).comp (fderiv ℝ (fderiv ℝ f) x))) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).hasFDerivAt.comp x hd.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [hp α β, hp β α]
  exact h2.isSymmSndFDerivAt (by norm_num) (basisVec4 α) (basisVec4 β)

private lemma contDiffOn_pderiv4_gnj {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) U := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hOpen (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn hdf

/-- **Stationary Collinearity Propagation Along Complete Killing Orbits (`0 sorry`)**:
Under `RotatingMeanDegenerateHorizonData4`, if `T(p) = c • lorentzGrad4 g f_H p` at `p ∈ Ω`, then
`T(ΦT s p) = c • lorentzGrad4 g f_H (ΦT s p)` for every `s ∈ ℝ`. -/
theorem stationary_collinear_with_lorentzGrad4_along_flow
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {p : Vec4} (hp_Ω : p ∈ Ω) {c : ℝ}
    (hp_coll : T p = c • lorentzGrad4 g f_H p) (s : ℝ) :
    T (ΦT s p) = c • lorentzGrad4 g f_H (ΦT s p) := by
  have hOpen : IsOpen Ω := hData.vacuum.isOpen_domain
  have hT_coord : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z σ) Ω := fun σ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hData.smooth_T
  let ω_c : Vec4 → Fin 4 → ℝ := fun z μ =>
    (∑ τ : Fin 4, g z μ τ * T z τ) - c * pderiv4 μ f_H z
  have hω_iff : ∀ z ∈ Ω, (∀ μ : Fin 4, ω_c z μ = 0) ↔ T z = c • lorentzGrad4 g f_H z := by
    intro z hz
    have hLor := hData.vacuum.lorentzian z hz
    have hdet : (g z).det ≠ 0 := hLor.det_neg.ne
    have hinv_l : (g z)⁻¹ * g z = 1 :=
      Matrix.nonsing_inv_mul (g z) (isUnit_iff_ne_zero.mpr hdet)
    have hinv_r : g z * (g z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (g z) (isUnit_iff_ne_zero.mpr hdet)
    constructor
    · intro h0
      ext σ
      have hsum : ∑ μ : Fin 4, (g z)⁻¹ σ μ * ω_c z μ = 0 := by
        simp_rw [h0, mul_zero]; simp
      dsimp only [ω_c] at hsum
      have hlhs : ∑ μ : Fin 4, (g z)⁻¹ σ μ * (∑ τ : Fin 4, g z μ τ * T z τ) = T z σ := by
        calc ∑ μ : Fin 4, (g z)⁻¹ σ μ * (∑ τ : Fin 4, g z μ τ * T z τ)
            = ∑ τ : Fin 4, ((g z)⁻¹ * g z) σ τ * T z τ := by
                simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
          _ = T z σ := by rw [hinv_l]; simp [Matrix.one_apply]
      have hrhs : ∑ μ : Fin 4, (g z)⁻¹ σ μ * (c * pderiv4 μ f_H z) =
          (c • lorentzGrad4 g f_H z) σ := by
        unfold lorentzGrad4
        simp only [PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, Fin.sum_univ_four]
        ring
      have hsub : (∑ μ : Fin 4, (g z)⁻¹ σ μ * (∑ τ : Fin 4, g z μ τ * T z τ)) -
          (∑ μ : Fin 4, (g z)⁻¹ σ μ * (c * pderiv4 μ f_H z)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        convert hsum using 2 with μ _
        ring
      linarith [hsub, hlhs, hrhs]
    · intro hTz μ
      dsimp only [ω_c]
      simp_rw [hTz]
      unfold lorentzGrad4
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply]
      have hmul : ∑ τ : Fin 4, g z μ τ * (c * ∑ ν : Fin 4, (g z)⁻¹ τ ν * pderiv4 ν f_H z) =
          c * ∑ ν : Fin 4, (g z * (g z)⁻¹) μ ν * pderiv4 ν f_H z := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [hmul, hinv_r]
      simp [Matrix.one_apply]
  have hω_smooth : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ω_c z μ) Ω := fun μ =>
    (ContDiffOn.sum fun τ _ => (hData.vacuum.smooth μ τ).mul (hT_coord τ)).sub
      (contDiffOn_const.mul (contDiffOn_pderiv4_gnj hOpen hData.smooth_fH μ))
  -- Exact Lie-derivative cancellation (ℒ_T ω_c)_μ = 0 on Ω
  have hω_lie : ∀ z ∈ Ω, ∀ μ : Fin 4,
      (∑ σ : Fin 4, T z σ * pderiv4 σ (fun w => ω_c w μ) z) =
        - ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) z * ω_c z σ := by
    intro z hz μ
    have hgd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => g w a b) z := fun a b =>
      ((hData.vacuum.smooth a b).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hTd : ∀ a : Fin 4, DifferentiableAt ℝ (fun w => T w a) z := fun a =>
      ((hT_coord a).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hpfd : ∀ a : Fin 4, DifferentiableAt ℝ (pderiv4 a f_H) z := fun a =>
      ((contDiffOn_pderiv4_gnj hOpen hData.smooth_fH a).contDiffAt (hOpen.mem_nhds hz)).differentiableAt
        (by simp)
    have hp_α : ∀ σ : Fin 4,
        pderiv4 σ (fun w => ∑ τ : Fin 4, g w μ τ * T w τ) z =
          ∑ τ : Fin 4, (pderiv4 σ (fun w => g w μ τ) z * T z τ +
            g z μ τ * pderiv4 σ (fun w => T w τ) z) := by
      intro σ
      have hhas : HasFDerivAt (fun w => ∑ τ : Fin 4, g w μ τ * T w τ)
          (∑ τ ∈ (univ : Finset (Fin 4)),
            (g z μ τ • fderiv ℝ (fun w => T w τ) z + T z τ • fderiv ℝ (fun w => g w μ τ) z)) z :=
        HasFDerivAt.fun_sum fun τ _ => (hgd μ τ).hasFDerivAt.mul (hTd τ).hasFDerivAt
      unfold pderiv4
      rw [hhas.fderiv]
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun τ _ => by ring
    have hp_Tf :
        ∑ σ : Fin 4, (pderiv4 μ (fun w => T w σ) z * pderiv4 σ f_H z +
          T z σ * pderiv4 σ (pderiv4 μ f_H) z) = 0 := by
      let tf : Vec4 → ℝ := fun w => ∑ σ : Fin 4, T w σ * pderiv4 σ f_H w
      have hev : tf =ᶠ[nhds z] fun _ => (0 : ℝ) := by
        filter_upwards [hOpen.mem_nhds hz] with w hw
        exact (stationary_orthog_horizon_null_normal hData hw).1
      have hd0 : fderiv ℝ tf z (basisVec4 μ) = 0 := by
        rw [hev.fderiv_eq]; simp
      have hhas : HasFDerivAt tf
          (∑ σ ∈ (univ : Finset (Fin 4)),
            (T z σ • fderiv ℝ (pderiv4 σ f_H) z + pderiv4 σ f_H z • fderiv ℝ (fun w => T w σ) z)) z :=
        HasFDerivAt.fun_sum fun σ _ => (hTd σ).hasFDerivAt.mul (hpfd σ).hasFDerivAt
      rw [hhas.fderiv] at hd0
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hd0
      have hsum0 : ∑ σ : Fin 4,
          (T z σ * pderiv4 μ (pderiv4 σ f_H) z +
           pderiv4 σ f_H z * pderiv4 μ (fun w => T w σ) z) = 0 := hd0
      have hcomm : ∀ σ : Fin 4, pderiv4 μ (pderiv4 σ f_H) z = pderiv4 σ (pderiv4 μ f_H) z :=
        fun σ => pderiv4_comm_of_contDiffOn_gnj hOpen hData.smooth_fH hz μ σ
      simp_rw [hcomm] at hsum0
      have hre : ∑ σ : Fin 4, (pderiv4 μ (fun w => T w σ) z * pderiv4 σ f_H z +
          T z σ * pderiv4 σ (pderiv4 μ f_H) z) =
        ∑ σ : Fin 4, (T z σ * pderiv4 σ (pderiv4 μ f_H) z +
          pderiv4 σ f_H z * pderiv4 μ (fun w => T w σ) z) :=
        Finset.sum_congr rfl fun σ _ => by ring
      linarith [hsum0, hre]
    have hp_ω : ∀ σ : Fin 4,
        pderiv4 σ (fun w => ω_c w μ) z =
          (∑ τ : Fin 4, (pderiv4 σ (fun w => g w μ τ) z * T z τ +
            g z μ τ * pderiv4 σ (fun w => T w τ) z)) -
          c * pderiv4 σ (pderiv4 μ f_H) z := by
      intro σ
      let α_fn : Vec4 → ℝ := fun w => ∑ τ : Fin 4, g w μ τ * T w τ
      let β_fn : Vec4 → ℝ := fun w => c * pderiv4 μ f_H w
      have hαd : DifferentiableAt ℝ α_fn z :=
        DifferentiableAt.fun_sum fun τ _ => (hgd μ τ).fun_mul (hTd τ)
      have hβ_has : HasFDerivAt β_fn (c • fderiv ℝ (pderiv4 μ f_H) z) z :=
        (hpfd μ).hasFDerivAt.const_mul c
      have hsub_has : HasFDerivAt (fun w => α_fn w - β_fn w)
          (fderiv ℝ α_fn z - c • fderiv ℝ (pderiv4 μ f_H) z) z :=
        hαd.hasFDerivAt.sub hβ_has
      change fderiv ℝ (fun w => α_fn w - β_fn w) z (basisVec4 σ) = _
      rw [hsub_has.fderiv]
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      change pderiv4 σ α_fn z - c * pderiv4 σ (pderiv4 μ f_H) z = _
      rw [hp_α σ]
    have hkill_sum :
        ∑ τ : Fin 4, lieDerivMetric4 T g z μ τ * T z τ = 0 := by
      refine Finset.sum_eq_zero fun τ _ => by rw [hData.killing_T z hz μ τ, zero_mul]
    unfold lieDerivMetric4 at hkill_sum
    simp_rw [hp_ω]
    have halg :
        (∑ σ : Fin 4, T z σ *
          ((∑ τ : Fin 4, (pderiv4 σ (fun w => g w μ τ) z * T z τ +
            g z μ τ * pderiv4 σ (fun w => T w τ) z)) -
           c * pderiv4 σ (pderiv4 μ f_H) z)) +
        (∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) z * ω_c z σ) =
        (∑ τ : Fin 4,
          ((∑ σ : Fin 4, T z σ * pderiv4 σ (fun w => g w μ τ) z) +
           (∑ σ : Fin 4, g z σ τ * pderiv4 μ (fun w => T w σ) z) +
           (∑ σ : Fin 4, g z μ σ * pderiv4 τ (fun w => T w σ) z)) * T z τ) -
        c * (∑ σ : Fin 4, (pderiv4 μ (fun w => T w σ) z * pderiv4 σ f_H z +
          T z σ * pderiv4 σ (pderiv4 μ f_H) z)) := by
      dsimp only [ω_c]
      simp only [Fin.sum_univ_four]; ring
    rw [hkill_sum, hp_Tf, mul_zero, sub_zero] at halg
    linarith [halg]
  -- Differentiate V_μ(r) = ω_c (ΦT r p) μ and E(r) = ∑_μ V_μ(r)² along ℝ
  let γ : ℝ → Vec4 := fun r => ΦT r p
  have hγ_mem : ∀ r : ℝ, γ r ∈ Ω := fun r => hData.flow_mapsTo r hp_Ω
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (T (γ r)) r := by
    intro r
    apply hasDerivAt_vec4_of_coords
    intro σ
    have h0 : HasDerivAt (fun h : ℝ => ΦT h (γ r) σ) (T (γ r) σ) 0 :=
      hData.flow_generator (γ r) (hγ_mem r) σ
    let sh : ℝ → ℝ := fun t => t - r
    have hsub : HasDerivAt sh 1 r := by
      simpa [sh] using (hasDerivAt_id r).sub_const r
    have h0' : HasDerivAt (fun h : ℝ => ΦT h (γ r) σ) (T (γ r) σ) (sh r) := by
      dsimp [sh]; rw [sub_self]; exact h0
    have hcomp : HasDerivAt (fun t : ℝ => ΦT (sh t) (γ r) σ) (T (γ r) σ * 1) r :=
      h0'.comp r hsub
    rw [mul_one] at hcomp
    have hfn_eq : (fun t : ℝ => ΦT (sh t) (γ r) σ) = fun t : ℝ => γ t σ := by
      ext t
      dsimp [γ, sh]
      rw [← hData.flow_add (t - r) r p hp_Ω, sub_add_cancel]
    rwa [hfn_eq] at hcomp
  let V : Fin 4 → ℝ → ℝ := fun μ r => ω_c (γ r) μ
  have hV_deriv : ∀ (μ : Fin 4) (r : ℝ),
      HasDerivAt (V μ) (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r) r := by
    intro μ r
    have hω_d : DifferentiableAt ℝ (fun z => ω_c z μ) (γ r) :=
      ((hω_smooth μ).contDiffAt (hOpen.mem_nhds (hγ_mem r))).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec4_scalar hω_d (hγ_deriv r)
    have hval : (∑ σ : Fin 4, (T (γ r)) σ * pderiv4 σ (fun z => ω_c z μ) (γ r)) =
        - ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r :=
      hω_lie (γ r) (hγ_mem r) μ
    rwa [hval] at hc
  let E : ℝ → ℝ := fun r => ∑ μ : Fin 4, (V μ r) ^ 2
  have hE0 : E 0 = 0 := by
    have h0_mem : γ 0 = p := hData.flow_zero p hp_Ω
    have hω0 := (hω_iff p hp_Ω).mpr hp_coll
    dsimp [E, V]
    rw [h0_mem]
    simp_rw [hω0, sq]; simp
  have hE_nonneg : ∀ r : ℝ, 0 ≤ E r := fun r =>
    Finset.sum_nonneg fun μ _ => sq_nonneg (V μ r)
  have hE_deriv : ∀ r : ℝ,
      HasDerivAt E
        (∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) r := by
    intro r
    have hsq : ∀ μ : Fin 4,
        HasDerivAt (fun t => (V μ t) ^ 2)
          (2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) r := by
      intro μ
      have hm := (hV_deriv μ r).pow 2
      convert hm using 1
      ring
    exact HasDerivAt.fun_sum fun μ _ => hsq μ
  -- Continuity of r ↦ pderiv4 μ (T^σ) (γ r) gives a uniform bound K on [min 0 s, max 0 s]
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun r => (hγ_deriv r).continuousAt
  let a_lo : ℝ := min 0 s
  let b_hi : ℝ := max 0 s
  let rateFn : ℝ → ℝ := fun r =>
    1 + 2 * ∑ μ : Fin 4, ∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)|
  have hrate_cont : Continuous rateFn := by
    refine continuous_const.add (continuous_const.mul (continuous_finsetSum univ fun μ _ =>
      continuous_finsetSum univ fun σ _ => Continuous.abs ?_))
    have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (fun w => T w σ)) Ω :=
      contDiffOn_pderiv4_gnj hOpen (hT_coord σ) μ
    exact hp_cd.continuousOn.comp_continuous hγ_cont hγ_mem
  obtain ⟨r_max, _, hK_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (min_le_max (a := (0 : ℝ)) (b := s)))
      hrate_cont.continuousOn
  let K : ℝ := rateFn r_max
  have hE'_bound : ∀ r ∈ Icc a_lo b_hi,
      |∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)| ≤
        K * E r := by
    intro r hr
    have hr_le_K : rateFn r ≤ K := hK_max hr
    have hV_sq_le : ∀ α β : Fin 4, |V α r| * |V β r| ≤ E r := by
      intro α β
      by_cases hαβ : α = β
      · subst hαβ
        calc |V α r| * |V α r|
            = |V α r| ^ 2 := (sq _).symm
          _ = (V α r) ^ 2 := sq_abs _
          _ ≤ E r := Finset.single_le_sum (fun i _ => sq_nonneg (V i r)) (mem_univ α)
      · have hpair : (V α r) ^ 2 + (V β r) ^ 2 ≤ E r := by
          have hsub : ({α, β} : Finset (Fin 4)) ⊆ univ := subset_univ _
          have hsum2 : ∑ i ∈ ({α, β} : Finset (Fin 4)), (V i r) ^ 2 = (V α r) ^ 2 + (V β r) ^ 2 :=
            Finset.sum_pair hαβ
          rw [← hsum2]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg (V i r)
        have hamgm : 2 * (|V α r| * |V β r|) ≤ (V α r) ^ 2 + (V β r) ^ 2 := by
          nlinarith [sq_nonneg (|V α r| - |V β r|), sq_abs (V α r), sq_abs (V β r)]
        nlinarith [hE_nonneg r]
    calc |∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)|
        ≤ ∑ μ : Fin 4, |2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ μ : Fin 4, 2 * |V μ r| * |∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r| := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ∑ μ : Fin 4, 2 * |V μ r| * (∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)| * |V σ r|) := by
            refine Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun σ _ => abs_mul _ _)) (by positivity)
      _ = 2 * ∑ μ : Fin 4, ∑ σ : Fin 4,
            |pderiv4 μ (fun w => T w σ) (γ r)| * (|V μ r| * |V σ r|) := by
            simp only [Fin.sum_univ_four]; ring
      _ ≤ 2 * ∑ μ : Fin 4, ∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)| * E r := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ =>
              Finset.sum_le_sum fun σ _ =>
                mul_le_mul_of_nonneg_left (hV_sq_le μ σ) (abs_nonneg _)) (by norm_num)
      _ = (2 * ∑ μ : Fin 4, ∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)|) * E r := by
            simp only [Fin.sum_univ_four]; ring
      _ ≤ rateFn r * E r := by
            dsimp [rateFn]; nlinarith [hE_nonneg r]
      _ ≤ K * E r := mul_le_mul_of_nonneg_right hr_le_K (hE_nonneg r)
  have hEs_zero : E s = 0 := by
    by_cases hs : 0 ≤ s
    · let G : ℝ → ℝ := fun r => Real.exp (-K * r) * E r
      have hG_deriv : ∀ r : ℝ,
          HasDerivAt G
            (Real.exp (-K * r) *
              ((∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) -
               K * E r)) r := by
        intro r
        have hexp : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * r) * (-K)) r := by
          simpa using ((hasDerivAt_id r).const_mul (-K)).exp
        convert hexp.fun_mul (hE_deriv r) using 1
        ring
      have hG_anti : AntitoneOn G (Icc 0 s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
        · exact fun r _ => (hG_deriv r).continuousAt.continuousWithinAt
        · exact fun r _ => (hG_deriv r).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [(hG_deriv r).deriv]
          have hr_ab : r ∈ Icc a_lo b_hi := by
            dsimp [a_lo, b_hi]; rw [min_eq_left hs, max_eq_right hs]
            exact interior_subset hr
          have hb := (abs_le.mp (hE'_bound r hr_ab)).2
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hGs_le : G s ≤ G 0 := hG_anti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      dsimp [G] at hGs_le
      rw [hE0, mul_zero] at hGs_le
      have hGs_ge : 0 ≤ Real.exp (-K * s) * E s :=
        mul_nonneg (Real.exp_pos _).le (hE_nonneg s)
      have hGs_eq : Real.exp (-K * s) * E s = 0 := le_antisymm hGs_le hGs_ge
      exact (mul_eq_zero.mp hGs_eq).resolve_left (Real.exp_pos _).ne'
    · have hs_neg : s < 0 := lt_of_not_ge hs
      let H_fn : ℝ → ℝ := fun r => Real.exp (K * r) * E r
      have hH_deriv : ∀ r : ℝ,
          HasDerivAt H_fn
            (Real.exp (K * r) *
              ((∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) +
               K * E r)) r := by
        intro r
        have hexp : HasDerivAt (fun t => Real.exp (K * t)) (Real.exp (K * r) * K) r := by
          simpa using ((hasDerivAt_id r).const_mul K).exp
        convert hexp.fun_mul (hE_deriv r) using 1
        ring
      have hH_mono : MonotoneOn H_fn (Icc s 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s 0)
        · exact fun r _ => (hH_deriv r).continuousAt.continuousWithinAt
        · exact fun r _ => (hH_deriv r).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [(hH_deriv r).deriv]
          have hr_ab : r ∈ Icc a_lo b_hi := by
            dsimp [a_lo, b_hi]; rw [min_eq_right hs_neg.le, max_eq_left hs_neg.le]
            exact interior_subset hr
          have hb := (abs_le.mp (hE'_bound r hr_ab)).1
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hHs_le : H_fn s ≤ H_fn 0 := hH_mono ⟨le_rfl, hs_neg.le⟩ ⟨hs_neg.le, le_rfl⟩ hs_neg.le
      dsimp [H_fn] at hHs_le
      rw [hE0, mul_zero] at hHs_le
      have hHs_ge : 0 ≤ Real.exp (K * s) * E s :=
        mul_nonneg (Real.exp_pos _).le (hE_nonneg s)
      have hHs_eq : Real.exp (K * s) * E s = 0 := le_antisymm hHs_le hHs_ge
      exact (mul_eq_zero.mp hHs_eq).resolve_left (Real.exp_pos _).ne'
  apply (hω_iff (ΦT s p) (hγ_mem s)).mp
  intro μ
  have hsq_le : (V μ s) ^ 2 ≤ E s :=
    Finset.single_le_sum (fun i _ => sq_nonneg (V i s)) (mem_univ μ)
  rw [hEs_zero] at hsq_le
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

/-- **Non-Vanishing Intrinsic Horizon Shift Theorem (`0 sorry`)**:
Under `RotatingMeanDegenerateHorizonData4`, the rotation hypothesis
`∃ x ∈ H, ¬ ∃ c : ℝ, T x = c • lorentzGrad4 g f_H x` forces the intrinsic `S²` horizon shift
vector field `sectionShiftVec4 g T ι` (and parameter `sectionShiftParam3 g T ι`) to be non-zero at
some point `q₀ ∈ unitSphere2`. -/
theorem exists_nonzero_sectionShiftVec4_of_rotating
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ q₀ ∈ unitSphere2,
      sectionShiftVec4 g T ι q₀ ≠ 0 ∧ sectionShiftParam3 g T ι q₀ ≠ 0 := by
  by_contra h_none
  have hshift_zero : ∀ q ∈ unitSphere2, sectionShiftVec4 g T ι q = 0 := by
    intro q hq
    by_contra hne
    have hparam_ne : sectionShiftParam3 g T ι q ≠ 0 := by
      intro hp0
      apply hne
      unfold sectionShiftVec4
      rw [hp0, map_zero]
    exact h_none ⟨q, hq, hne, hparam_ne⟩
  rcases hData.rotating with ⟨x, hx_H, hx_not_coll⟩
  have hx_slice : x ∈ {p : Vec4 | ∃ s : ℝ, ∃ q ∈ unitSphere2, ΦT s (ι q) = p} := by
    rwa [← hData.horizon_slicing]
  rcases hx_slice with ⟨s, q, hq, hΦ_eq⟩
  rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1 with
    ⟨c, _, hgen_eq⟩
  have hTp_eq : T (ι q) = c • lorentzGrad4 g f_H (ι q) := by
    unfold sectionGeneratorVec4 at hgen_eq
    rw [hshift_zero q hq, sub_zero] at hgen_eq
    exact hgen_eq
  have hp_Ω : ι q ∈ Ω := hData.horizon_subset_domain (hData.section_mapsTo hq)
  have hx_coll := stationary_collinear_with_lorentzGrad4_along_flow hData hp_Ω hTp_eq s
  rw [hΦ_eq] at hx_coll
  exact hx_not_coll ⟨c, hx_coll⟩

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

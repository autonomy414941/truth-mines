module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterErnstReduction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conformal Rectangle Einstein–de Sitter System, Virasoro Holomorphicity, and 1-Jet Weyl Structure

Formalizes the global conformal-rectangle reduction and contracted-Bianchi / Noether
holomorphicity structure of 4D stationary axisymmetric Einstein spacetimes solving
`Ric(g) = Λ g`:

`g = -U² dt² + V² (dφ - ω dt)² + e^{2a} (μ² dx² + dy²)`

with cosmological twist potential `dY = (V³ / U) *_{γ_μ} dω` on `(x, y) ∈ ℝ²` (`OrbitPlane`):

1. **4-Equation Scalar Elliptic Conformal System (`conformalEqV`, `conformalEqU`, `conformalEqY`, `conformalEqA`)**:
   - `conformal_areaEigen_of_eqV_eqU`: exact cancellation of the frame-dragging
     energy `|dY|_{γ_μ}²` in `U eq_V + V eq_U`, proving that the orbit area density `ρ = U V`
     satisfies the principal Dirichlet eigenfunction PDE `Δ_μ(U V) + 2 Λ e^{2a} U V = 0`.
   - `areaDensity_wronskian_div`: exact Wronskian divergence identity comparing two area
     densities `(ρ₁, a₁)` and `(ρ₂, a₂)` on the same conformal domain `(D, γ_μ)`.
   - `conformal_twist_div_eq_imWeyl` & `conformal_routhian_u_free_pde`: exact twist-1-form
     divergence law `div_μ(V⁻² ∇Y) = (V / U) eq_Y + 2 e^{2a} Im E_W` and `U`-free hyperbolic
     Routhian identity `2 Δ_μ k + 2 Λ e^{2k - u_E} + (1/2)(|∇u_E|_μ² + e^{-2 u_E}|∇Y|_μ²) = 2 eq_a + (2 / V) eq_V`
     for `k = a + ln V`, `u_E = 2 ln V`.
2. **Exact Noether / Contracted-Bianchi Holomorphicity of the Weighted Virasoro Differential**:
   - `virasoro_cauchy_riemann_first_noether` & `virasoro_cauchy_riemann_second_noether`:
     universal third-order Fréchet differential identities expressing the Cauchy–Riemann
     residuals `μ⁻¹ ∂_x W_sym - ∂_y W_im` and `∂_y W_sym + μ⁻¹ ∂_x W_im` of the weighted
     Virasoro tensor as explicit linear combinations of `(eq_V, eq_U, eq_Y, eq_a)` and
     `∇(U eq_V + V eq_U)`.
   - `virasoro_holomorphic_of_conformalEinstein`: every `C³` solution of the 4 scalar
     elliptic PDEs automatically satisfies Cauchy–Riemann holomorphicity for both
     `(W_sym, W_im)` and `(W_re, W_im)` (implying `W_re ≡ W_im ≡ 0` under `ℤ₂ × ℤ₂`-even
     boundary vanishing, together with the horizon Zeroth Law and constant polar axis ratios).
3. **Exact 1-Jet Self-Dual Weyl Decomposition & Chiral Petrov Reaction Identities**:
   - `chiral_alpha_quadratic_eq_four_thirds_WL_sub_four_conj_EW`: exact 1-jet identity
     `⟨α, α⟩_ℂ = (4/3) W_L - 4 conj(E_W)` for `α = (q - p) + i j` (`(4/3) W_L - 4 Re E_W = |q - p|² - |j|²`),
     giving `Re E_W ≤ (1/3) W_L` in the static `j = 0` sector.
   - `chiral_omega_quadratic_and_master_reaction`: chiral rectangle factorization
     `(Ω_W)_z = R_- α_b`, `(Ω_W)_b = R_+ α_z` (`R_+ R_- = Q_ℂ`) yielding
     `⟨Ω_W, Ω_W⟩_ℂ = Q_ℂ ((4/3) W_L - 4 conj(E_W))` and collapsing the master Petrov-ratio
     reaction bracket `2 conj(E_W) + (6 Q_ℂ - 2/3) W_L` to `6 Q_ℂ W_L - ⟨Ω_W, Ω_W⟩_ℂ / (2 Q_ℂ)`.
   - `torus_conformal_upsilon_laplacian`: exact cancellation of `K_{h₂}` in
     `Δ_μ(a + (1/3) ln|E_W|) = (1 - Re Q_ℂ) e^{2a} W_L`.
-/

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

open Matrix Set Filter
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
noncomputable section

/-! ### 1. Conformal rectangle differential operators and Fréchet smoothness helpers -/

/-- Partial derivative `∂_x f = directional (1, 0) f` on `OrbitPlane = ℝ × ℝ`. -/
@[expose] public def dxConformal (f : OrbitPlane → ℝ) : OrbitPlane → ℝ :=
  directional (directions 0) f

/-- Partial derivative `∂_y f = directional (0, 1) f` on `OrbitPlane = ℝ × ℝ`. -/
@[expose] public def dyConformal (f : OrbitPlane → ℝ) : OrbitPlane → ℝ :=
  directional (directions 1) f

/-- Anisotropic flat conformal metric inner product `⟨df, dh⟩_μ = μ⁻² f_x h_x + f_y h_y`. -/
@[expose] public def conformalDot (μ : ℝ) (f h : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ ^ 2 * (dxConformal f p * dxConformal h p) + dyConformal f p * dyConformal h p

/-- Flat conformal Laplacian `Δ_μ f = μ⁻² f_{xx} + f_{yy}`. -/
@[expose] public def conformalLaplacian (μ : ℝ) (f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ ^ 2 * dxConformal (dxConformal f) p + dyConformal (dyConformal f) p

/-- Weighted conformal divergence `div_μ(w ∇f) = μ⁻² ∂_x(w f_x) + ∂_y(w f_y)`. -/
@[expose] public def conformalDiv (μ : ℝ) (w f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ ^ 2 * dxConformal (fun q => w q * dxConformal f q) p +
    dyConformal (fun q => w q * dyConformal f q) p

private theorem dir_contDiffAt {k : ℕ} {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (v : OrbitPlane) (hf : ContDiffAt ℝ (k + 1 : ℕ) f p) :
    ContDiffAt ℝ k (directional v f) p := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ f) p :=
    hf.fderiv_right (m := k) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p h1

private theorem dir_diffAt {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (v : OrbitPlane) (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (directional v f) p :=
  (dir_contDiffAt (k := 1) v hf).differentiableAt (by decide)

private theorem dir_comm2 {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (u v : OrbitPlane) :
    directional u (directional v f) p = directional v (directional u f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [hd u v, hd v u, hsym.eq u v]

private theorem dx_dy_comm {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) :
    dxConformal (dyConformal f) p = dyConformal (dxConformal f) p :=
  dir_comm2 hf (directions 0) (directions 1)

private theorem dir_comm3_outer {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 3 f p) (u v w : OrbitPlane) :
    directional u (directional v (directional w f)) p =
      directional v (directional u (directional w f)) p :=
  dir_comm2 (dir_contDiffAt (k := 2) w hf) u v

private theorem dir_comm3_inner {f : OrbitPlane → ℝ} {Ω : Set OrbitPlane} {p : OrbitPlane}
    (hO : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) (hp : p ∈ Ω) (u v w : OrbitPlane) :
    directional u (directional v (directional w f)) p =
      directional u (directional w (directional v f)) p := by
  refine directional_congr u ?_
  filter_upwards [hO.mem_nhds hp] with q hq
  exact dir_comm2 ((hf.contDiffAt (hO.mem_nhds hq)).of_le (by norm_num)) v w

private theorem diffAt_div_cr {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt

private theorem dir_div_cr (v : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    directional v (fun q => f q / g q) p =
      (directional v f p * g p - f p * directional v g p) / (g p) ^ 2 := by
  have hi : HasFDerivAt (fun q => (g q)⁻¹) ((-((g p) ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt
  have hei : directional v (fun q => (g q)⁻¹) p = (-((g p) ^ 2)⁻¹) * directional v g p := by
    unfold directional; rw [hi.fderiv]; rfl
  simp_rw [div_eq_mul_inv]
  rw [directional_mul_real v hf hi.differentiableAt, hei]
  field_simp [hne]; ring

private theorem dir_neg_cr (v : OrbitPlane) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    directional v (fun q => -f q) p = -directional v f p := by
  unfold directional; rw [fderiv_fun_neg]; rfl

private theorem dir_const_mul_cr (v : OrbitPlane) (c : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => c * f q) p = c * directional v f p := by
  rw [directional_mul_real v (differentiableAt_const c) hf, directional_const, zero_mul, zero_add]

private theorem dAdd {A B : OrbitPlane → ℝ} {p : OrbitPlane}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    DifferentiableAt ℝ (fun q => A q + B q) p := hA.add hB

private theorem dSub {A B : OrbitPlane → ℝ} {p : OrbitPlane}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    DifferentiableAt ℝ (fun q => A q - B q) p := hA.sub hB

private theorem dMul {A B : OrbitPlane → ℝ} {p : OrbitPlane}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    DifferentiableAt ℝ (fun q => A q * B q) p := hA.mul hB

private theorem dCmul (c : ℝ) {A : OrbitPlane → ℝ} {p : OrbitPlane}
    (hA : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (fun q => c * A q) p := (differentiableAt_const c).mul hA

private theorem dPow2 {A : OrbitPlane → ℝ} {p : OrbitPlane}
    (hA : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (fun q => (A q) ^ 2) p := by
  have h : (fun q => (A q) ^ 2) = fun q => A q * A q := funext fun _ => sq _
  rw [h]; exact dMul hA hA

private theorem dPow3 {A : OrbitPlane → ℝ} {p : OrbitPlane}
    (hA : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (fun q => (A q) ^ 3) p := by
  have h : (fun q => (A q) ^ 3) = fun q => (A q) ^ 2 * A q := funext fun _ => pow_succ _ 2
  rw [h]; exact dMul (dPow2 hA) hA

private theorem dir_pow_two_cr (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => (f q) ^ 2) p = 2 * f p * directional v f p := by
  have h : (fun q => (f q) ^ 2) = fun q => f q * f q := funext fun _ => sq _
  rw [h, directional_mul_real v hf hf]; ring

private theorem dir_pow_three_cr (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => (f q) ^ 3) p = 3 * (f p) ^ 2 * directional v f p := by
  have h : (fun q => (f q) ^ 3) = fun q => (f q) ^ 2 * f q := funext fun _ => pow_succ _ 2
  rw [h, directional_mul_real v (dPow2 hf) hf, dir_pow_two_cr v hf]; ring

private theorem dir_pow_four_cr (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => (f q) ^ 4) p = 4 * (f p) ^ 3 * directional v f p := by
  have h : (fun q => (f q) ^ 4) = fun q => (f q) ^ 3 * f q := funext fun _ => pow_succ _ 3
  rw [h, directional_mul_real v (dPow3 hf) hf, dir_pow_three_cr v hf]; ring

private theorem dir_exp_two_cr (v : OrbitPlane) {a : OrbitPlane → ℝ} {p : OrbitPlane}
    (ha : DifferentiableAt ℝ a p) :
    directional v (fun q => Real.exp (2 * a q)) p =
      2 * directional v a p * Real.exp (2 * a p) := by
  have h2a : HasFDerivAt (fun q => 2 * a q) ((2 : ℝ) • fderiv ℝ a p) p :=
    ha.hasFDerivAt.const_mul 2
  have hexp : HasFDerivAt (fun q => Real.exp (2 * a q))
      (Real.exp (2 * a p) • ((2 : ℝ) • fderiv ℝ a p)) p :=
    h2a.exp
  unfold directional
  rw [hexp.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-! ### 2. The 4-equation conformal Einstein–de Sitter system and Virasoro holomorphicity -/

/-- First scalar conformal Einstein–de Sitter residual
`eq_V = Δ_μ V + ⟨dU, dV⟩_μ / U + |dY|_μ² / (2 V³) + Λ e^{2a} V`. -/
@[expose] public def conformalEqV
    (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ V p + conformalDot μ U V p / U p +
    conformalDot μ Y Y p / (2 * (V p) ^ 3) + Λ * Real.exp (2 * a p) * V p

/-- Second scalar conformal Einstein–de Sitter residual
`eq_U = Δ_μ U + ⟨dU, dV⟩_μ / V - U |dY|_μ² / (2 V⁴) + Λ e^{2a} U`. -/
@[expose] public def conformalEqU
    (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ U p + conformalDot μ U V p / V p -
    U p * conformalDot μ Y Y p / (2 * (V p) ^ 4) + Λ * Real.exp (2 * a p) * U p

/-- Third scalar conformal Einstein–de Sitter residual (twist conservation)
`eq_Y = div_μ((U / V³) ∇Y)`. -/
@[expose] public def conformalEqY
    (μ : ℝ) (U V Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalDiv μ (fun q => U q / (V q) ^ 3) Y p

/-- Fourth scalar conformal Einstein–de Sitter residual (orbit Gauss-curvature equation)
`eq_a = Δ_μ a - ⟨dU, dV⟩_μ / (U V) - |dY|_μ² / (4 V⁴)`. -/
@[expose] public def conformalEqA
    (μ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ a p - conformalDot μ U V p / (U p * V p) -
    conformalDot μ Y Y p / (4 * (V p) ^ 4)

/-- Forming `U · conformalEqV + V · conformalEqU` cancels the frame-dragging energy `|dY|_μ²`
identically and yields the principal Dirichlet eigenfunction equation
`Δ_μ(U V) + 2 Λ e^{2a} (U V)` for the orbit area density `ρ = U V`. -/
public theorem conformal_areaEigen_of_eqV_eqU
    (μ Λ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 2 U p) (hV : ContDiffAt ℝ 2 V p)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0) :
    U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p =
      conformalLaplacian μ (fun q => U q * V q) p +
        2 * Λ * Real.exp (2 * a p) * (U p * V p) := by
  have hUd : DifferentiableAt ℝ U p := hU.differentiableAt (by decide)
  have hVd : DifferentiableAt ℝ V p := hV.differentiableAt (by decide)
  have hUxd : DifferentiableAt ℝ (dxConformal U) p := dir_diffAt (directions 0) hU
  have hUyd : DifferentiableAt ℝ (dyConformal U) p := dir_diffAt (directions 1) hU
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV
  have hUVx : dxConformal (fun q => U q * V q) =ᶠ[𝓝 p]
      fun q => dxConformal U q * V q + U q * dxConformal V q := by
    filter_upwards [hU.eventually (by norm_num), hV.eventually (by norm_num)] with q hUq hVq
    exact directional_mul_real (directions 0)
      (hUq.differentiableAt (by decide)) (hVq.differentiableAt (by decide))
  have hUVy : dyConformal (fun q => U q * V q) =ᶠ[𝓝 p]
      fun q => dyConformal U q * V q + U q * dyConformal V q := by
    filter_upwards [hU.eventually (by norm_num), hV.eventually (by norm_num)] with q hUq hVq
    exact directional_mul_real (directions 1)
      (hUq.differentiableAt (by decide)) (hVq.differentiableAt (by decide))
  unfold conformalEqV conformalEqU conformalLaplacian conformalDot
  unfold dxConformal at hUVx hUxd hVxd ⊢
  unfold dyConformal at hUVy hUyd hVyd ⊢
  rw [directional_congr (directions 0) hUVx, directional_congr (directions 1) hUVy,
      directional_add_real (directions 0) (dMul hUxd hVd) (dMul hUd hVxd),
      directional_add_real (directions 1) (dMul hUyd hVd) (dMul hUd hVyd),
      directional_mul_real (directions 0) hUxd hVd,
      directional_mul_real (directions 0) hUd hVxd,
      directional_mul_real (directions 1) hUyd hVd,
      directional_mul_real (directions 1) hUd hVyd]
  field_simp [hUne, hVne]
  ring

/-- Wronskian divergence identity comparing two area densities `(ρ₁, a₁)` and `(ρ₂, a₂)`
on `(D, γ_μ)`:
`div_μ(ρ₂² ∇(ρ₁ / ρ₂)) = ρ₂ (Δ_μ ρ₁ + 2 Λ e^{2 a₁} ρ₁) - ρ₁ (Δ_μ ρ₂ + 2 Λ e^{2 a₂} ρ₂) - 2 Λ ρ₁ ρ₂ (e^{2 a₁} - e^{2 a₂})`.
In particular, when both solve the area-eigenfunction PDE, `a₁ = a₂` forces `ρ₁ / ρ₂` harmonic
with weight `ρ₂²`, while integrating over `D` with `ρ₁|_{∂D} = ρ₂|_{∂D} = 0` forces
`∫_D ρ₁ ρ₂ (e^{2 a₁} - e^{2 a₂}) dx dy = 0`. -/
public theorem areaDensity_wronskian_div
    (μ Λ : ℝ) {ρ₁ ρ₂ a₁ a₂ : OrbitPlane → ℝ} {p : OrbitPlane}
    (hρ₁ : ContDiffAt ℝ 2 ρ₁ p) (hρ₂ : ContDiffAt ℝ 2 ρ₂ p) (hne : ρ₂ p ≠ 0) :
    conformalDiv μ (fun q => (ρ₂ q) ^ 2) (fun q => ρ₁ q / ρ₂ q) p =
      ρ₂ p * (conformalLaplacian μ ρ₁ p + 2 * Λ * Real.exp (2 * a₁ p) * ρ₁ p) -
        ρ₁ p * (conformalLaplacian μ ρ₂ p + 2 * Λ * Real.exp (2 * a₂ p) * ρ₂ p) -
        2 * Λ * ρ₁ p * ρ₂ p * (Real.exp (2 * a₁ p) - Real.exp (2 * a₂ p)) := by
  have h1d : DifferentiableAt ℝ ρ₁ p := hρ₁.differentiableAt (by decide)
  have h2d : DifferentiableAt ℝ ρ₂ p := hρ₂.differentiableAt (by decide)
  have h1xd := dir_diffAt (directions 0) hρ₁
  have h1yd := dir_diffAt (directions 1) hρ₁
  have h2xd := dir_diffAt (directions 0) hρ₂
  have h2yd := dir_diffAt (directions 1) hρ₂
  have hne_ev : ∀ᶠ q in 𝓝 p, ρ₂ q ≠ 0 := h2d.continuousAt.eventually_ne hne
  have hwx : (fun q => (ρ₂ q) ^ 2 * dxConformal (fun r => ρ₁ r / ρ₂ r) q) =ᶠ[𝓝 p]
      fun q => dxConformal ρ₁ q * ρ₂ q - ρ₁ q * dxConformal ρ₂ q := by
    filter_upwards [hρ₁.eventually (by norm_num), hρ₂.eventually (by norm_num), hne_ev]
      with q h1q h2q hneq
    unfold dxConformal
    rw [dir_div_cr (directions 0) (h1q.differentiableAt (by decide))
      (h2q.differentiableAt (by decide)) hneq]
    field_simp [hneq]
  have hwy : (fun q => (ρ₂ q) ^ 2 * dyConformal (fun r => ρ₁ r / ρ₂ r) q) =ᶠ[𝓝 p]
      fun q => dyConformal ρ₁ q * ρ₂ q - ρ₁ q * dyConformal ρ₂ q := by
    filter_upwards [hρ₁.eventually (by norm_num), hρ₂.eventually (by norm_num), hne_ev]
      with q h1q h2q hneq
    unfold dyConformal
    rw [dir_div_cr (directions 1) (h1q.differentiableAt (by decide))
      (h2q.differentiableAt (by decide)) hneq]
    field_simp [hneq]
  unfold conformalDiv conformalLaplacian
  unfold dxConformal at hwx ⊢
  unfold dyConformal at hwy ⊢
  change μ⁻¹ ^ 2 * directional (directions 0) (fun q => (ρ₂ q) ^ 2 * directional (directions 0) (fun r => ρ₁ r / ρ₂ r) q) p +
      directional (directions 1) (fun q => (ρ₂ q) ^ 2 * directional (directions 1) (fun r => ρ₁ r / ρ₂ r) q) p = _
  rw [directional_congr (directions 0) hwx, directional_congr (directions 1) hwy,
      directional_sub_real (directions 0) (dMul h1xd h2d) (dMul h1d h2xd),
      directional_sub_real (directions 1) (dMul h1yd h2d) (dMul h1d h2yd),
      directional_mul_real (directions 0) h1xd h2d,
      directional_mul_real (directions 0) h1d h2xd,
      directional_mul_real (directions 1) h1yd h2d,
      directional_mul_real (directions 1) h1d h2yd]
  ring

/-- Balanced real component `W_sym = W_re + (eq_V + eq_U)` of the weighted Virasoro
quadratic differential `U V (μ⁻² Ein_{xx} - Ein_{yy} - 2 i μ⁻¹ Ein_{xy})`:
`(U V_{yy} + V U_{yy}) - μ⁻² (U V_{xx} + V U_{xx}) + 2 μ⁻² (U V)_x a_x - 2 (U V)_y a_y - (U / (2 V³)) (μ⁻² Y_x² - Y_y²)`. -/
@[expose] public def virasoroSym
    (μ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (U p * dyConformal (dyConformal V) p + V p * dyConformal (dyConformal U) p) -
    μ⁻¹ ^ 2 * (U p * dxConformal (dxConformal V) p + V p * dxConformal (dxConformal U) p) +
    2 * μ⁻¹ ^ 2 * (dxConformal U p * V p + U p * dxConformal V p) * dxConformal a p -
    2 * (dyConformal U p * V p + U p * dyConformal V p) * dyConformal a p -
    (U p / (2 * (V p) ^ 3)) *
      (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 - (dyConformal Y p) ^ 2)

/-- Raw real component `W_re = U V (μ⁻² Ein_{xx} - Ein_{yy})` of the weighted Virasoro
quadratic differential (`virasoroSym - (U · conformalEqV + V · conformalEqU)`). -/
@[expose] public def virasoroRe
    (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  virasoroSym μ U V a Y p -
    (U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p)

/-- Imaginary component `W_im = -2 μ⁻¹ U V Ein_{xy}` of the weighted Virasoro
quadratic differential:
`μ⁻¹ [2 (U V_{xy} + V U_{xy}) - 2 (U V)_x a_y - 2 (U V)_y a_x + (U / V³) Y_x Y_y]`. -/
@[expose] public def virasoroIm
    (μ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ * (2 * (U p * dxConformal (dyConformal V) p + V p * dxConformal (dyConformal U) p) -
    2 * (dxConformal U p * V p + U p * dxConformal V p) * dyConformal a p -
    2 * (dyConformal U p * V p + U p * dyConformal V p) * dxConformal a p +
    (U p / (V p) ^ 3) * dxConformal Y p * dyConformal Y p)

private theorem conformalEqV_expand (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) :
    conformalEqV μ Λ U V a Y p =
      μ⁻¹ ^ 2 * dxConformal (dxConformal V) p + dyConformal (dyConformal V) p +
        (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) +
          dyConformal U p * dyConformal V p) / U p +
        (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2) / (2 * (V p) ^ 3) +
        Λ * Real.exp (2 * a p) * V p := by
  unfold conformalEqV conformalLaplacian conformalDot
  ring

private theorem conformalEqU_expand (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) :
    conformalEqU μ Λ U V a Y p =
      μ⁻¹ ^ 2 * dxConformal (dxConformal U) p + dyConformal (dyConformal U) p +
        (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) +
          dyConformal U p * dyConformal V p) / V p -
        U p * (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2) / (2 * (V p) ^ 4) +
        Λ * Real.exp (2 * a p) * U p := by
  unfold conformalEqU conformalLaplacian conformalDot
  ring

private theorem conformalEqY_expand (μ : ℝ) {U V Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 2 U p) (hV : ContDiffAt ℝ 2 V p) (hY : ContDiffAt ℝ 2 Y p)
    (hVne : V p ≠ 0) :
    conformalEqY μ U V Y p =
      μ⁻¹ ^ 2 * (((dxConformal U p * V p - 3 * U p * dxConformal V p) / (V p) ^ 4) *
          dxConformal Y p + (U p / (V p) ^ 3) * dxConformal (dxConformal Y) p) +
        (((dyConformal U p * V p - 3 * U p * dyConformal V p) / (V p) ^ 4) *
          dyConformal Y p + (U p / (V p) ^ 3) * dyConformal (dyConformal Y) p) := by
  have hUd := hU.differentiableAt (by decide)
  have hVd := hV.differentiableAt (by decide)
  have hYxd : DifferentiableAt ℝ (dxConformal Y) p := dir_diffAt (directions 0) hY
  have hYyd : DifferentiableAt ℝ (dyConformal Y) p := dir_diffAt (directions 1) hY
  have hV3ne : (V p) ^ 3 ≠ 0 := pow_ne_zero 3 hVne
  have hwd : DifferentiableAt ℝ (fun q => U q / (V q) ^ 3) p :=
    diffAt_div_cr hUd (dPow3 hVd) hV3ne
  unfold conformalEqY conformalDiv
  change μ⁻¹ ^ 2 * directional (directions 0) (fun q => (U q / (V q) ^ 3) * dxConformal Y q) p +
      directional (directions 1) (fun q => (U q / (V q) ^ 3) * dyConformal Y q) p = _
  rw [directional_mul_real (directions 0) hwd hYxd,
      directional_mul_real (directions 1) hwd hYyd,
      dir_div_cr (directions 0) hUd (dPow3 hVd) hV3ne,
      dir_div_cr (directions 1) hUd (dPow3 hVd) hV3ne,
      dir_pow_three_cr (directions 0) hVd,
      dir_pow_three_cr (directions 1) hVd]
  unfold dxConformal dyConformal
  field_simp [hVne]

private theorem dir_U_div_two_V3 (v : OrbitPlane) {U V : OrbitPlane → ℝ} {p : OrbitPlane}
    (hUd : DifferentiableAt ℝ U p) (hVd : DifferentiableAt ℝ V p) (hVne : V p ≠ 0) :
    directional v (fun q => U q / (2 * (V q) ^ 3)) p =
      (directional v U p * V p - 3 * U p * directional v V p) / (2 * (V p) ^ 4) := by
  have h2V3ne : 2 * (V p) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hVne)
  rw [dir_div_cr v hUd (dCmul 2 (dPow3 hVd)) h2V3ne,
      dir_const_mul_cr v 2 (dPow3 hVd), dir_pow_three_cr v hVd]
  field_simp [hVne]

private theorem dir_U_div_V3 (v : OrbitPlane) {U V : OrbitPlane → ℝ} {p : OrbitPlane}
    (hUd : DifferentiableAt ℝ U p) (hVd : DifferentiableAt ℝ V p) (hVne : V p ≠ 0) :
    directional v (fun q => U q / (V q) ^ 3) p =
      (directional v U p * V p - 3 * U p * directional v V p) / (V p) ^ 4 := by
  have hV3ne : (V p) ^ 3 ≠ 0 := pow_ne_zero 3 hVne
  rw [dir_div_cr v hUd (dPow3 hVd) hV3ne, dir_pow_three_cr v hVd]
  field_simp [hVne]

private theorem dx_virasoroSym_expand (μ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 3 U p) (hV : ContDiffAt ℝ 3 V p)
    (ha : ContDiffAt ℝ 2 a p) (hY : ContDiffAt ℝ 2 Y p) (hVne : V p ≠ 0) :
    dxConformal (virasoroSym μ U V a Y) p =
      (dxConformal U p * dyConformal (dyConformal V) p +
        U p * dxConformal (dyConformal (dyConformal V)) p +
        dxConformal V p * dyConformal (dyConformal U) p +
        V p * dxConformal (dyConformal (dyConformal U)) p) -
      μ⁻¹ ^ 2 * (dxConformal U p * dxConformal (dxConformal V) p +
        U p * dxConformal (dxConformal (dxConformal V)) p +
        dxConformal V p * dxConformal (dxConformal U) p +
        V p * dxConformal (dxConformal (dxConformal U)) p) +
      2 * μ⁻¹ ^ 2 * ((dxConformal (dxConformal U) p * V p +
          2 * dxConformal U p * dxConformal V p +
          U p * dxConformal (dxConformal V) p) * dxConformal a p +
        (dxConformal U p * V p + U p * dxConformal V p) * dxConformal (dxConformal a) p) -
      2 * ((dxConformal (dyConformal U) p * V p + dyConformal U p * dxConformal V p +
          dxConformal U p * dyConformal V p + U p * dxConformal (dyConformal V) p) *
          dyConformal a p +
        (dyConformal U p * V p + U p * dyConformal V p) * dxConformal (dyConformal a) p) -
      (((dxConformal U p * V p - 3 * U p * dxConformal V p) / (2 * (V p) ^ 4)) *
          (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 - (dyConformal Y p) ^ 2) +
        (U p / (2 * (V p) ^ 3)) *
          (2 * μ⁻¹ ^ 2 * dxConformal Y p * dxConformal (dxConformal Y) p -
            2 * dyConformal Y p * dxConformal (dyConformal Y) p)) := by
  have hU2 : ContDiffAt ℝ 2 U p := hU.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hUd := hU2.differentiableAt (by decide)
  have hVd := hV2.differentiableAt (by decide)
  have hUxd : DifferentiableAt ℝ (dxConformal U) p := dir_diffAt (directions 0) hU2
  have hUyd : DifferentiableAt ℝ (dyConformal U) p := dir_diffAt (directions 1) hU2
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV2
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV2
  have haxd : DifferentiableAt ℝ (dxConformal a) p := dir_diffAt (directions 0) ha
  have hayd : DifferentiableAt ℝ (dyConformal a) p := dir_diffAt (directions 1) ha
  have hYxd : DifferentiableAt ℝ (dxConformal Y) p := dir_diffAt (directions 0) hY
  have hYyd : DifferentiableAt ℝ (dyConformal Y) p := dir_diffAt (directions 1) hY
  have hdUxx : DifferentiableAt ℝ (dxConformal (dxConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 0) hU)).differentiableAt (by decide)
  have hdUyy : DifferentiableAt ℝ (dyConformal (dyConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 1) (dir_contDiffAt (k := 2) (directions 1) hU)).differentiableAt (by decide)
  have hdVxx : DifferentiableAt ℝ (dxConformal (dxConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 0) hV)).differentiableAt (by decide)
  have hdVyy : DifferentiableAt ℝ (dyConformal (dyConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 1) (dir_contDiffAt (k := 2) (directions 1) hV)).differentiableAt (by decide)
  have h2V3ne : 2 * (V p) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hVne)
  have hwY : DifferentiableAt ℝ (fun q => U q / (2 * (V q) ^ 3)) p :=
    diffAt_div_cr hUd (dCmul 2 (dPow3 hVd)) h2V3ne
  have hqY := dSub (dCmul (μ⁻¹ ^ 2) (dPow2 hYxd)) (dPow2 hYyd)
  have h1 := dAdd (dMul hUd hdVyy) (dMul hVd hdUyy)
  have h2 := dCmul (μ⁻¹ ^ 2) (dAdd (dMul hUd hdVxx) (dMul hVd hdUxx))
  have h3 := dMul (dCmul (2 * μ⁻¹ ^ 2) (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) haxd
  have h4 := dMul (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) hayd
  have h5 := dMul hwY hqY
  unfold virasoroSym
  change directional (directions 0) _ p = _
  rw [directional_sub_real (directions 0) (dSub (dAdd (dSub h1 h2) h3) h4) h5,
      directional_sub_real (directions 0) (dAdd (dSub h1 h2) h3) h4,
      directional_add_real (directions 0) (dSub h1 h2) h3,
      directional_sub_real (directions 0) h1 h2,
      directional_add_real (directions 0) (dMul hUd hdVyy) (dMul hVd hdUyy),
      directional_mul_real (directions 0) hUd hdVyy,
      directional_mul_real (directions 0) hVd hdUyy,
      dir_const_mul_cr (directions 0) (μ⁻¹ ^ 2) (dAdd (dMul hUd hdVxx) (dMul hVd hdUxx)),
      directional_add_real (directions 0) (dMul hUd hdVxx) (dMul hVd hdUxx),
      directional_mul_real (directions 0) hUd hdVxx,
      directional_mul_real (directions 0) hVd hdUxx,
      directional_mul_real (directions 0) (dCmul (2 * μ⁻¹ ^ 2) (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) haxd,
      dir_const_mul_cr (directions 0) (2 * μ⁻¹ ^ 2) (dAdd (dMul hUxd hVd) (dMul hUd hVxd)),
      directional_add_real (directions 0) (dMul hUxd hVd) (dMul hUd hVxd),
      directional_mul_real (directions 0) hUxd hVd,
      directional_mul_real (directions 0) hUd hVxd,
      directional_mul_real (directions 0) (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) hayd,
      dir_const_mul_cr (directions 0) 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd)),
      directional_add_real (directions 0) (dMul hUyd hVd) (dMul hUd hVyd),
      directional_mul_real (directions 0) hUyd hVd,
      directional_mul_real (directions 0) hUd hVyd,
      directional_mul_real (directions 0) hwY hqY,
      dir_U_div_two_V3 (directions 0) hUd hVd hVne,
      directional_sub_real (directions 0) (dCmul (μ⁻¹ ^ 2) (dPow2 hYxd)) (dPow2 hYyd),
      dir_const_mul_cr (directions 0) (μ⁻¹ ^ 2) (dPow2 hYxd),
      dir_pow_two_cr (directions 0) hYxd,
      dir_pow_two_cr (directions 0) hYyd]
  unfold dxConformal
  ring

private theorem dy_virasoroSym_expand (μ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 3 U p) (hV : ContDiffAt ℝ 3 V p)
    (ha : ContDiffAt ℝ 2 a p) (hY : ContDiffAt ℝ 2 Y p) (hVne : V p ≠ 0) :
    dyConformal (virasoroSym μ U V a Y) p =
      (dyConformal U p * dyConformal (dyConformal V) p +
        U p * dyConformal (dyConformal (dyConformal V)) p +
        dyConformal V p * dyConformal (dyConformal U) p +
        V p * dyConformal (dyConformal (dyConformal U)) p) -
      μ⁻¹ ^ 2 * (dyConformal U p * dxConformal (dxConformal V) p +
        U p * dyConformal (dxConformal (dxConformal V)) p +
        dyConformal V p * dxConformal (dxConformal U) p +
        V p * dyConformal (dxConformal (dxConformal U)) p) +
      2 * μ⁻¹ ^ 2 * ((dyConformal (dxConformal U) p * V p +
          dxConformal U p * dyConformal V p + dyConformal U p * dxConformal V p +
          U p * dyConformal (dxConformal V) p) * dxConformal a p +
        (dxConformal U p * V p + U p * dxConformal V p) * dyConformal (dxConformal a) p) -
      2 * ((dyConformal (dyConformal U) p * V p +
          2 * dyConformal U p * dyConformal V p +
          U p * dyConformal (dyConformal V) p) * dyConformal a p +
        (dyConformal U p * V p + U p * dyConformal V p) * dyConformal (dyConformal a) p) -
      (((dyConformal U p * V p - 3 * U p * dyConformal V p) / (2 * (V p) ^ 4)) *
          (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 - (dyConformal Y p) ^ 2) +
        (U p / (2 * (V p) ^ 3)) *
          (2 * μ⁻¹ ^ 2 * dxConformal Y p * dyConformal (dxConformal Y) p -
            2 * dyConformal Y p * dyConformal (dyConformal Y) p)) := by
  have hU2 : ContDiffAt ℝ 2 U p := hU.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hUd := hU2.differentiableAt (by decide)
  have hVd := hV2.differentiableAt (by decide)
  have hUxd : DifferentiableAt ℝ (dxConformal U) p := dir_diffAt (directions 0) hU2
  have hUyd : DifferentiableAt ℝ (dyConformal U) p := dir_diffAt (directions 1) hU2
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV2
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV2
  have haxd : DifferentiableAt ℝ (dxConformal a) p := dir_diffAt (directions 0) ha
  have hayd : DifferentiableAt ℝ (dyConformal a) p := dir_diffAt (directions 1) ha
  have hYxd : DifferentiableAt ℝ (dxConformal Y) p := dir_diffAt (directions 0) hY
  have hYyd : DifferentiableAt ℝ (dyConformal Y) p := dir_diffAt (directions 1) hY
  have hdUxx : DifferentiableAt ℝ (dxConformal (dxConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 0) hU)).differentiableAt (by decide)
  have hdUyy : DifferentiableAt ℝ (dyConformal (dyConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 1) (dir_contDiffAt (k := 2) (directions 1) hU)).differentiableAt (by decide)
  have hdVxx : DifferentiableAt ℝ (dxConformal (dxConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 0) hV)).differentiableAt (by decide)
  have hdVyy : DifferentiableAt ℝ (dyConformal (dyConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 1) (dir_contDiffAt (k := 2) (directions 1) hV)).differentiableAt (by decide)
  have h2V3ne : 2 * (V p) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hVne)
  have hwY : DifferentiableAt ℝ (fun q => U q / (2 * (V q) ^ 3)) p :=
    diffAt_div_cr hUd (dCmul 2 (dPow3 hVd)) h2V3ne
  have hqY := dSub (dCmul (μ⁻¹ ^ 2) (dPow2 hYxd)) (dPow2 hYyd)
  have h1 := dAdd (dMul hUd hdVyy) (dMul hVd hdUyy)
  have h2 := dCmul (μ⁻¹ ^ 2) (dAdd (dMul hUd hdVxx) (dMul hVd hdUxx))
  have h3 := dMul (dCmul (2 * μ⁻¹ ^ 2) (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) haxd
  have h4 := dMul (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) hayd
  have h5 := dMul hwY hqY
  unfold virasoroSym
  change directional (directions 1) _ p = _
  rw [directional_sub_real (directions 1) (dSub (dAdd (dSub h1 h2) h3) h4) h5,
      directional_sub_real (directions 1) (dAdd (dSub h1 h2) h3) h4,
      directional_add_real (directions 1) (dSub h1 h2) h3,
      directional_sub_real (directions 1) h1 h2,
      directional_add_real (directions 1) (dMul hUd hdVyy) (dMul hVd hdUyy),
      directional_mul_real (directions 1) hUd hdVyy,
      directional_mul_real (directions 1) hVd hdUyy,
      dir_const_mul_cr (directions 1) (μ⁻¹ ^ 2) (dAdd (dMul hUd hdVxx) (dMul hVd hdUxx)),
      directional_add_real (directions 1) (dMul hUd hdVxx) (dMul hVd hdUxx),
      directional_mul_real (directions 1) hUd hdVxx,
      directional_mul_real (directions 1) hVd hdUxx,
      directional_mul_real (directions 1) (dCmul (2 * μ⁻¹ ^ 2) (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) haxd,
      dir_const_mul_cr (directions 1) (2 * μ⁻¹ ^ 2) (dAdd (dMul hUxd hVd) (dMul hUd hVxd)),
      directional_add_real (directions 1) (dMul hUxd hVd) (dMul hUd hVxd),
      directional_mul_real (directions 1) hUxd hVd,
      directional_mul_real (directions 1) hUd hVxd,
      directional_mul_real (directions 1) (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) hayd,
      dir_const_mul_cr (directions 1) 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd)),
      directional_add_real (directions 1) (dMul hUyd hVd) (dMul hUd hVyd),
      directional_mul_real (directions 1) hUyd hVd,
      directional_mul_real (directions 1) hUd hVyd,
      directional_mul_real (directions 1) hwY hqY,
      dir_U_div_two_V3 (directions 1) hUd hVd hVne,
      directional_sub_real (directions 1) (dCmul (μ⁻¹ ^ 2) (dPow2 hYxd)) (dPow2 hYyd),
      dir_const_mul_cr (directions 1) (μ⁻¹ ^ 2) (dPow2 hYxd),
      dir_pow_two_cr (directions 1) hYxd,
      dir_pow_two_cr (directions 1) hYyd]
  unfold dyConformal
  ring

private theorem dx_virasoroIm_expand (μ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 3 U p) (hV : ContDiffAt ℝ 3 V p)
    (ha : ContDiffAt ℝ 2 a p) (hY : ContDiffAt ℝ 2 Y p) (hVne : V p ≠ 0) :
    dxConformal (virasoroIm μ U V a Y) p =
      μ⁻¹ * (2 * (dxConformal U p * dxConformal (dyConformal V) p +
          U p * dxConformal (dxConformal (dyConformal V)) p +
          dxConformal V p * dxConformal (dyConformal U) p +
          V p * dxConformal (dxConformal (dyConformal U)) p) -
        2 * ((dxConformal (dxConformal U) p * V p +
            2 * dxConformal U p * dxConformal V p +
            U p * dxConformal (dxConformal V) p) * dyConformal a p +
          (dxConformal U p * V p + U p * dxConformal V p) * dxConformal (dyConformal a) p) -
        2 * ((dxConformal (dyConformal U) p * V p + dyConformal U p * dxConformal V p +
            dxConformal U p * dyConformal V p + U p * dxConformal (dyConformal V) p) *
            dxConformal a p +
          (dyConformal U p * V p + U p * dyConformal V p) * dxConformal (dxConformal a) p) +
        (((dxConformal U p * V p - 3 * U p * dxConformal V p) / (V p) ^ 4) *
            dxConformal Y p * dyConformal Y p +
          (U p / (V p) ^ 3) * dxConformal (dxConformal Y) p * dyConformal Y p +
          (U p / (V p) ^ 3) * dxConformal Y p * dxConformal (dyConformal Y) p)) := by
  have hU2 : ContDiffAt ℝ 2 U p := hU.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hUd := hU2.differentiableAt (by decide)
  have hVd := hV2.differentiableAt (by decide)
  have hUxd : DifferentiableAt ℝ (dxConformal U) p := dir_diffAt (directions 0) hU2
  have hUyd : DifferentiableAt ℝ (dyConformal U) p := dir_diffAt (directions 1) hU2
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV2
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV2
  have haxd : DifferentiableAt ℝ (dxConformal a) p := dir_diffAt (directions 0) ha
  have hayd : DifferentiableAt ℝ (dyConformal a) p := dir_diffAt (directions 1) ha
  have hYxd : DifferentiableAt ℝ (dxConformal Y) p := dir_diffAt (directions 0) hY
  have hYyd : DifferentiableAt ℝ (dyConformal Y) p := dir_diffAt (directions 1) hY
  have hdUxy : DifferentiableAt ℝ (dxConformal (dyConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 1) hU)).differentiableAt (by decide)
  have hdVxy : DifferentiableAt ℝ (dxConformal (dyConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 1) hV)).differentiableAt (by decide)
  have hwY : DifferentiableAt ℝ (fun q => U q / (V q) ^ 3) p :=
    diffAt_div_cr hUd (dPow3 hVd) (pow_ne_zero 3 hVne)
  have h1 := dCmul 2 (dAdd (dMul hUd hdVxy) (dMul hVd hdUxy))
  have h2 := dMul (dCmul 2 (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) hayd
  have h3 := dMul (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) haxd
  have h4 := dMul (dMul hwY hYxd) hYyd
  unfold virasoroIm
  change directional (directions 0) _ p = _
  rw [dir_const_mul_cr (directions 0) μ⁻¹ (dAdd (dSub (dSub h1 h2) h3) h4),
      directional_add_real (directions 0) (dSub (dSub h1 h2) h3) h4,
      directional_sub_real (directions 0) (dSub h1 h2) h3,
      directional_sub_real (directions 0) h1 h2,
      dir_const_mul_cr (directions 0) 2 (dAdd (dMul hUd hdVxy) (dMul hVd hdUxy)),
      directional_add_real (directions 0) (dMul hUd hdVxy) (dMul hVd hdUxy),
      directional_mul_real (directions 0) hUd hdVxy,
      directional_mul_real (directions 0) hVd hdUxy,
      directional_mul_real (directions 0) (dCmul 2 (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) hayd,
      dir_const_mul_cr (directions 0) 2 (dAdd (dMul hUxd hVd) (dMul hUd hVxd)),
      directional_add_real (directions 0) (dMul hUxd hVd) (dMul hUd hVxd),
      directional_mul_real (directions 0) hUxd hVd,
      directional_mul_real (directions 0) hUd hVxd,
      directional_mul_real (directions 0) (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) haxd,
      dir_const_mul_cr (directions 0) 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd)),
      directional_add_real (directions 0) (dMul hUyd hVd) (dMul hUd hVyd),
      directional_mul_real (directions 0) hUyd hVd,
      directional_mul_real (directions 0) hUd hVyd,
      directional_mul_real (directions 0) (dMul hwY hYxd) hYyd,
      directional_mul_real (directions 0) hwY hYxd,
      dir_U_div_V3 (directions 0) hUd hVd hVne]
  unfold dxConformal
  ring

private theorem dy_virasoroIm_expand (μ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 3 U p) (hV : ContDiffAt ℝ 3 V p)
    (ha : ContDiffAt ℝ 2 a p) (hY : ContDiffAt ℝ 2 Y p) (hVne : V p ≠ 0) :
    dyConformal (virasoroIm μ U V a Y) p =
      μ⁻¹ * (2 * (dyConformal U p * dxConformal (dyConformal V) p +
          U p * dyConformal (dxConformal (dyConformal V)) p +
          dyConformal V p * dxConformal (dyConformal U) p +
          V p * dyConformal (dxConformal (dyConformal U)) p) -
        2 * ((dyConformal (dxConformal U) p * V p + dxConformal U p * dyConformal V p +
            dyConformal U p * dxConformal V p + U p * dyConformal (dxConformal V) p) *
            dyConformal a p +
          (dxConformal U p * V p + U p * dxConformal V p) * dyConformal (dyConformal a) p) -
        2 * ((dyConformal (dyConformal U) p * V p +
            2 * dyConformal U p * dyConformal V p +
            U p * dyConformal (dyConformal V) p) * dxConformal a p +
          (dyConformal U p * V p + U p * dyConformal V p) * dyConformal (dxConformal a) p) +
        (((dyConformal U p * V p - 3 * U p * dyConformal V p) / (V p) ^ 4) *
            dxConformal Y p * dyConformal Y p +
          (U p / (V p) ^ 3) * dyConformal (dxConformal Y) p * dyConformal Y p +
          (U p / (V p) ^ 3) * dxConformal Y p * dyConformal (dyConformal Y) p)) := by
  have hU2 : ContDiffAt ℝ 2 U p := hU.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hUd := hU2.differentiableAt (by decide)
  have hVd := hV2.differentiableAt (by decide)
  have hUxd : DifferentiableAt ℝ (dxConformal U) p := dir_diffAt (directions 0) hU2
  have hUyd : DifferentiableAt ℝ (dyConformal U) p := dir_diffAt (directions 1) hU2
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV2
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV2
  have haxd : DifferentiableAt ℝ (dxConformal a) p := dir_diffAt (directions 0) ha
  have hayd : DifferentiableAt ℝ (dyConformal a) p := dir_diffAt (directions 1) ha
  have hYxd : DifferentiableAt ℝ (dxConformal Y) p := dir_diffAt (directions 0) hY
  have hYyd : DifferentiableAt ℝ (dyConformal Y) p := dir_diffAt (directions 1) hY
  have hdUxy : DifferentiableAt ℝ (dxConformal (dyConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 1) hU)).differentiableAt (by decide)
  have hdVxy : DifferentiableAt ℝ (dxConformal (dyConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 1) hV)).differentiableAt (by decide)
  have hwY : DifferentiableAt ℝ (fun q => U q / (V q) ^ 3) p :=
    diffAt_div_cr hUd (dPow3 hVd) (pow_ne_zero 3 hVne)
  have h1 := dCmul 2 (dAdd (dMul hUd hdVxy) (dMul hVd hdUxy))
  have h2 := dMul (dCmul 2 (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) hayd
  have h3 := dMul (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) haxd
  have h4 := dMul (dMul hwY hYxd) hYyd
  unfold virasoroIm
  change directional (directions 1) _ p = _
  rw [dir_const_mul_cr (directions 1) μ⁻¹ (dAdd (dSub (dSub h1 h2) h3) h4),
      directional_add_real (directions 1) (dSub (dSub h1 h2) h3) h4,
      directional_sub_real (directions 1) (dSub h1 h2) h3,
      directional_sub_real (directions 1) h1 h2,
      dir_const_mul_cr (directions 1) 2 (dAdd (dMul hUd hdVxy) (dMul hVd hdUxy)),
      directional_add_real (directions 1) (dMul hUd hdVxy) (dMul hVd hdUxy),
      directional_mul_real (directions 1) hUd hdVxy,
      directional_mul_real (directions 1) hVd hdUxy,
      directional_mul_real (directions 1) (dCmul 2 (dAdd (dMul hUxd hVd) (dMul hUd hVxd))) hayd,
      dir_const_mul_cr (directions 1) 2 (dAdd (dMul hUxd hVd) (dMul hUd hVxd)),
      directional_add_real (directions 1) (dMul hUxd hVd) (dMul hUd hVxd),
      directional_mul_real (directions 1) hUxd hVd,
      directional_mul_real (directions 1) hUd hVxd,
      directional_mul_real (directions 1) (dCmul 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd))) haxd,
      dir_const_mul_cr (directions 1) 2 (dAdd (dMul hUyd hVd) (dMul hUd hVyd)),
      directional_add_real (directions 1) (dMul hUyd hVd) (dMul hUd hVyd),
      directional_mul_real (directions 1) hUyd hVd,
      directional_mul_real (directions 1) hUd hVyd,
      directional_mul_real (directions 1) (dMul hwY hYxd) hYyd,
      directional_mul_real (directions 1) hwY hYxd,
      dir_U_div_V3 (directions 1) hUd hVd hVne]
  unfold dyConformal
  ring

private theorem dir_UeqV_add_VeqU_expand (v : OrbitPlane) (μ Λ : ℝ)
    {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 3 U p) (hV : ContDiffAt ℝ 3 V p) (ha : ContDiffAt ℝ 1 a p)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0) :
    directional v (fun q => U q * conformalEqV μ Λ U V a Y q +
        V q * conformalEqU μ Λ U V a Y q) p =
      μ⁻¹ ^ 2 * (directional v U p * dxConformal (dxConformal V) p +
          U p * directional v (dxConformal (dxConformal V)) p +
          directional v V p * dxConformal (dxConformal U) p +
          V p * directional v (dxConformal (dxConformal U)) p +
          2 * directional v (dxConformal U) p * dxConformal V p +
          2 * dxConformal U p * directional v (dxConformal V) p) +
        (directional v U p * dyConformal (dyConformal V) p +
          U p * directional v (dyConformal (dyConformal V)) p +
          directional v V p * dyConformal (dyConformal U) p +
          V p * directional v (dyConformal (dyConformal U)) p +
          2 * directional v (dyConformal U) p * dyConformal V p +
          2 * dyConformal U p * directional v (dyConformal V) p) +
        2 * Λ * Real.exp (2 * a p) *
          (2 * directional v a p * U p * V p +
            directional v U p * V p + U p * directional v V p) := by
  have hU2 : ContDiffAt ℝ 2 U p := hU.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hUd := hU2.differentiableAt (by decide)
  have hVd := hV2.differentiableAt (by decide)
  have had := ha.differentiableAt (by decide)
  have hUxd : DifferentiableAt ℝ (dxConformal U) p := dir_diffAt (directions 0) hU2
  have hUyd : DifferentiableAt ℝ (dyConformal U) p := dir_diffAt (directions 1) hU2
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV2
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV2
  have hdUxx : DifferentiableAt ℝ (dxConformal (dxConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 0) hU)).differentiableAt (by decide)
  have hdUyy : DifferentiableAt ℝ (dyConformal (dyConformal U)) p :=
    (dir_contDiffAt (k := 1) (directions 1) (dir_contDiffAt (k := 2) (directions 1) hU)).differentiableAt (by decide)
  have hdVxx : DifferentiableAt ℝ (dxConformal (dxConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 0) (dir_contDiffAt (k := 2) (directions 0) hV)).differentiableAt (by decide)
  have hdVyy : DifferentiableAt ℝ (dyConformal (dyConformal V)) p :=
    (dir_contDiffAt (k := 1) (directions 1) (dir_contDiffAt (k := 2) (directions 1) hV)).differentiableAt (by decide)
  have hUne_ev : ∀ᶠ q in 𝓝 p, U q ≠ 0 := hUd.continuousAt.eventually_ne hUne
  have hVne_ev : ∀ᶠ q in 𝓝 p, V q ≠ 0 := hVd.continuousAt.eventually_ne hVne
  have hev : (fun q => U q * conformalEqV μ Λ U V a Y q +
        V q * conformalEqU μ Λ U V a Y q) =ᶠ[𝓝 p]
      fun q =>
        μ⁻¹ ^ 2 * (U q * dxConformal (dxConformal V) q +
            V q * dxConformal (dxConformal U) q +
            2 * dxConformal U q * dxConformal V q) +
          (U q * dyConformal (dyConformal V) q +
            V q * dyConformal (dyConformal U) q +
            2 * dyConformal U q * dyConformal V q) +
          2 * Λ * Real.exp (2 * a q) * (U q * V q) := by
    filter_upwards [hUne_ev, hVne_ev] with q hUneq hVneq
    rw [conformalEqV_expand μ Λ U V a Y q, conformalEqU_expand μ Λ U V a Y q]
    field_simp [hUneq, hVneq]
    ring
  rw [directional_congr v hev]
  have hexp : DifferentiableAt ℝ (fun q => Real.exp (2 * a q)) p :=
    ((had.hasFDerivAt.const_mul 2).exp).differentiableAt
  have hAx := dAdd (dAdd (dMul hUd hdVxx) (dMul hVd hdUxx)) (dMul (dCmul 2 hUxd) hVxd)
  have hAy := dAdd (dAdd (dMul hUd hdVyy) (dMul hVd hdUyy)) (dMul (dCmul 2 hUyd) hVyd)
  have hAz := dMul (dCmul (2 * Λ) hexp) (dMul hUd hVd)
  rw [directional_add_real v (dAdd (dCmul (μ⁻¹ ^ 2) hAx) hAy) hAz,
      directional_add_real v (dCmul (μ⁻¹ ^ 2) hAx) hAy,
      dir_const_mul_cr v (μ⁻¹ ^ 2) hAx,
      directional_add_real v (dAdd (dMul hUd hdVxx) (dMul hVd hdUxx)) (dMul (dCmul 2 hUxd) hVxd),
      directional_add_real v (dMul hUd hdVxx) (dMul hVd hdUxx),
      directional_mul_real v hUd hdVxx,
      directional_mul_real v hVd hdUxx,
      directional_mul_real v (dCmul 2 hUxd) hVxd,
      dir_const_mul_cr v 2 hUxd,
      directional_add_real v (dAdd (dMul hUd hdVyy) (dMul hVd hdUyy)) (dMul (dCmul 2 hUyd) hVyd),
      directional_add_real v (dMul hUd hdVyy) (dMul hVd hdUyy),
      directional_mul_real v hUd hdVyy,
      directional_mul_real v hVd hdUyy,
      directional_mul_real v (dCmul 2 hUyd) hVyd,
      dir_const_mul_cr v 2 hUyd,
      directional_mul_real v (dCmul (2 * Λ) hexp) (dMul hUd hVd),
      dir_const_mul_cr v (2 * Λ) hexp,
      dir_exp_two_cr v had,
      directional_mul_real v hUd hVd]
  ring

/-- First universal contracted-Bianchi / Noether Cauchy–Riemann identity for the weighted
Virasoro differential `(W_sym, W_im)`:
`μ⁻¹ ∂_x W_sym - ∂_y W_im = μ⁻¹ [-∂_x(U eq_V + V eq_U) + 2 (U V)_x eq_a + 2 a_x (U eq_V + V eq_U) + 2 U_x eq_V + 2 V_x eq_U - Y_x eq_Y]`. -/
public theorem virasoro_cauchy_riemann_first_noether
    (μ Λ : ℝ) {Ω : Set OrbitPlane} (hO : IsOpen Ω)
    {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ Ω)
    (hU : ContDiffOn ℝ 3 U Ω) (hV : ContDiffOn ℝ 3 V Ω)
    (ha : ContDiffAt ℝ 2 a p) (hY : ContDiffAt ℝ 2 Y p)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0) (hμ : μ ≠ 0) :
    μ⁻¹ * dxConformal (virasoroSym μ U V a Y) p -
        dyConformal (virasoroIm μ U V a Y) p =
      μ⁻¹ * (-dxConformal (fun q => U q * conformalEqV μ Λ U V a Y q +
          V q * conformalEqU μ Λ U V a Y q) p +
        2 * (dxConformal U p * V p + U p * dxConformal V p) * conformalEqA μ U V a Y p +
        2 * dxConformal a p *
          (U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p) +
        2 * dxConformal U p * conformalEqV μ Λ U V a Y p +
        2 * dxConformal V p * conformalEqU μ Λ U V a Y p -
        dxConformal Y p * conformalEqY μ U V Y p) := by
  have hU3 : ContDiffAt ℝ 3 U p := hU.contDiffAt (hO.mem_nhds hp)
  have hV3 : ContDiffAt ℝ 3 V p := hV.contDiffAt (hO.mem_nhds hp)
  have hU2 : ContDiffAt ℝ 2 U p := hU3.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV3.of_le (by norm_num)
  rw [dx_virasoroSym_expand μ hU3 hV3 ha hY hVne,
      dy_virasoroIm_expand μ hU3 hV3 ha hY hVne]
  have hx_eq : dxConformal (fun q => U q * conformalEqV μ Λ U V a Y q +
        V q * conformalEqU μ Λ U V a Y q) p =
      directional (directions 0) (fun q => U q * conformalEqV μ Λ U V a Y q +
        V q * conformalEqU μ Λ U V a Y q) p := rfl
  rw [hx_eq, dir_UeqV_add_VeqU_expand (directions 0) μ Λ hU3 hV3 (ha.of_le (by norm_num)) hUne hVne,
      conformalEqV_expand μ Λ U V a Y p,
      conformalEqU_expand μ Λ U V a Y p,
      conformalEqY_expand μ hU2 hV2 hY hVne]
  unfold conformalEqA conformalLaplacian conformalDot
  have hcU2 : dyConformal (dxConformal U) p = dxConformal (dyConformal U) p := (dx_dy_comm hU2).symm
  have hcV2 : dyConformal (dxConformal V) p = dxConformal (dyConformal V) p := (dx_dy_comm hV2).symm
  have hca2 : dyConformal (dxConformal a) p = dxConformal (dyConformal a) p := (dx_dy_comm ha).symm
  have hcY2 : dyConformal (dxConformal Y) p = dxConformal (dyConformal Y) p := (dx_dy_comm hY).symm
  have hcU3 : dyConformal (dxConformal (dyConformal U)) p =
      dxConformal (dyConformal (dyConformal U)) p :=
    (dir_comm3_outer hU3 (directions 0) (directions 1) (directions 1)).symm
  have hcV3 : dyConformal (dxConformal (dyConformal V)) p =
      dxConformal (dyConformal (dyConformal V)) p :=
    (dir_comm3_outer hV3 (directions 0) (directions 1) (directions 1)).symm
  change _ = _
  simp only [show directional (directions 0) = dxConformal from rfl]
  rw [hcU2, hcV2, hca2, hcY2, hcU3, hcV3]
  field_simp [hUne, hVne, hμ]
  ring

/-- Second universal contracted-Bianchi / Noether Cauchy–Riemann identity for the weighted
Virasoro differential `(W_sym, W_im)`:
`∂_y W_sym + μ⁻¹ ∂_x W_im = ∂_y(U eq_V + V eq_U) - 2 (U V)_y eq_a - 2 a_y (U eq_V + V eq_U) - 2 U_y eq_V - 2 V_y eq_U + Y_y eq_Y`. -/
public theorem virasoro_cauchy_riemann_second_noether
    (μ Λ : ℝ) {Ω : Set OrbitPlane} (hO : IsOpen Ω)
    {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ Ω)
    (hU : ContDiffOn ℝ 3 U Ω) (hV : ContDiffOn ℝ 3 V Ω)
    (ha : ContDiffAt ℝ 2 a p) (hY : ContDiffAt ℝ 2 Y p)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0) (hμ : μ ≠ 0) :
    dyConformal (virasoroSym μ U V a Y) p +
        μ⁻¹ * dxConformal (virasoroIm μ U V a Y) p =
      dyConformal (fun q => U q * conformalEqV μ Λ U V a Y q +
          V q * conformalEqU μ Λ U V a Y q) p -
        2 * (dyConformal U p * V p + U p * dyConformal V p) * conformalEqA μ U V a Y p -
        2 * dyConformal a p *
          (U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p) -
        2 * dyConformal U p * conformalEqV μ Λ U V a Y p -
        2 * dyConformal V p * conformalEqU μ Λ U V a Y p +
        dyConformal Y p * conformalEqY μ U V Y p := by
  have hU3 : ContDiffAt ℝ 3 U p := hU.contDiffAt (hO.mem_nhds hp)
  have hV3 : ContDiffAt ℝ 3 V p := hV.contDiffAt (hO.mem_nhds hp)
  have hU2 : ContDiffAt ℝ 2 U p := hU3.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV3.of_le (by norm_num)
  rw [dy_virasoroSym_expand μ hU3 hV3 ha hY hVne,
      dx_virasoroIm_expand μ hU3 hV3 ha hY hVne]
  have hy_eq : dyConformal (fun q => U q * conformalEqV μ Λ U V a Y q +
        V q * conformalEqU μ Λ U V a Y q) p =
      directional (directions 1) (fun q => U q * conformalEqV μ Λ U V a Y q +
        V q * conformalEqU μ Λ U V a Y q) p := rfl
  rw [hy_eq, dir_UeqV_add_VeqU_expand (directions 1) μ Λ hU3 hV3 (ha.of_le (by norm_num)) hUne hVne,
      conformalEqV_expand μ Λ U V a Y p,
      conformalEqU_expand μ Λ U V a Y p,
      conformalEqY_expand μ hU2 hV2 hY hVne]
  unfold conformalEqA conformalLaplacian conformalDot
  have hcU2 : dyConformal (dxConformal U) p = dxConformal (dyConformal U) p := (dx_dy_comm hU2).symm
  have hcV2 : dyConformal (dxConformal V) p = dxConformal (dyConformal V) p := (dx_dy_comm hV2).symm
  have hca2 : dyConformal (dxConformal a) p = dxConformal (dyConformal a) p := (dx_dy_comm ha).symm
  have hcY2 : dyConformal (dxConformal Y) p = dxConformal (dyConformal Y) p := (dx_dy_comm hY).symm
  have hcU3 : dxConformal (dxConformal (dyConformal U)) p =
      dyConformal (dxConformal (dxConformal U)) p := by
    unfold dxConformal dyConformal
    rw [dir_comm3_inner hO hU hp (directions 0) (directions 0) (directions 1),
        dir_comm3_outer hU3 (directions 0) (directions 1) (directions 0)]
  have hcV3 : dxConformal (dxConformal (dyConformal V)) p =
      dyConformal (dxConformal (dxConformal V)) p := by
    unfold dxConformal dyConformal
    rw [dir_comm3_inner hO hV hp (directions 0) (directions 0) (directions 1),
        dir_comm3_outer hV3 (directions 0) (directions 1) (directions 0)]
  simp only [show directional (directions 1) = dyConformal from rfl]
  rw [hcU2, hcV2, hca2, hcY2, hcU3, hcV3]
  field_simp [hUne, hVne, hμ]
  ring

/-- Every `C³` solution `(U, V, a, Y)` of the 4 scalar elliptic conformal Einstein–de Sitter
PDEs `(eq_V = 0, eq_U = 0, eq_Y = 0, eq_a = 0)` on an open region `Ω` with `U ≠ 0, V ≠ 0`
automatically satisfies exact Cauchy–Riemann holomorphicity for the weighted Virasoro
quadratic differential `(W_re, W_im)`:
`μ⁻¹ ∂_x W_re - ∂_y W_im = 0` and `∂_y W_re + μ⁻¹ ∂_x W_im = 0`. -/
public theorem virasoro_holomorphic_of_conformalEinstein
    (μ Λ : ℝ) {Ω : Set OrbitPlane} (hO : IsOpen Ω)
    {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ Ω)
    (hU : ContDiffOn ℝ 3 U Ω) (hV : ContDiffOn ℝ 3 V Ω)
    (ha : ContDiffOn ℝ 2 a Ω) (hY : ContDiffOn ℝ 2 Y Ω)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0) (hμ : μ ≠ 0)
    (heqV : ∀ q ∈ Ω, conformalEqV μ Λ U V a Y q = 0)
    (heqU : ∀ q ∈ Ω, conformalEqU μ Λ U V a Y q = 0)
    (heqY : conformalEqY μ U V Y p = 0)
    (heqA : conformalEqA μ U V a Y p = 0) :
    μ⁻¹ * dxConformal (virasoroRe μ Λ U V a Y) p -
        dyConformal (virasoroIm μ U V a Y) p = 0 ∧
      dyConformal (virasoroRe μ Λ U V a Y) p +
        μ⁻¹ * dxConformal (virasoroIm μ U V a Y) p = 0 := by
  have hsum0 : (fun q => U q * conformalEqV μ Λ U V a Y q +
      V q * conformalEqU μ Λ U V a Y q) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hO.mem_nhds hp] with q hq
    simp [heqV q hq, heqU q hq]
  have hWre_ev : virasoroRe μ Λ U V a Y =ᶠ[𝓝 p] virasoroSym μ U V a Y := by
    filter_upwards [hO.mem_nhds hp] with q hq
    simp [virasoroRe, heqV q hq, heqU q hq]
  have hdx0 : dxConformal (fun q => U q * conformalEqV μ Λ U V a Y q +
      V q * conformalEqU μ Λ U V a Y q) p = 0 :=
    (directional_congr (directions 0) hsum0).trans (directional_const (0 : ℝ))
  have hdy0 : dyConformal (fun q => U q * conformalEqV μ Λ U V a Y q +
      V q * conformalEqU μ Λ U V a Y q) p = 0 :=
    (directional_congr (directions 1) hsum0).trans (directional_const (0 : ℝ))
  have hdxW : dxConformal (virasoroRe μ Λ U V a Y) p = dxConformal (virasoroSym μ U V a Y) p :=
    directional_congr (directions 0) hWre_ev
  have hdyW : dyConformal (virasoroRe μ Λ U V a Y) p = dyConformal (virasoroSym μ U V a Y) p :=
    directional_congr (directions 1) hWre_ev
  have ha2 := ha.contDiffAt (hO.mem_nhds hp)
  have hY2 := hY.contDiffAt (hO.mem_nhds hp)
  refine ⟨?_, ?_⟩
  · rw [hdxW, virasoro_cauchy_riemann_first_noether μ Λ hO hp hU hV ha2 hY2 hUne hVne hμ,
        hdx0, heqV p hp, heqU p hp, heqY, heqA]
    ring
  · rw [hdyW, virasoro_cauchy_riemann_second_noether μ Λ hO hp hU hV ha2 hY2 hUne hVne hμ,
        hdy0, heqV p hp, heqU p hp, heqY, heqA]
    ring

/-- Horizon boundary evaluation (`U = 0, U_y = 0, U_{xx} = 0, U_{yy} = 0, V_x = 0, a_x = 0, Y_x = 0`)
under `ℤ₂`-evenness across `x ∈ {0, π}`:
1. `W_sym` vanishes identically on the horizon rod;
2. `W_im = 2 μ⁻¹ V (U_{xy} - U_x a_y)`, so `W_im = 0` with `V ≠ 0, U_x ≠ 0` forces
   `U_{xy} / U_x = a_y` (`∂_y(a_U - a) = 0`, constancy of horizon surface gravity `κ` —
   the Zeroth Law of black hole mechanics). -/
public theorem virasoro_horizon_zeroth_law
    (μ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU0 : U p = 0) (hUy : dyConformal U p = 0)
    (hUxx : dxConformal (dxConformal U) p = 0) (hUyy : dyConformal (dyConformal U) p = 0)
    (hVx : dxConformal V p = 0) (hax : dxConformal a p = 0) (hYx : dxConformal Y p = 0) :
    virasoroSym μ U V a Y p = 0 ∧
      virasoroIm μ U V a Y p =
        2 * μ⁻¹ * V p * (dxConformal (dyConformal U) p - dxConformal U p * dyConformal a p) := by
  unfold virasoroSym virasoroIm
  rw [hU0, hUy, hUxx, hUyy, hVx, hax, hYx]
  constructor <;> ring

/-! ### 3. Exact 1-Jet Self-Dual Weyl Decomposition, Chiral Petrov Reaction, and Quartic Separation -/

/-- Real part `Re E_W = Λ / 3 + ⟨p, q⟩ + (1 / 4) |j|²` of the self-dual Weyl double-projection
scalar `E_W` in an orthonormal frame `(e₁, e₂)` of `h₂`. -/
@[expose] public def weylDoubleProjRe (Λ p₁ p₂ q₁ q₂ j₁ j₂ : ℝ) : ℝ :=
  Λ / 3 + (p₁ * q₁ + p₂ * q₂) + ((j₁ ^ 2 + j₂ ^ 2) / 4)

/-- Imaginary part `Im E_W = (1 / 2) ⟨q - p, j⟩` of the self-dual Weyl double-projection
scalar `E_W` in an orthonormal frame `(e₁, e₂)` of `h₂`. -/
@[expose] public def weylDoubleProjIm (p₁ p₂ q₁ q₂ j₁ j₂ : ℝ) : ℝ :=
  ((q₁ - p₁) * j₁ + (q₂ - p₂) * j₂) / 2

/-- Positive cosmological area-gradient weight `W_L = Λ + (3 / 4) |p + q|²` (`L = p + q = d ln ρ`). -/
@[expose] public def weylWeightWL (Λ p₁ p₂ q₁ q₂ : ℝ) : ℝ :=
  Λ + (3 / 4) * ((p₁ + q₁) ^ 2 + (p₂ + q₂) ^ 2)

/-- Exact complex 1-jet identity `⟨α, α⟩_ℂ = (4 / 3) W_L - 4 conj(E_W)` for
`α = (q - p) + i j` (`Re ⟨α, α⟩_ℂ = |q - p|² - |j|² = (4 / 3) W_L - 4 Re E_W`,
`Im ⟨α, α⟩_ℂ = 2 ⟨q - p, j⟩ = 4 Im E_W`). -/
public theorem chiral_alpha_quadratic_eq_four_thirds_WL_sub_four_conj_EW
    (Λ p₁ p₂ q₁ q₂ j₁ j₂ : ℝ) :
    ((q₁ - p₁) ^ 2 - j₁ ^ 2 + ((q₂ - p₂) ^ 2 - j₂ ^ 2) =
        (4 / 3) * weylWeightWL Λ p₁ p₂ q₁ q₂ - 4 * weylDoubleProjRe Λ p₁ p₂ q₁ q₂ j₁ j₂) ∧
      (2 * ((q₁ - p₁) * j₁ + (q₂ - p₂) * j₂) =
        4 * weylDoubleProjIm p₁ p₂ q₁ q₂ j₁ j₂) := by
  unfold weylWeightWL weylDoubleProjRe weylDoubleProjIm
  constructor <;> ring

/-- Static (`j = 0`) upper bound `Re E_W ≤ (1 / 3) W_L`. -/
public theorem weylDoubleProjRe_le_third_WL_of_static
    (Λ p₁ p₂ q₁ q₂ : ℝ) :
    weylDoubleProjRe Λ p₁ p₂ q₁ q₂ 0 0 ≤ (1 / 3) * weylWeightWL Λ p₁ p₂ q₁ q₂ := by
  have h := (chiral_alpha_quadratic_eq_four_thirds_WL_sub_four_conj_EW Λ p₁ p₂ q₁ q₂ 0 0).1
  have hnn : 0 ≤ (q₁ - p₁) ^ 2 + (q₂ - p₂) ^ 2 := by positivity
  linarith

/-- Polar axis boundary evaluation (`V = 0, V_x = 0, V_{xx} = 0, V_{yy} = 0, U_y = 0, a_y = 0`)
with smooth twist decay `(U / (2 V³)) (μ⁻² Y_x² - Y_y²) = 0` and `(U / V³) Y_x Y_y = 0`:
1. `W_sym` vanishes identically on the polar axis rod;
2. `W_im = 2 μ⁻¹ U (V_{xy} - V_y a_x)`, so `W_im = 0` with `U ≠ 0, V_y ≠ 0` forces
   `V_{xy} / V_y = a_x` (`∂_x(a_V - a) = 0`, constancy of conical axis slope ratio). -/
public theorem virasoro_axis_conical_constancy
    (μ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hV0 : V p = 0) (hVx : dxConformal V p = 0)
    (hVxx : dxConformal (dxConformal V) p = 0) (hVyy : dyConformal (dyConformal V) p = 0)
    (hUy : dyConformal U p = 0) (hay : dyConformal a p = 0)
    (hYre : (U p / (2 * (V p) ^ 3)) * (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 - (dyConformal Y p) ^ 2) = 0)
    (hYim : (U p / (V p) ^ 3) * dxConformal Y p * dyConformal Y p = 0) :
    virasoroSym μ U V a Y p = 0 ∧
      virasoroIm μ U V a Y p =
        2 * μ⁻¹ * U p * (dxConformal (dyConformal V) p - dyConformal V p * dxConformal a p) := by
  unfold virasoroSym virasoroIm
  rw [hYre, hYim, hV0, hVx, hVxx, hVyy, hUy, hay]
  constructor <;> ring

/-- Reduced master Petrov-ratio reaction cancellation: substituting the exact chiral
factorization `⟨Ω_W, Ω_W⟩_ℂ = Q_ℂ ((4 / 3) W_L - 4 conj(E_W))` into the master Petrov
reaction bracket `2 conj(E_W) + (6 Q_ℂ - 2 / 3) W_L` cancels `(2 / 3) W_L` identically,
collapsing `Q_ℂ (2 conj(E_W) + (6 Q_ℂ - 2 / 3) W_L)` to `6 Q_ℂ² W_L - (1 / 2) ⟨Ω_W, Ω_W⟩_ℂ`. -/
public theorem chiral_omega_quadratic_and_master_reaction
    (Qr Qi WL EWr EWi omSqRe omSqIm : ℝ)
    (hOmRe : omSqRe = Qr * ((4 / 3) * WL - 4 * EWr) - Qi * (4 * EWi))
    (hOmIm : omSqIm = Qi * ((4 / 3) * WL - 4 * EWr) + Qr * (4 * EWi)) :
    (Qr * (2 * EWr + (6 * Qr - 2 / 3) * WL) - Qi * (-2 * EWi + 6 * Qi * WL) =
        6 * (Qr ^ 2 - Qi ^ 2) * WL - omSqRe / 2) ∧
      (Qr * (-2 * EWi + 6 * Qi * WL) + Qi * (2 * EWr + (6 * Qr - 2 / 3) * WL) =
        12 * Qr * Qi * WL - omSqIm / 2) := by
  rw [hOmRe, hOmIm]
  constructor <;> ring

/-- Exact cancellation of orbit Gaussian curvature `K_{h₂} = -e^{-2a} Δ_μ a` in the
torus-smooth `N = 2` conformal Weyl invariant `Υ = a + (1 / 3) ln|E_W|`:
whenever `K_{h₂} - (1 / 3) e^{-2a} Δ_μ(ln|E_W|) = (Q_r - 1) W_L` and `Δ_μ a = -e^{2a} K_{h₂}`,
we have `Δ_μ a + (1 / 3) Δ_μ(ln|E_W|) = (1 - Q_r) e^{2a} W_L`. -/
public theorem torus_conformal_upsilon_laplacian
    (lapA lapLogEW e2a K Qr WL : ℝ)
    (hGauss : lapA = -e2a * K)
    (hBianchiGB : K * e2a - (1 / 3) * lapLogEW = (Qr - 1) * e2a * WL) :
    lapA + (1 / 3) * lapLogEW = (1 - Qr) * e2a * WL := by
  linarith

/-- Exact twist-1-form divergence law (`j = V⁻² dY`):
`div_μ(V⁻² ∇Y) - (V / U) eq_Y = ⟨∇V / V - ∇U / U, V⁻² ∇Y⟩_μ` (`= 2 e^{2a} Im E_W = -2 e^{2a} Im E`).
In particular, whenever `eq_Y = 0`, `2 e^{2a} Im E` is an exact flat divergence `-div_μ(V⁻² ∇Y)`. -/
public theorem conformal_twist_div_eq_imWeyl
    (μ : ℝ) {U V Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 2 U p) (hV : ContDiffAt ℝ 2 V p) (hY : ContDiffAt ℝ 2 Y p)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0) :
    conformalDiv μ (fun q => 1 / (V q) ^ 2) Y p -
        (V p / U p) * conformalEqY μ U V Y p =
      (conformalDot μ V Y p / (V p) ^ 3 - conformalDot μ U Y p / (U p * (V p) ^ 2)) := by
  have hVd := hV.differentiableAt (by decide)
  have hYxd : DifferentiableAt ℝ (dxConformal Y) p := dir_diffAt (directions 0) hY
  have hYyd : DifferentiableAt ℝ (dyConformal Y) p := dir_diffAt (directions 1) hY
  have hV2ne : (V p) ^ 2 ≠ 0 := pow_ne_zero 2 hVne
  have hwd : DifferentiableAt ℝ (fun q => 1 / (V q) ^ 2) p :=
    diffAt_div_cr (differentiableAt_const 1) (dPow2 hVd) hV2ne
  rw [conformalEqY_expand μ hU hV hY hVne]
  unfold conformalDiv conformalDot
  change μ⁻¹ ^ 2 * directional (directions 0) (fun q => (1 / (V q) ^ 2) * dxConformal Y q) p +
      directional (directions 1) (fun q => (1 / (V q) ^ 2) * dyConformal Y q) p - _ = _
  rw [directional_mul_real (directions 0) hwd hYxd,
      directional_mul_real (directions 1) hwd hYyd,
      dir_div_cr (directions 0) (differentiableAt_const 1) (dPow2 hVd) hV2ne,
      dir_div_cr (directions 1) (differentiableAt_const 1) (dPow2 hVd) hV2ne,
      directional_const,
      directional_const,
      dir_pow_two_cr (directions 0) hVd,
      dir_pow_two_cr (directions 1) hVd]
  unfold dxConformal dyConformal
  field_simp [hUne, hVne]
  ring

private theorem dir_log_cr (v : OrbitPlane) {V : OrbitPlane → ℝ} {p : OrbitPlane}
    (hVd : DifferentiableAt ℝ V p) (hVne : V p ≠ 0) :
    directional v (fun q => Real.log (V q)) p = directional v V p / V p := by
  have hl : HasFDerivAt (fun q => Real.log (V q)) ((V p)⁻¹ • fderiv ℝ V p) p :=
    (Real.hasDerivAt_log hVne).comp_hasFDerivAt p hVd.hasFDerivAt
  unfold directional
  rw [hl.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  field_simp [hVne]

/-- Exact `U`-free hyperbolic Routhian PDE combination (`k = a + ln V`, `u_E = 2 ln V`):
`2 Δ_μ k + 2 Λ e^{2 k - u_E} + (1 / 2) (|∇u_E|_μ² + e^{-2 u_E} |∇Y|_μ²) = 2 eq_a + (2 / V) eq_V`.
Adding `2 eq_a` and `(2 / V) eq_V` cancels `⟨∇U, ∇V⟩_μ / (U V)` identically, yielding a
self-contained convex elliptic equation on `ℝ_k × ℍ²` independent of `U`. -/
public theorem conformal_routhian_u_free_pde
    (μ Λ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hV : ContDiffAt ℝ 2 V p) (ha : ContDiffAt ℝ 2 a p)
    (hUne : U p ≠ 0) (hVpos : 0 < V p) :
    let k : OrbitPlane → ℝ := fun q => a q + Real.log (V q)
    let uE : OrbitPlane → ℝ := fun q => 2 * Real.log (V q)
    2 * conformalLaplacian μ k p +
        2 * Λ * Real.exp (2 * k p - uE p) +
        (1 / 2) * (conformalDot μ uE uE p +
          Real.exp (-(2 * uE p)) * conformalDot μ Y Y p) =
      2 * conformalEqA μ U V a Y p + (2 / V p) * conformalEqV μ Λ U V a Y p := by
  dsimp only
  have hVne : V p ≠ 0 := hVpos.ne'
  have hVd : DifferentiableAt ℝ V p := hV.differentiableAt (by decide)
  have had : DifferentiableAt ℝ a p := ha.differentiableAt (by decide)
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV
  have haxd : DifferentiableAt ℝ (dxConformal a) p := dir_diffAt (directions 0) ha
  have hayd : DifferentiableAt ℝ (dyConformal a) p := dir_diffAt (directions 1) ha
  have hVne_ev : ∀ᶠ q in 𝓝 p, V q ≠ 0 := hVd.continuousAt.eventually_ne hVne
  have hlogd : DifferentiableAt ℝ (fun q => Real.log (V q)) p :=
    ((Real.hasDerivAt_log hVne).comp_hasFDerivAt p hVd.hasFDerivAt).differentiableAt
  have hkx_ev : dxConformal (fun q => a q + Real.log (V q)) =ᶠ[𝓝 p]
      fun q => dxConformal a q + dxConformal V q / V q := by
    filter_upwards [ha.eventually (by norm_num), hV.eventually (by norm_num), hVne_ev]
      with q haq hVq hVneq
    have hadq := haq.differentiableAt (by decide)
    have hVdq := hVq.differentiableAt (by decide)
    have hldq : DifferentiableAt ℝ (fun r => Real.log (V r)) q :=
      ((Real.hasDerivAt_log hVneq).comp_hasFDerivAt q hVdq.hasFDerivAt).differentiableAt
    unfold dxConformal
    rw [directional_add_real (directions 0) hadq hldq, dir_log_cr (directions 0) hVdq hVneq]
  have hky_ev : dyConformal (fun q => a q + Real.log (V q)) =ᶠ[𝓝 p]
      fun q => dyConformal a q + dyConformal V q / V q := by
    filter_upwards [ha.eventually (by norm_num), hV.eventually (by norm_num), hVne_ev]
      with q haq hVq hVneq
    have hadq := haq.differentiableAt (by decide)
    have hVdq := hVq.differentiableAt (by decide)
    have hldq : DifferentiableAt ℝ (fun r => Real.log (V r)) q :=
      ((Real.hasDerivAt_log hVneq).comp_hasFDerivAt q hVdq.hasFDerivAt).differentiableAt
    unfold dyConformal
    rw [directional_add_real (directions 1) hadq hldq, dir_log_cr (directions 1) hVdq hVneq]
  have hux : dxConformal (fun q => 2 * Real.log (V q)) p = 2 * (dxConformal V p / V p) := by
    unfold dxConformal
    rw [dir_const_mul_cr (directions 0) 2 hlogd, dir_log_cr (directions 0) hVd hVne]
  have huy : dyConformal (fun q => 2 * Real.log (V q)) p = 2 * (dyConformal V p / V p) := by
    unfold dyConformal
    rw [dir_const_mul_cr (directions 1) 2 hlogd, dir_log_cr (directions 1) hVd hVne]
  have hexp_k : Real.exp (2 * (a p + Real.log (V p)) - 2 * Real.log (V p)) = Real.exp (2 * a p) := by
    congr 1; ring
  have hexp_u : Real.exp (-(2 * (2 * Real.log (V p)))) = 1 / (V p) ^ 4 := by
    have h4 : -(2 * (2 * Real.log (V p))) = -(4 * Real.log (V p)) := by ring
    rw [h4, Real.exp_neg, show (4 : ℝ) * Real.log (V p) = Real.log ((V p) ^ 4) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hVpos 4), one_div]
  rw [hexp_k, hexp_u]
  unfold conformalEqA conformalEqV conformalLaplacian conformalDot
  unfold dxConformal at hkx_ev hux hVxd haxd ⊢
  unfold dyConformal at hky_ev huy hVyd hayd ⊢
  rw [hux, huy,
      directional_congr (directions 0) hkx_ev,
      directional_congr (directions 1) hky_ev,
      directional_add_real (directions 0) haxd (diffAt_div_cr hVxd hVd hVne),
      directional_add_real (directions 1) hayd (diffAt_div_cr hVyd hVd hVne),
      dir_div_cr (directions 0) hVxd hVd hVne,
      dir_div_cr (directions 1) hVyd hVd hVne]
  field_simp [hUne, hVne]
  ring

/-- Piece 1 Petrov Type-D quartic separation identity: whenever
`(r̃² + ỹ²) (|∇r̃|² - |∇ỹ|²) = P₀(r̃) + Q₀(ỹ)` holds, the radial and polar separation
residuals `F - P₀(r̃)` and `G + Q₀(ỹ)` (`F = (r̃² + ỹ²) |∇r̃|²`, `G = (r̃² + ỹ²) |∇ỹ|²`)
coincide identically. -/
public theorem typeD_quartic_separation_residual_eq
    (rTilde yTilde gradRSq gradYSq P0 Q0 : ℝ)
    (hDiff : (rTilde ^ 2 + yTilde ^ 2) * (gradRSq - gradYSq) = P0 + Q0) :
    (rTilde ^ 2 + yTilde ^ 2) * gradRSq - P0 =
      (rTilde ^ 2 + yTilde ^ 2) * gradYSq + Q0 := by
  linarith

end
end TruthMines.Core.Geometry.Lorentzian.Ernst

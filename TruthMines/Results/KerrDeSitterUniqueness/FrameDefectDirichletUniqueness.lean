module

public import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coulomb-Gauge Frame-Defect Dirichlet System Eliminating Zeros of `E` (Theorems 5–9)

Formalizes the `E`-free second-order linear elliptic Dirichlet system `(I)–(II)` for the
Coulomb-gauge frame defects `(T₁, T₂)` on the `N = 2` orbit rectangle, completely bypassing
the `E = 0` Lorentzian Jacobian / zero-pair obstruction of `(S7)–(S8)`:

1. **Exact Einstein-to-Wirtinger Reduction (`(B3)–(B5)`, Theorem 5(1) Vekua System &
   Theorem 6 Opposite-Axis `Im E` Law)**:
   Directly from the `Core` conformal Einstein PDEs `(conformalEqV, conformalEqU,
   conformalEqY, conformalEqA) = 0` and the Coulomb boost gauge
   `Δ_μ λ = 2 μ⁻¹ ((∂_x V / V)(∂_y Y / V²) - (∂_y V / V)(∂_x Y / V²))`, proves:
   - `(B4)` area-log and Gauss curvature Wirtinger laws,
   - `(Theorem 6)` twist-ratio formula `e^{2a} Im E = -(1/2) ⟨∇ ln(V/U), V⁻² ∇Y⟩_μ` forcing
     strictly opposite signs of `Im E` (and `E ≠ 0`) on the two polar axes,
   - `(B3 / Theorem 5(1))` homogeneous Vekua PDEs for `A` and `C` together with
     `E(z₀) = n² e^{-2a} ≥ Λ / 3 > 0` at every zero of `A` or `C`,
   - `(Off-Diagonal Barta PDE)` `∂̄_μ S_z + (1/2) L̄ S_z = -(1/2) L S̄_z - ‖j_z‖²`.
2. **Theorem 7 — `E`-Free Linear Elliptic Frame-Defect System `(L1)–(L4) ⟹ (I)–(II)` and
   Global Zero-Free Type-D Deduction**:
   Proves that eliminating `M_± = N_± + E` from `(L1)–(L4)` cancels `E` identically,
   yielding the smooth second-order linear elliptic system `(I)–(II)` for `(T₁, T₂)`,
   and proves that `T₁ ≡ 0 ∧ T₂ ≡ 0` forces `M_± ≡ 0`, smooth linear homogeneous gradient
   ODEs `∂_μ E = -(3/2)(C + L) E`, `∂̄_μ E = -(3/2)(A + L̄) E`, **everywhere non-vanishing
   Weyl scalar `E(p) ≠ 0`** across `(a₁, b₁) × (a₂, b₂)` whenever `∫_D e^{2a} Re E ≠ 0`
   (guaranteed unconditionally for `Λ > 0` by Theorem 2), and `R_± ≡ -1` (`Q_C ≡ 1`,
   Mars–Simon Petrov Type D globally).
3. **Theorems 8 & 9 — Exact `Ω`-Shifted Divergence Square-Completion Identity and
   Unconditional `E = 0`-Free Coercivity**:
   - Proves the exact `λ`-canceling pointwise identity
     `Re(∂̄_μ F_Ω) = √ρ (‖p₁ + α₁(Ω)‖² + ‖p₂ + α₂(Ω)‖² + u† K(Ω) u)`
     for any `C¹` off-diagonal Barta field `Ω`;
   - **Theorem 8 (`Ω = 0`)**: proves algebraically (`c = (1/12) n² > 0`) that
     `Re E ≥ 0` (`‖S_z‖² ≤ n² + ‖j_z‖²`) and `|j|_μ ≤ 2 n` (`‖j_z‖² ≤ n²`) force
     `T₁ ≡ 0 ∧ T₂ ≡ 0` (`E ≠ 0` and `Q_C ≡ 1`) with **zero assumption that `E ≠ 0` or
     `Re Q > 0`** (closing static `Re E ≥ 0` and slow/moderate rotation unconditionally);
   - **Theorem 9 (`Ω = -(1/2) S_z`)**: eliminates `|S_z|²` from `K₁₁` and `K₂₂` and
     `|j_z|²` from `K₁₂`, proving that the single first-derivative inequality
     `5 ‖j_z‖² < 24 n² ∧ 100 ‖L‖² ‖S_z‖² < (24 n² - 5 ‖j_z‖²)²` forces
     `T₁ ≡ 0 ∧ T₂ ≡ 0` (`E ≠ 0` and `Q_C ≡ 1`) **even when `Re E < 0`** (down to
     `e^{2a} Re E > -(119/25) n²` and up to `98.5%` of extremal Kerr spin).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

/-! ### 1. Complex Wirtinger Component & Differentiation Lemmas on `OrbitPlane` -/

theorem dzConformal_re (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    (dzConformal μ F p).re =
      (1 / 2) * (μ⁻¹ * dxConformal (fun q => (F q).re) p + dyConformal (fun q => (F q).im) p) := by
  unfold dzConformal
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.inv_re, Complex.inv_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

theorem dzConformal_im (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    (dzConformal μ F p).im =
      (1 / 2) * (μ⁻¹ * dxConformal (fun q => (F q).im) p - dyConformal (fun q => (F q).re) p) := by
  unfold dzConformal
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.inv_re, Complex.inv_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

theorem dbarConformal_re (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    (dbarConformal μ F p).re =
      (1 / 2) * (μ⁻¹ * dxConformal (fun q => (F q).re) p - dyConformal (fun q => (F q).im) p) := by
  unfold dbarConformal
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num; ring

theorem dbarConformal_im (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    (dbarConformal μ F p).im =
      (1 / 2) * (μ⁻¹ * dxConformal (fun q => (F q).im) p + dyConformal (fun q => (F q).re) p) := by
  unfold dbarConformal
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

private theorem dir_neg_fd (v : OrbitPlane) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    directional v (fun q => -f q) p = -directional v f p := by
  unfold directional; rw [fderiv_fun_neg]; rfl

theorem dzConformal_conj (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    dzConformal μ (fun q => starRingEnd ℂ (F q)) p = starRingEnd ℂ (dbarConformal μ F p) := by
  apply Complex.ext
  · rw [dzConformal_re, Complex.conj_re, dbarConformal_re]
    simp only [Complex.conj_re, Complex.conj_im]
    unfold dyConformal
    rw [dir_neg_fd]
    ring
  · rw [dzConformal_im, Complex.conj_im, dbarConformal_im]
    simp only [Complex.conj_re, Complex.conj_im]
    unfold dxConformal
    rw [dir_neg_fd]
    ring

theorem dbarConformal_conj (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    dbarConformal μ (fun q => starRingEnd ℂ (F q)) p = starRingEnd ℂ (dzConformal μ F p) := by
  apply Complex.ext
  · rw [dbarConformal_re, Complex.conj_re, dzConformal_re]
    simp only [Complex.conj_re, Complex.conj_im]
    unfold dyConformal
    rw [dir_neg_fd]
    ring
  · rw [dbarConformal_im, Complex.conj_im, dzConformal_im]
    simp only [Complex.conj_re, Complex.conj_im]
    unfold dxConformal
    rw [dir_neg_fd]
    ring

/-- Predicate asserting real-coordinate differentiability of both real and imaginary parts of `F` at `p`. -/
def ComplexDiffAt (F : OrbitPlane → ℂ) (p : OrbitPlane) : Prop :=
  DifferentiableAt ℝ (fun q => (F q).re) p ∧ DifferentiableAt ℝ (fun q => (F q).im) p

theorem ComplexDiffAt.conj {F : OrbitPlane → ℂ} {p : OrbitPlane} (hF : ComplexDiffAt F p) :
    ComplexDiffAt (fun q => starRingEnd ℂ (F q)) p :=
  ⟨hF.1, hF.2.fun_neg⟩

theorem ComplexDiffAt.const (c : ℂ) (p : OrbitPlane) :
    ComplexDiffAt (fun _ => c) p :=
  ⟨differentiableAt_const c.re, differentiableAt_const c.im⟩

theorem ComplexDiffAt.ofReal {f : OrbitPlane → ℝ} {p : OrbitPlane} (hf : DifferentiableAt ℝ f p) :
    ComplexDiffAt (fun q => (f q : ℂ)) p :=
  ⟨hf, differentiableAt_const 0⟩

theorem ComplexDiffAt.add {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    ComplexDiffAt (fun q => F q + G q) p :=
  ⟨hF.1.fun_add hG.1, hF.2.fun_add hG.2⟩

theorem ComplexDiffAt.sub {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    ComplexDiffAt (fun q => F q - G q) p :=
  ⟨hF.1.fun_sub hG.1, hF.2.fun_sub hG.2⟩

theorem ComplexDiffAt.neg {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) :
    ComplexDiffAt (fun q => -F q) p :=
  ⟨hF.1.fun_neg, hF.2.fun_neg⟩

theorem ComplexDiffAt.mul {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    ComplexDiffAt (fun q => F q * G q) p := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re]
    exact (hF.1.fun_mul hG.1).fun_sub (hF.2.fun_mul hG.2)
  · simp only [Complex.mul_im]
    exact (hF.1.fun_mul hG.2).fun_add (hF.2.fun_mul hG.1)

theorem dzConformal_const (μ : ℝ) (c : ℂ) (p : OrbitPlane) :
    dzConformal μ (fun _ => c) p = 0 := by
  apply Complex.ext <;>
    simp [dzConformal_re, dzConformal_im, dxConformal, dyConformal, directional_const]

theorem dbarConformal_const (μ : ℝ) (c : ℂ) (p : OrbitPlane) :
    dbarConformal μ (fun _ => c) p = 0 := by
  apply Complex.ext <;>
    simp [dbarConformal_re, dbarConformal_im, dxConformal, dyConformal, directional_const]

theorem dzConformal_neg (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    dzConformal μ (fun q => -F q) p = -dzConformal μ F p := by
  apply Complex.ext
  · rw [dzConformal_re, Complex.neg_re, dzConformal_re]
    simp only [Complex.neg_re, Complex.neg_im, dxConformal, dyConformal, dir_neg_fd]; ring
  · rw [dzConformal_im, Complex.neg_im, dzConformal_im]
    simp only [Complex.neg_re, Complex.neg_im, dxConformal, dyConformal, dir_neg_fd]; ring

theorem dbarConformal_neg (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) :
    dbarConformal μ (fun q => -F q) p = -dbarConformal μ F p := by
  apply Complex.ext
  · rw [dbarConformal_re, Complex.neg_re, dbarConformal_re]
    simp only [Complex.neg_re, Complex.neg_im, dxConformal, dyConformal, dir_neg_fd]; ring
  · rw [dbarConformal_im, Complex.neg_im, dbarConformal_im]
    simp only [Complex.neg_re, Complex.neg_im, dxConformal, dyConformal, dir_neg_fd]; ring

theorem dzConformal_add (μ : ℝ) {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    dzConformal μ (fun q => F q + G q) p = dzConformal μ F p + dzConformal μ G p := by
  apply Complex.ext
  · simp only [dzConformal_re, Complex.add_re, Complex.add_im, dxConformal, dyConformal]
    rw [directional_add_real (directions 0) hF.1 hG.1,
      directional_add_real (directions 1) hF.2 hG.2]; ring
  · simp only [dzConformal_im, Complex.add_re, Complex.add_im, dxConformal, dyConformal]
    rw [directional_add_real (directions 0) hF.2 hG.2,
      directional_add_real (directions 1) hF.1 hG.1]; ring

theorem dbarConformal_add (μ : ℝ) {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    dbarConformal μ (fun q => F q + G q) p = dbarConformal μ F p + dbarConformal μ G p := by
  apply Complex.ext
  · simp only [dbarConformal_re, Complex.add_re, Complex.add_im, dxConformal, dyConformal]
    rw [directional_add_real (directions 0) hF.1 hG.1,
      directional_add_real (directions 1) hF.2 hG.2]; ring
  · simp only [dbarConformal_im, Complex.add_re, Complex.add_im, dxConformal, dyConformal]
    rw [directional_add_real (directions 0) hF.2 hG.2,
      directional_add_real (directions 1) hF.1 hG.1]; ring

theorem dzConformal_sub (μ : ℝ) {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    dzConformal μ (fun q => F q - G q) p = dzConformal μ F p - dzConformal μ G p := by
  have h : (fun q => F q - G q) = fun q => F q + -G q := by funext q; ring
  rw [h, dzConformal_add μ hF hG.neg, dzConformal_neg]; ring

theorem dbarConformal_sub (μ : ℝ) {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    dbarConformal μ (fun q => F q - G q) p = dbarConformal μ F p - dbarConformal μ G p := by
  have h : (fun q => F q - G q) = fun q => F q + -G q := by funext q; ring
  rw [h, dbarConformal_add μ hF hG.neg, dbarConformal_neg]; ring

theorem dzConformal_mul (μ : ℝ) {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    dzConformal μ (fun q => F q * G q) p =
      dzConformal μ F p * G p + F p * dzConformal μ G p := by
  apply Complex.ext
  · simp only [dzConformal_re, dzConformal_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
      dxConformal, dyConformal]
    rw [directional_sub_real (directions 0) (hF.1.fun_mul hG.1) (hF.2.fun_mul hG.2),
      directional_mul_real (directions 0) hF.1 hG.1,
      directional_mul_real (directions 0) hF.2 hG.2,
      directional_add_real (directions 1) (hF.1.fun_mul hG.2) (hF.2.fun_mul hG.1),
      directional_mul_real (directions 1) hF.1 hG.2,
      directional_mul_real (directions 1) hF.2 hG.1]
    ring
  · simp only [dzConformal_re, dzConformal_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
      dxConformal, dyConformal]
    rw [directional_add_real (directions 0) (hF.1.fun_mul hG.2) (hF.2.fun_mul hG.1),
      directional_mul_real (directions 0) hF.1 hG.2,
      directional_mul_real (directions 0) hF.2 hG.1,
      directional_sub_real (directions 1) (hF.1.fun_mul hG.1) (hF.2.fun_mul hG.2),
      directional_mul_real (directions 1) hF.1 hG.1,
      directional_mul_real (directions 1) hF.2 hG.2]
    ring

theorem dbarConformal_mul (μ : ℝ) {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) (hG : ComplexDiffAt G p) :
    dbarConformal μ (fun q => F q * G q) p =
      dbarConformal μ F p * G p + F p * dbarConformal μ G p := by
  apply Complex.ext
  · simp only [dbarConformal_re, dbarConformal_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
      dxConformal, dyConformal]
    rw [directional_sub_real (directions 0) (hF.1.fun_mul hG.1) (hF.2.fun_mul hG.2),
      directional_mul_real (directions 0) hF.1 hG.1,
      directional_mul_real (directions 0) hF.2 hG.2,
      directional_add_real (directions 1) (hF.1.fun_mul hG.2) (hF.2.fun_mul hG.1),
      directional_mul_real (directions 1) hF.1 hG.2,
      directional_mul_real (directions 1) hF.2 hG.1]
    ring
  · simp only [dbarConformal_re, dbarConformal_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
      dxConformal, dyConformal]
    rw [directional_add_real (directions 0) (hF.1.fun_mul hG.2) (hF.2.fun_mul hG.1),
      directional_mul_real (directions 0) hF.1 hG.2,
      directional_mul_real (directions 0) hF.2 hG.1,
      directional_sub_real (directions 1) (hF.1.fun_mul hG.1) (hF.2.fun_mul hG.2),
      directional_mul_real (directions 1) hF.1 hG.1,
      directional_mul_real (directions 1) hF.2 hG.2]
    ring

theorem dzConformal_const_mul (μ : ℝ) (c : ℂ) {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) :
    dzConformal μ (fun q => c * F q) p = c * dzConformal μ F p := by
  rw [dzConformal_mul μ (ComplexDiffAt.const c p) hF, dzConformal_const, zero_mul, zero_add]

theorem dbarConformal_const_mul (μ : ℝ) (c : ℂ) {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hF : ComplexDiffAt F p) :
    dbarConformal μ (fun q => c * F q) p = c * dbarConformal μ F p := by
  rw [dbarConformal_mul μ (ComplexDiffAt.const c p) hF, dbarConformal_const, zero_mul, zero_add]

theorem dzConformal_ofReal (μ : ℝ) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    dzConformal μ (fun q => (f q : ℂ)) p =
      (1 / 2 : ℂ) * ((μ⁻¹ : ℂ) * (dxConformal f p : ℂ) - Complex.I * (dyConformal f p : ℂ)) := by
  apply Complex.ext
  · simp [dzConformal_re, dxConformal, dyConformal, directional_const]
  · simp [dzConformal_im, dxConformal, dyConformal, directional_const]

theorem dbarConformal_ofReal (μ : ℝ) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    dbarConformal μ (fun q => (f q : ℂ)) p =
      (1 / 2 : ℂ) * ((μ⁻¹ : ℂ) * (dxConformal f p : ℂ) + Complex.I * (dyConformal f p : ℂ)) := by
  apply Complex.ext
  · simp [dbarConformal_re, dxConformal, dyConformal, directional_const]
  · simp [dbarConformal_im, dxConformal, dyConformal, directional_const]

private theorem dir_exp_fd (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => Real.exp (f q)) p = Real.exp (f p) * directional v f p := by
  have he : HasFDerivAt (fun q => Real.exp (f q)) (Real.exp (f p) • fderiv ℝ f p) p :=
    (Real.hasDerivAt_exp (f p)).comp_hasFDerivAt p hf.hasFDerivAt
  unfold directional; rw [he.fderiv]; rfl

private theorem dir_sqrt_fd (v : OrbitPlane) {ρ : OrbitPlane → ℝ} {p : OrbitPlane}
    (hρ : DifferentiableAt ℝ ρ p) (hpos : 0 < ρ p) :
    directional v (fun q => Real.sqrt (ρ q)) p =
      directional v ρ p / (2 * Real.sqrt (ρ p)) := by
  have hs : HasFDerivAt (fun q => Real.sqrt (ρ q))
      ((1 / (2 * Real.sqrt (ρ p))) • fderiv ℝ ρ p) p :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt p hρ.hasFDerivAt
  unfold directional; rw [hs.fderiv]
  change (1 / (2 * Real.sqrt (ρ p))) * fderiv ℝ ρ p v = fderiv ℝ ρ p v / (2 * Real.sqrt (ρ p))
  ring

theorem dzConformal_exp_ofReal (μ : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    dzConformal μ (fun q => (Real.exp (f q) : ℂ)) p =
      (Real.exp (f p) : ℂ) * dzConformal μ (fun q => (f q : ℂ)) p := by
  rw [dzConformal_ofReal, dzConformal_ofReal]
  unfold dxConformal dyConformal
  rw [dir_exp_fd (directions 0) hf, dir_exp_fd (directions 1) hf]
  push_cast
  ring

theorem dbarConformal_exp_ofReal (μ : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    dbarConformal μ (fun q => (Real.exp (f q) : ℂ)) p =
      (Real.exp (f p) : ℂ) * dbarConformal μ (fun q => (f q : ℂ)) p := by
  rw [dbarConformal_ofReal, dbarConformal_ofReal]
  unfold dxConformal dyConformal
  rw [dir_exp_fd (directions 0) hf, dir_exp_fd (directions 1) hf]
  push_cast
  ring

theorem dbarConformal_sqrt_ofReal (μ : ℝ) {ρ : OrbitPlane → ℝ} {p : OrbitPlane}
    (hρ : DifferentiableAt ℝ ρ p) (hpos : 0 < ρ p) :
    dbarConformal μ (fun q => (Real.sqrt (ρ q) : ℂ)) p =
      (1 / 2 : ℂ) * (Real.sqrt (ρ p) : ℂ) *
        (dbarConformal μ (fun q => (ρ q : ℂ)) p / (ρ p : ℂ)) := by
  rw [dbarConformal_ofReal, dbarConformal_ofReal]
  have hsq : Real.sqrt (ρ p) ^ 2 = ρ p := Real.sq_sqrt hpos.le
  have hsne : (Real.sqrt (ρ p) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hρne : (ρ p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsqC : (Real.sqrt (ρ p) : ℂ) ^ 2 = (ρ p : ℂ) := by exact_mod_cast hsq
  have hdx : dxConformal (fun q => Real.sqrt (ρ q)) p =
      dxConformal ρ p / (2 * Real.sqrt (ρ p)) := dir_sqrt_fd (directions 0) hρ hpos
  have hdy : dyConformal (fun q => Real.sqrt (ρ q)) p =
      dyConformal ρ p / (2 * Real.sqrt (ρ p)) := dir_sqrt_fd (directions 1) hρ hpos
  rw [hdx, hdy]
  push_cast
  field_simp [hsne, hρne]
  rw [hsqC]
  ring

private theorem dir_contDiffAt_fd {k : ℕ} {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (v : OrbitPlane) (hf : ContDiffAt ℝ (k + 1 : ℕ) f p) :
    ContDiffAt ℝ k (directional v f) p := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ f) p :=
    hf.fderiv_right (m := k) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p h1

private theorem dx_dy_comm_fd {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) :
    dxConformal (dyConformal f) p = dyConformal (dxConformal f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  unfold dxConformal dyConformal
  rw [hd (directions 0) (directions 1), hd (directions 1) (directions 0),
    hsym.eq (directions 0) (directions 1)]

/-- Mixed Wirtinger operators satisfy
`∂_μ (∂̄_μ F) = (1 / 4) (Δ_μ(Re F) + i Δ_μ(Im F))` for every `C²` complex field `F`. -/
theorem dzConformal_dbarConformal_eq_quarter_laplacian
    (μ : ℝ) {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hFre : ContDiffAt ℝ 2 (fun q => (F q).re) p)
    (hFim : ContDiffAt ℝ 2 (fun q => (F q).im) p) :
    dzConformal μ (dbarConformal μ F) p =
      (1 / 4 : ℂ) *
        ((conformalLaplacian μ (fun q => (F q).re) p : ℂ) +
          Complex.I * (conformalLaplacian μ (fun q => (F q).im) p : ℂ)) := by
  have hdx_re : DifferentiableAt ℝ (dxConformal (fun q => (F q).re)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hFre).differentiableAt (by decide)
  have hdy_re : DifferentiableAt ℝ (dyConformal (fun q => (F q).re)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hFre).differentiableAt (by decide)
  have hdx_im : DifferentiableAt ℝ (dxConformal (fun q => (F q).im)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hFim).differentiableAt (by decide)
  have hdy_im : DifferentiableAt ℝ (dyConformal (fun q => (F q).im)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hFim).differentiableAt (by decide)
  have hre_eq : (fun q => (dbarConformal μ F q).re) =
      fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).re) q -
        dyConformal (fun r => (F r).im) q) := by
    funext q; exact dbarConformal_re μ F q
  have him_eq : (fun q => (dbarConformal μ F q).im) =
      fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).im) q +
        dyConformal (fun r => (F r).re) q) := by
    funext q; exact dbarConformal_im μ F q
  have hcomm_re := dx_dy_comm_fd hFre
  have hcomm_im := dx_dy_comm_fd hFim
  apply Complex.ext
  · rw [dzConformal_re, hre_eq, him_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    dsimp only [conformalLaplacian, dxConformal, dyConformal] at hcomm_re hcomm_im hdx_re hdy_re hdx_im hdy_im ⊢
    rw [directional_mul_real (directions 0) (differentiableAt_const _)
        (((differentiableAt_const μ⁻¹).fun_mul hdx_re).fun_sub hdy_im),
      directional_const, zero_mul, zero_add,
      directional_sub_real (directions 0) ((differentiableAt_const μ⁻¹).fun_mul hdx_re) hdy_im,
      directional_mul_real (directions 0) (differentiableAt_const μ⁻¹) hdx_re,
      directional_const, zero_mul, zero_add,
      directional_mul_real (directions 1) (differentiableAt_const _)
        (((differentiableAt_const μ⁻¹).fun_mul hdx_im).fun_add hdy_re),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 1) ((differentiableAt_const μ⁻¹).fun_mul hdx_im) hdy_re,
      directional_mul_real (directions 1) (differentiableAt_const μ⁻¹) hdx_im,
      directional_const, zero_mul, zero_add,
      hcomm_im]
    norm_num; ring
  · rw [dzConformal_im, hre_eq, him_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    dsimp only [conformalLaplacian, dxConformal, dyConformal] at hcomm_re hcomm_im hdx_re hdy_re hdx_im hdy_im ⊢
    rw [directional_mul_real (directions 0) (differentiableAt_const _)
        (((differentiableAt_const μ⁻¹).fun_mul hdx_im).fun_add hdy_re),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 0) ((differentiableAt_const μ⁻¹).fun_mul hdx_im) hdy_re,
      directional_mul_real (directions 0) (differentiableAt_const μ⁻¹) hdx_im,
      directional_const, zero_mul, zero_add,
      directional_mul_real (directions 1) (differentiableAt_const _)
        (((differentiableAt_const μ⁻¹).fun_mul hdx_re).fun_sub hdy_im),
      directional_const, zero_mul, zero_add,
      directional_sub_real (directions 1) ((differentiableAt_const μ⁻¹).fun_mul hdx_re) hdy_im,
      directional_mul_real (directions 1) (differentiableAt_const μ⁻¹) hdx_re,
      directional_const, zero_mul, zero_add,
      hcomm_re]
    norm_num; ring

/-- Mixed Wirtinger operators commute:
`∂̄_μ (∂_μ F) = ∂_μ (∂̄_μ F) = (1 / 4) (Δ_μ(Re F) + i Δ_μ(Im F))` for every `C²` complex field `F`. -/
theorem dbarConformal_dzConformal_eq_dzConformal_dbarConformal
    (μ : ℝ) {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hFre : ContDiffAt ℝ 2 (fun q => (F q).re) p)
    (hFim : ContDiffAt ℝ 2 (fun q => (F q).im) p) :
    dbarConformal μ (dzConformal μ F) p = dzConformal μ (dbarConformal μ F) p := by
  have hconj : dbarConformal μ (dzConformal μ F) p =
      starRingEnd ℂ (dzConformal μ (dbarConformal μ (fun q => starRingEnd ℂ (F q))) p) := by
    have h1 : dzConformal μ F =
        fun q => starRingEnd ℂ (dbarConformal μ (fun r => starRingEnd ℂ (F r)) q) := by
      funext q
      rw [dbarConformal_conj, starRingEnd_self_apply]
    rw [h1, dbarConformal_conj]
  have hFre_c : ContDiffAt ℝ 2 (fun q => (starRingEnd ℂ (F q)).re) p := by
    simpa [Complex.conj_re] using hFre
  have hFim_c : ContDiffAt ℝ 2 (fun q => (starRingEnd ℂ (F q)).im) p := by
    simpa [Complex.conj_im] using hFim.neg
  rw [hconj, dzConformal_dbarConformal_eq_quarter_laplacian μ hFre_c hFim_c,
    dzConformal_dbarConformal_eq_quarter_laplacian μ hFre hFim]
  have hlap_neg : conformalLaplacian μ (fun q => -(F q).im) p =
      -conformalLaplacian μ (fun q => (F q).im) p := by
    unfold conformalLaplacian dxConformal dyConformal
    have hneg1 : directional (directions 0) (fun q => -(F q).im) =
        fun q => -directional (directions 0) (fun r => (F r).im) q := by
      funext q; exact dir_neg_fd (directions 0) _ q
    have hneg2 : directional (directions 1) (fun q => -(F q).im) =
        fun q => -directional (directions 1) (fun r => (F r).im) q := by
      funext q; exact dir_neg_fd (directions 1) _ q
    rw [hneg1, hneg2, dir_neg_fd, dir_neg_fd]
    ring
  simp only [Complex.conj_re, Complex.conj_im] at *
  rw [hlap_neg]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

/-! ### 2. Exact Einstein-to-Wirtinger Reduction (`(B3)–(B5)`, Theorems 5(1) & 6, and `∂̄_μ S_z`) -/

private theorem diffAt_div_fd {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.fun_mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt

private theorem dir_div_fd (v : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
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

private theorem dir_pow_two_fd (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => (f q) ^ 2) p = 2 * f p * directional v f p := by
  have h : (fun q => (f q) ^ 2) = fun q => f q * f q := by funext q; ring
  rw [h, directional_mul_real v hf hf]; ring

/-- `(B5)` factorization `A C = n² - e^{2a} E` holds identically in any Coulomb gauge `λ`. -/
theorem coulombShear_mul_eq_b5
    (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane) :
    coulombShearA μ U V Y lam p * coulombShearC μ U V Y lam p =
      (wirtingerCosmoWeightSq μ Λ U V a p : ℂ) -
        (Real.exp (2 * a p) : ℂ) * wirtingerSelfDualWeyl μ Λ U V a Y p := by
  unfold coulombShearA coulombShearC wirtingerSelfDualWeyl
  have hexp_lam : Real.exp (-lam p) * Real.exp (lam p) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_a : Real.exp (2 * a p) * Real.exp (-(2 * a p)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_lamC : (Real.exp (-lam p) : ℂ) * (Real.exp (lam p) : ℂ) = 1 := by
    exact_mod_cast hexp_lam
  have hexp_aC : (Real.exp (2 * a p) : ℂ) * (Real.exp (-(2 * a p)) : ℂ) = 1 := by
    exact_mod_cast hexp_a
  set A0 := wirtingerRatioGrad μ U V p + Complex.I * wirtingerTwist μ V Y p
  set C0 := starRingEnd ℂ (wirtingerRatioGrad μ U V p) +
    Complex.I * starRingEnd ℂ (wirtingerTwist μ V Y p)
  set n2C := (wirtingerCosmoWeightSq μ Λ U V a p : ℂ)
  calc
    ((Real.exp (-lam p) : ℂ) * A0) * ((Real.exp (lam p) : ℂ) * C0)
        = ((Real.exp (-lam p) : ℂ) * (Real.exp (lam p) : ℂ)) * (A0 * C0) := by ring
    _ = A0 * C0 := by rw [hexp_lamC, one_mul]
    _ = n2C - ((Real.exp (2 * a p) : ℂ) * (Real.exp (-(2 * a p)) : ℂ)) * (n2C - A0 * C0) := by
          rw [hexp_aC, one_mul]; ring
    _ = n2C - (Real.exp (2 * a p) : ℂ) * ((Real.exp (-(2 * a p)) : ℂ) * (n2C - A0 * C0)) := by
          ring

/-- **Theorem 5(1) Zero-Locus Positivity**:
At every zero of either Coulomb-boosted shear (`A(p) = 0` or `C(p) = 0`), `(B5)` forces
`E(p)` to be purely real and bounded below by `Λ / 3 > 0` (`E(p) ≠ 0`). -/
theorem weyl_pos_at_coulombShear_zero
    (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane)
    (hΛ : 0 < Λ)
    (hzero : coulombShearA μ U V Y lam p = 0 ∨ coulombShearC μ U V Y lam p = 0) :
    (wirtingerSelfDualWeyl μ Λ U V a Y p).im = 0 ∧
    Λ / 3 ≤ (wirtingerSelfDualWeyl μ Λ U V a Y p).re ∧
    wirtingerSelfDualWeyl μ Λ U V a Y p ≠ 0 := by
  have hb5 := coulombShear_mul_eq_b5 μ Λ U V a Y lam p
  have hprod0 : coulombShearA μ U V Y lam p * coulombShearC μ U V Y lam p = 0 := by
    rcases hzero with hA | hC
    · simp [hA]
    · simp [hC]
  rw [hprod0] at hb5
  have he2a_pos : 0 < Real.exp (2 * a p) := Real.exp_pos _
  have he2a_ne : (Real.exp (2 * a p) : ℂ) ≠ 0 := by exact_mod_cast he2a_pos.ne'
  have hE_eq : wirtingerSelfDualWeyl μ Λ U V a Y p =
      ((wirtingerCosmoWeightSq μ Λ U V a p / Real.exp (2 * a p) : ℝ) : ℂ) := by
    have h1 : (Real.exp (2 * a p) : ℂ) * wirtingerSelfDualWeyl μ Λ U V a Y p =
        (wirtingerCosmoWeightSq μ Λ U V a p : ℂ) :=
      (sub_eq_zero.mp hb5.symm).symm
    rw [Complex.ofReal_div, eq_div_iff he2a_ne, mul_comm]
    exact h1
  rw [hE_eq]
  have him : (((wirtingerCosmoWeightSq μ Λ U V a p / Real.exp (2 * a p) : ℝ) : ℂ)).im = 0 :=
    Complex.ofReal_im _
  have hre : (((wirtingerCosmoWeightSq μ Λ U V a p / Real.exp (2 * a p) : ℝ) : ℂ)).re =
      wirtingerCosmoWeightSq μ Λ U V a p / Real.exp (2 * a p) :=
    Complex.ofReal_re _
  have hlb : Λ / 3 ≤ wirtingerCosmoWeightSq μ Λ U V a p / Real.exp (2 * a p) := by
    unfold wirtingerCosmoWeightSq
    have hnorm : 0 ≤ Complex.normSq (wirtingerAreaGrad μ U V p) := Complex.normSq_nonneg _
    rw [le_div_iff₀ he2a_pos]
    linarith
  refine ⟨him, ?_, ?_⟩
  · rw [hre]; exact hlb
  · intro h0
    have hre0 : (((wirtingerCosmoWeightSq μ Λ U V a p / Real.exp (2 * a p) : ℝ) : ℂ)).re = 0 := by
      rw [h0]; rfl
    rw [hre] at hre0
    linarith

/-- Explicit real-coordinate expansion of `e^{2a} Re E` and `e^{2a} Im E` (`(B4b)` and Theorem 6). -/
theorem wirtingerSelfDualWeyl_re_im_eq
    {μ Λ : ℝ} (hμ : μ ≠ 0) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : U p ≠ 0) (hV : V p ≠ 0) :
    Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).re =
      (Λ / 3) * Real.exp (2 * a p) + conformalLaplacian μ a p - conformalEqA μ U V a Y p ∧
    Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).im =
      -(1 / 2) *
        (((dxConformal V p / V p - dxConformal U p / U p) * dxConformal Y p) / μ ^ 2 +
          (dyConformal V p / V p - dyConformal U p / U p) * dyConformal Y p) / (V p) ^ 2 := by
  have hexp : Real.exp (2 * a p) * Real.exp (-(2 * a p)) = 1 := by
    rw [← Real.exp_add]; simp
  unfold wirtingerSelfDualWeyl
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    ← mul_assoc, hexp, one_mul, ← mul_assoc, hexp, one_mul]
  unfold wirtingerCosmoWeightSq wirtingerAreaGrad
    wirtingerRatioGrad wirtingerTwist conformalEqA conformalDot
  rw [dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal]
  have hdiv_V2 (z : ℂ) : z / ((V p : ℂ) ^ 2) = z / (((V p) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [hdiv_V2, ← Complex.ofReal_inv, Complex.normSq_apply,
    Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num
  refine ⟨?_, ?_⟩
  · field_simp [hU, hV, hμ]; ring
  · field_simp [hU, hV, hμ]; ring

/-- **Theorem 6 — Opposite-Sign `Im E` Along Polar Axis Rays (`dxConformal Y = 0`)**:
At any point `p` where `dxConformal Y p = 0` (`Y` locally constant in `x` along the axis)
and `U p ≠ 0`, `V p ≠ 0`:
- positive twist-ratio product `(∂_y V / V - ∂_y U / U)(∂_y Y / V²) > 0` forces `(E p).im < 0`
  and `E p ≠ 0`;
- negative twist-ratio product `(∂_y V / V - ∂_y U / U)(∂_y Y / V²) < 0` forces `0 < (E p).im`
  and `E p ≠ 0`. -/
theorem theorem6_opposite_imWeyl_along_axes
    {μ Λ : ℝ} (hμ : μ ≠ 0) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : U p ≠ 0) (hV : V p ≠ 0) (hYx : dxConformal Y p = 0) :
    (0 < (dyConformal V p / V p - dyConformal U p / U p) * (dyConformal Y p / (V p) ^ 2) →
      (wirtingerSelfDualWeyl μ Λ U V a Y p).im < 0 ∧
      wirtingerSelfDualWeyl μ Λ U V a Y p ≠ 0) ∧
    ((dyConformal V p / V p - dyConformal U p / U p) * (dyConformal Y p / (V p) ^ 2) < 0 →
      0 < (wirtingerSelfDualWeyl μ Λ U V a Y p).im ∧
      wirtingerSelfDualWeyl μ Λ U V a Y p ≠ 0) := by
  have him := (wirtingerSelfDualWeyl_re_im_eq (Λ := Λ) hμ (a := a) (Y := Y) hU hV).2
  rw [hYx, mul_zero, zero_div, zero_add] at him
  have he2a : 0 < Real.exp (2 * a p) := Real.exp_pos _
  have hrew :
      -(1 / 2) * ((dyConformal V p / V p - dyConformal U p / U p) * dyConformal Y p) / (V p) ^ 2 =
      -(1 / 2) * ((dyConformal V p / V p - dyConformal U p / U p) * (dyConformal Y p / (V p) ^ 2)) := by
    ring
  rw [hrew] at him
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have hlt : Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).im < 0 := by linarith
    have him_neg : (wirtingerSelfDualWeyl μ Λ U V a Y p).im < 0 := by
      by_contra hge
      push Not at hge
      nlinarith [mul_nonneg he2a.le hge]
    exact ⟨him_neg, fun h0 => by simp [h0] at him_neg⟩
  · have hgt : 0 < Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).im := by linarith
    have him_pos : 0 < (wirtingerSelfDualWeyl μ Λ U V a Y p).im := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos he2a.le hle]
    exact ⟨him_pos, fun h0 => by simp [h0] at him_pos⟩

/-- **Exact Derivation of `(B3)`, `(B4)`, Coulomb Boost, and Off-Diagonal `∂̄_μ S_z` from `Core` Conformal Einstein PDEs**:
Every `C²` solution `(U, V, a, Y, lam)` of `(conformalEqV, conformalEqU, conformalEqY, conformalEqA) = 0`
with `0 < U p`, `0 < V p`, `μ ≠ 0` and Coulomb boost potential
`Δ_μ λ = 2 μ⁻¹ ((∂_x V / V)(∂_y Y / V²) - (∂_y V / V)(∂_x Y / V²))` satisfies:
1. `(B4a)` `∂_μ L̄ = -(1 / 2) Λ e^{2a} - L L̄`,
2. `(B4b)` `2 ∂_μ ∂̄_μ a = (1 / 2) e^{2a} (Re E - Λ / 3)`,
3. `(Coulomb)` `∂_μ β̄ = (i / 2) e^{2a} Im E` and `∂̄_μ β = -(i / 2) e^{2a} Im E`,
4. `(Off-Diagonal Barta PDE)` `∂̄_μ S_z + (1 / 2) L̄ S_z = -(1 / 2) L S̄_z - ‖j_z‖²`,
5. `(B3 / Theorem 5(1) Vekua PDEs)`
   `∂̄_μ A = -β̄ A - (1 / 2) (L̄ A + L Ā)` and `∂_μ C = β C - (1 / 2) (L C + L̄ C̄)`. -/
theorem conformal_wirtinger_b3_b4_of_einstein
    {μ Λ : ℝ} (hμ : μ ≠ 0) {U V a Y lam : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU2 : ContDiffAt ℝ 2 U p) (hV2 : ContDiffAt ℝ 2 V p)
    (ha2 : ContDiffAt ℝ 2 a p) (hY2 : ContDiffAt ℝ 2 Y p)
    (hlam2 : ContDiffAt ℝ 2 lam p)
    (hUp : U p ≠ 0) (hVp : V p ≠ 0)
    (heqV : conformalEqV μ Λ U V a Y p = 0)
    (heqU : conformalEqU μ Λ U V a Y p = 0)
    (heqY : conformalEqY μ U V Y p = 0)
    (heqA : conformalEqA μ U V a Y p = 0)
    (hCoul : conformalLaplacian μ lam p =
      2 * μ⁻¹ *
        ((dxConformal V p / V p) * (dyConformal Y p / (V p) ^ 2) -
          (dyConformal V p / V p) * (dxConformal Y p / (V p) ^ 2))) :
    (dzConformal μ (fun q => starRingEnd ℂ (wirtingerAreaGrad μ U V q)) p =
      -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) -
        wirtingerAreaGrad μ U V p * starRingEnd ℂ (wirtingerAreaGrad μ U V p)) ∧
    (2 * dzConformal μ (dbarConformal μ (fun q => (a q : ℂ))) p =
      (1 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) *
        (((wirtingerSelfDualWeyl μ Λ U V a Y p).re : ℂ) - (Λ : ℂ) / 3)) ∧
    (dzConformal μ (fun q => starRingEnd ℂ (coulombBoostDrift μ V Y lam q)) p =
      (Complex.I / 2) * (Real.exp (2 * a p) : ℂ) *
        ((wirtingerSelfDualWeyl μ Λ U V a Y p).im : ℂ) ∧
     dbarConformal μ (coulombBoostDrift μ V Y lam) p =
      -(Complex.I / 2) * (Real.exp (2 * a p) : ℂ) *
        ((wirtingerSelfDualWeyl μ Λ U V a Y p).im : ℂ)) ∧
    (dbarConformal μ (wirtingerRatioGrad μ U V) p +
        (1 / 2 : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p) * wirtingerRatioGrad μ U V p =
      -(1 / 2 : ℂ) * wirtingerAreaGrad μ U V p *
          starRingEnd ℂ (wirtingerRatioGrad μ U V p) -
        (Complex.normSq (wirtingerTwist μ V Y p) : ℂ)) ∧
    (dbarConformal μ (coulombShearA μ U V Y lam) p =
      -starRingEnd ℂ (coulombBoostDrift μ V Y lam p) * coulombShearA μ U V Y lam p -
        (1 / 2 : ℂ) *
          (starRingEnd ℂ (wirtingerAreaGrad μ U V p) * coulombShearA μ U V Y lam p +
            wirtingerAreaGrad μ U V p * starRingEnd ℂ (coulombShearA μ U V Y lam p)) ∧
     dzConformal μ (coulombShearC μ U V Y lam) p =
      coulombBoostDrift μ V Y lam p * coulombShearC μ U V Y lam p -
        (1 / 2 : ℂ) *
          (wirtingerAreaGrad μ U V p * coulombShearC μ U V Y lam p +
            starRingEnd ℂ (wirtingerAreaGrad μ U V p) *
              starRingEnd ℂ (coulombShearC μ U V Y lam p))) := by
  have hdU : DifferentiableAt ℝ U p := hU2.differentiableAt (by decide)
  have hdV : DifferentiableAt ℝ V p := hV2.differentiableAt (by decide)
  have hdY : DifferentiableAt ℝ Y p := hY2.differentiableAt (by decide)
  have hdlam : DifferentiableAt ℝ lam p := hlam2.differentiableAt (by decide)
  have hdxU : DifferentiableAt ℝ (dxConformal U) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hU2).differentiableAt (by decide)
  have hdyU : DifferentiableAt ℝ (dyConformal U) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hU2).differentiableAt (by decide)
  have hdxV : DifferentiableAt ℝ (dxConformal V) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hV2).differentiableAt (by decide)
  have hdyV : DifferentiableAt ℝ (dyConformal V) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hV2).differentiableAt (by decide)
  have hdxY : DifferentiableAt ℝ (dxConformal Y) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hY2).differentiableAt (by decide)
  have hdyY : DifferentiableAt ℝ (dyConformal Y) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hY2).differentiableAt (by decide)
  have hcommU := dx_dy_comm_fd hU2
  have hcommV := dx_dy_comm_fd hV2
  have hcommY := dx_dy_comm_fd hY2
  have hEre_im := wirtingerSelfDualWeyl_re_im_eq (Λ := Λ) hμ (a := a) (Y := Y) hUp hVp
  -- Expand eqY at p:
  have hV3_ne : (V p) ^ 3 ≠ 0 := pow_ne_zero 3 hVp
  have hV2_ne : (V p) ^ 2 ≠ 0 := pow_ne_zero 2 hVp
  have hdV3 : DifferentiableAt ℝ (fun q => (V q) ^ 3) p := hdV.fun_pow 3
  have hdV2 : DifferentiableAt ℝ (fun q => (V q) ^ 2) p := hdV.fun_pow 2
  have hdirV3 (v : OrbitPlane) :
      directional v (fun q => (V q) ^ 3) p = 3 * (V p) ^ 2 * directional v V p := by
    have h : (fun q => (V q) ^ 3) = fun q => (V q) ^ 2 * V q := by funext q; ring
    rw [h, directional_mul_real v hdV2 hdV, dir_pow_two_fd v hdV]; ring
  have heqY_exp :
      conformalLaplacian μ Y p +
        (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal Y p) + dyConformal U p * dyConformal Y p) / U p -
        3 * (μ⁻¹ ^ 2 * (dxConformal V p * dxConformal Y p) + dyConformal V p * dyConformal Y p) / V p = 0 := by
    have hy := heqY
    unfold conformalEqY conformalDiv at hy
    rw [show dxConformal (fun q => U q / (V q) ^ 3 * dxConformal Y q) p =
          directional (directions 0) (fun q => U q / (V q) ^ 3 * dxConformal Y q) p from rfl,
      show dyConformal (fun q => U q / (V q) ^ 3 * dyConformal Y q) p =
          directional (directions 1) (fun q => U q / (V q) ^ 3 * dyConformal Y q) p from rfl] at hy
    rw [directional_mul_real (directions 0) (diffAt_div_fd hdU hdV3 hV3_ne) hdxY,
      directional_mul_real (directions 1) (diffAt_div_fd hdU hdV3 hV3_ne) hdyY,
      dir_div_fd (directions 0) hdU hdV3 hV3_ne,
      dir_div_fd (directions 1) hdU hdV3 hV3_ne,
      hdirV3 (directions 0), hdirV3 (directions 1)] at hy
    dsimp only [conformalLaplacian, dxConformal, dyConformal] at hy ⊢
    have hy' : (V p) ^ 3 / U p *
        (μ⁻¹ ^ 2 *
          (((directional (directions 0) U p * V p ^ 3 -
              U p * (3 * V p ^ 2 * directional (directions 0) V p)) / (V p ^ 3) ^ 2) *
            directional (directions 0) Y p +
            U p / V p ^ 3 * directional (directions 0) (directional (directions 0) Y) p) +
          (((directional (directions 1) U p * V p ^ 3 -
              U p * (3 * V p ^ 2 * directional (directions 1) V p)) / (V p ^ 3) ^ 2) *
            directional (directions 1) Y p +
            U p / V p ^ 3 * directional (directions 1) (directional (directions 1) Y) p)) = 0 := by
      rw [hy, mul_zero]
    field_simp [hUp, hVp] at hy' ⊢
    linarith
  -- Component helper formulas for dx/dy of (dx U / U), (dy U / U), (dx V / V), (dy V / V), (dx Y / V^2), (dy Y / V^2):
  have h_dx_Ux : dxConformal (fun q => dxConformal U q / U q) p =
      (dxConformal (dxConformal U) p * U p - (dxConformal U p) ^ 2) / (U p) ^ 2 := by
    simpa [dxConformal, sq] using dir_div_fd (directions 0) hdxU hdU hUp
  have h_dy_Uy : dyConformal (fun q => dyConformal U q / U q) p =
      (dyConformal (dyConformal U) p * U p - (dyConformal U p) ^ 2) / (U p) ^ 2 := by
    simpa [dyConformal, sq] using dir_div_fd (directions 1) hdyU hdU hUp
  have h_dx_Uy : dxConformal (fun q => dyConformal U q / U q) p =
      (dyConformal (dxConformal U) p * U p - dyConformal U p * dxConformal U p) / (U p) ^ 2 := by
    have h := dir_div_fd (directions 0) hdyU hdU hUp
    unfold dxConformal at hcommU ⊢
    rw [h, hcommU]
  have h_dy_Ux : dyConformal (fun q => dxConformal U q / U q) p =
      (dyConformal (dxConformal U) p * U p - dxConformal U p * dyConformal U p) / (U p) ^ 2 := by
    simpa [dyConformal] using dir_div_fd (directions 1) hdxU hdU hUp
  have h_dx_Vx : dxConformal (fun q => dxConformal V q / V q) p =
      (dxConformal (dxConformal V) p * V p - (dxConformal V p) ^ 2) / (V p) ^ 2 := by
    simpa [dxConformal, sq] using dir_div_fd (directions 0) hdxV hdV hVp
  have h_dy_Vy : dyConformal (fun q => dyConformal V q / V q) p =
      (dyConformal (dyConformal V) p * V p - (dyConformal V p) ^ 2) / (V p) ^ 2 := by
    simpa [dyConformal, sq] using dir_div_fd (directions 1) hdyV hdV hVp
  have h_dx_Vy : dxConformal (fun q => dyConformal V q / V q) p =
      (dyConformal (dxConformal V) p * V p - dyConformal V p * dxConformal V p) / (V p) ^ 2 := by
    have h := dir_div_fd (directions 0) hdyV hdV hVp
    unfold dxConformal at hcommV ⊢
    rw [h, hcommV]
  have h_dy_Vx : dyConformal (fun q => dxConformal V q / V q) p =
      (dyConformal (dxConformal V) p * V p - dxConformal V p * dyConformal V p) / (V p) ^ 2 := by
    simpa [dyConformal] using dir_div_fd (directions 1) hdxV hdV hVp
  have h_dx_Yx : dxConformal (fun q => dxConformal Y q / (V q) ^ 2) p =
      (dxConformal (dxConformal Y) p * V p - 2 * dxConformal Y p * dxConformal V p) / (V p) ^ 3 := by
    have h := dir_div_fd (directions 0) hdxY hdV2 hV2_ne
    change directional (directions 0) (fun q => dxConformal Y q / V q ^ 2) p = _
    rw [h, dir_pow_two_fd (directions 0) hdV]
    unfold dxConformal; field_simp [hVp]
  have h_dy_Yy : dyConformal (fun q => dyConformal Y q / (V q) ^ 2) p =
      (dyConformal (dyConformal Y) p * V p - 2 * dyConformal Y p * dyConformal V p) / (V p) ^ 3 := by
    have h := dir_div_fd (directions 1) hdyY hdV2 hV2_ne
    change directional (directions 1) (fun q => dyConformal Y q / V q ^ 2) p = _
    rw [h, dir_pow_two_fd (directions 1) hdV]
    unfold dyConformal; field_simp [hVp]
  have h_dx_Yy : dxConformal (fun q => dyConformal Y q / (V q) ^ 2) p =
      (dyConformal (dxConformal Y) p * V p - 2 * dyConformal Y p * dxConformal V p) / (V p) ^ 3 := by
    have h := dir_div_fd (directions 0) hdyY hdV2 hV2_ne
    change directional (directions 0) (fun q => dyConformal Y q / V q ^ 2) p = _
    rw [h, dir_pow_two_fd (directions 0) hdV]
    unfold dxConformal at hcommY ⊢
    rw [hcommY]; field_simp [hVp]
  have h_dy_Yx : dyConformal (fun q => dxConformal Y q / (V q) ^ 2) p =
      (dyConformal (dxConformal Y) p * V p - 2 * dxConformal Y p * dyConformal V p) / (V p) ^ 3 := by
    have h := dir_div_fd (directions 1) hdxY hdV2 hV2_ne
    change directional (directions 1) (fun q => dxConformal Y q / V q ^ 2) p = _
    rw [h, dir_pow_two_fd (directions 1) hdV]
    unfold dyConformal; field_simp [hVp]
  -- Express Lap(U) and Lap(V) from heqU, heqV:
  have hLapU : μ⁻¹ ^ 2 * dxConformal (dxConformal U) p + dyConformal (dyConformal U) p =
      -((μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / V p) +
        U p * (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2) / (2 * (V p) ^ 4) -
        Λ * Real.exp (2 * a p) * U p := by
    have hu := heqU
    unfold conformalEqU conformalLaplacian conformalDot at hu
    have : μ⁻¹ ^ 2 * (dxConformal Y p * dxConformal Y p) + dyConformal Y p * dyConformal Y p =
        μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2 := by ring
    rw [this] at hu
    linarith
  have hLapV : μ⁻¹ ^ 2 * dxConformal (dxConformal V) p + dyConformal (dyConformal V) p =
      -((μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / U p) -
        (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2) / (2 * (V p) ^ 3) -
        Λ * Real.exp (2 * a p) * V p := by
    have hv := heqV
    unfold conformalEqV conformalLaplacian conformalDot at hv
    have : μ⁻¹ ^ 2 * (dxConformal Y p * dxConformal Y p) + dyConformal Y p * dyConformal Y p =
        μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2 := by ring
    rw [this] at hv
    linarith
  have hLapY : μ⁻¹ ^ 2 * dxConformal (dxConformal Y) p + dyConformal (dyConformal Y) p =
      -((μ⁻¹ ^ 2 * (dxConformal U p * dxConformal Y p) + dyConformal U p * dyConformal Y p) / U p) +
        3 * (μ⁻¹ ^ 2 * (dxConformal V p * dxConformal Y p) + dyConformal V p * dyConformal Y p) / V p := by
    unfold conformalLaplacian at heqY_exp
    linarith
  -- Real/Imaginary parts of L, Sz, jz:
  have hL_re : (fun q => (wirtingerAreaGrad μ U V q).re) =
      fun q => (1 / 2) * μ⁻¹ * (dxConformal U q / U q + dxConformal V q / V q) := by
    funext q; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re]; ring
  have hL_im : (fun q => (wirtingerAreaGrad μ U V q).im) =
      fun q => -(1 / 2) * (dyConformal U q / U q + dyConformal V q / V q) := by
    funext q; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im]; ring
  have hSz_re : (fun q => (wirtingerRatioGrad μ U V q).re) =
      fun q => (1 / 2) * μ⁻¹ * (dxConformal V q / V q - dxConformal U q / U q) := by
    funext q; unfold wirtingerRatioGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re]; ring
  have hSz_im : (fun q => (wirtingerRatioGrad μ U V q).im) =
      fun q => -(1 / 2) * (dyConformal V q / V q - dyConformal U q / U q) := by
    funext q; unfold wirtingerRatioGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im]; ring
  have hjz_re : (fun q => (wirtingerTwist μ V Y q).re) =
      fun q => (1 / 2) * μ⁻¹ * (dxConformal Y q / (V q) ^ 2) := by
    funext q; unfold wirtingerTwist; rw [dzConformal_ofReal]
    have hdiv (z : ℂ) : z / ((V q : ℂ) ^ 2) = z / (((V q) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv]
    simp only [← Complex.ofReal_inv, Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num; ring
  have hjz_im : (fun q => (wirtingerTwist μ V Y q).im) =
      fun q => -(1 / 2) * (dyConformal Y q / (V q) ^ 2) := by
    funext q; unfold wirtingerTwist; rw [dzConformal_ofReal]
    have hdiv (z : ℂ) : z / ((V q : ℂ) ^ 2) = z / (((V q) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv]
    simp only [← Complex.ofReal_inv, Complex.div_ofReal_im, Complex.mul_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num; ring
  -- Differentiability of quotients at p:
  have hdUx := diffAt_div_fd hdxU hdU hUp
  have hdUy := diffAt_div_fd hdyU hdU hUp
  have hdVx := diffAt_div_fd hdxV hdV hVp
  have hdVy := diffAt_div_fd hdyV hdV hVp
  have hdYx := diffAt_div_fd hdxY hdV2 hV2_ne
  have hdYy := diffAt_div_fd hdyY hdV2 hV2_ne
  -- (1) Prove (B4a): dzConformal μ Lb p = -(1/2) Λ e^{2a} - L * Lb
  have hB4a : dzConformal μ (fun q => starRingEnd ℂ (wirtingerAreaGrad μ U V q)) p =
      -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) -
        wirtingerAreaGrad μ U V p * starRingEnd ℂ (wirtingerAreaGrad μ U V p) := by
    have hreC : (fun q => (starRingEnd ℂ (wirtingerAreaGrad μ U V q)).re) =
        fun q => (1 / 2) * μ⁻¹ * (dxConformal U q / U q + dxConformal V q / V q) := by
      funext q; simp [Complex.conj_re, congrFun hL_re q]
    have himC : (fun q => (starRingEnd ℂ (wirtingerAreaGrad μ U V q)).im) =
        fun q => (1 / 2) * (dyConformal U q / U q + dyConformal V q / V q) := by
      funext q; simp [Complex.conj_im, congrFun hL_im q]
    apply Complex.ext
    · rw [dzConformal_re, hreC, himC]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        congrFun hL_re p, congrFun hL_im p]
      dsimp only [dxConformal, dyConformal] at h_dx_Ux h_dy_Uy h_dx_Vx h_dy_Vy hLapU hLapV hdUx hdUy hdVx hdVy ⊢
      rw [directional_mul_real (directions 0) (differentiableAt_const _) (hdUx.fun_add hdVx),
        directional_const, zero_mul, zero_add,
        directional_add_real (directions 0) hdUx hdVx, h_dx_Ux, h_dx_Vx,
        directional_mul_real (directions 1) (differentiableAt_const _) (hdUy.fun_add hdVy),
        directional_const, zero_mul, zero_add,
        directional_add_real (directions 1) hdUy hdVy, h_dy_Uy, h_dy_Vy]
      have hcomb :
          1 / 2 *
            (μ⁻¹ *
              (1 / 2 * μ⁻¹ *
                (((directional (directions 0) (directional (directions 0) U) p * U p -
                    directional (directions 0) U p ^ 2) / U p ^ 2) +
                  ((directional (directions 0) (directional (directions 0) V) p * V p -
                    directional (directions 0) V p ^ 2) / V p ^ 2))) +
              1 / 2 *
                (((directional (directions 1) (directional (directions 1) U) p * U p -
                    directional (directions 1) U p ^ 2) / U p ^ 2) +
                  ((directional (directions 1) (directional (directions 1) V) p * V p -
                    directional (directions 1) V p ^ 2) / V p ^ 2))) =
          (1 / 4) *
            ((μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) U) p +
                directional (directions 1) (directional (directions 1) U) p) / U p +
              (μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) V) p +
                directional (directions 1) (directional (directions 1) V) p) / V p -
              (μ⁻¹ ^ 2 * directional (directions 0) U p ^ 2 +
                directional (directions 1) U p ^ 2) / U p ^ 2 -
              (μ⁻¹ ^ 2 * directional (directions 0) V p ^ 2 +
                directional (directions 1) V p ^ 2) / V p ^ 2) := by
        field_simp [hUp, hVp]; ring
      rw [hcomb, hLapU, hLapV]
      norm_num
      field_simp [hUp, hVp]
      ring
    · rw [dzConformal_im, hreC, himC]
      simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        congrFun hL_re p, congrFun hL_im p]
      dsimp only [dxConformal, dyConformal] at h_dx_Uy h_dy_Ux h_dx_Vy h_dy_Vx hdUx hdUy hdVx hdVy ⊢
      rw [directional_mul_real (directions 0) (differentiableAt_const _) (hdUy.fun_add hdVy),
        directional_const, zero_mul, zero_add,
        directional_add_real (directions 0) hdUy hdVy, h_dx_Uy, h_dx_Vy,
        directional_mul_real (directions 1) (differentiableAt_const _) (hdUx.fun_add hdVx),
        directional_const, zero_mul, zero_add,
        directional_add_real (directions 1) hdUx hdVx, h_dy_Ux, h_dy_Vx]
      norm_num
      field_simp [hUp, hVp]
      ring
  have hlap0 : conformalLaplacian μ (fun _ => (0 : ℝ)) p = 0 := by
    have hdir0 (v : OrbitPlane) : directional v (fun _ : OrbitPlane => (0 : ℝ)) = fun _ => 0 := by
      funext q; exact directional_const (0 : ℝ)
    simp [conformalLaplacian, dxConformal, dyConformal, hdir0]
  -- (2) Prove (B4b): 2 * dzConformal μ (dbarConformal μ a) p = (1/2) e^{2a} (Re E - Λ/3)
  have hB4b : 2 * dzConformal μ (dbarConformal μ (fun q => (a q : ℂ))) p =
      (1 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) *
        (((wirtingerSelfDualWeyl μ Λ U V a Y p).re : ℂ) - (Λ : ℂ) / 3) := by
    have hlapA : dzConformal μ (dbarConformal μ (fun q => (a q : ℂ))) p =
        (1 / 4 : ℂ) * (conformalLaplacian μ a p : ℂ) := by
      have h := dzConformal_dbarConformal_eq_quarter_laplacian μ (F := fun q => (a q : ℂ)) ha2
        (contDiffAt_const (c := (0 : ℝ)))
      simpa [hlap0] using h
    rw [hlapA]
    have hre := hEre_im.1
    rw [heqA, sub_zero] at hre
    have hlap_eq : conformalLaplacian μ a p =
        Real.exp (2 * a p) * ((wirtingerSelfDualWeyl μ Λ U V a Y p).re - Λ / 3) := by linarith
    rw [hlap_eq, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div]
    norm_num; ring
  -- (3) Prove Coulomb boost identity: dzConformal μ betab p = (i / 2) e^{2a} Im E and conjugate
  have hCoul_betab : dzConformal μ (fun q => starRingEnd ℂ (coulombBoostDrift μ V Y lam q)) p =
      (Complex.I / 2) * (Real.exp (2 * a p) : ℂ) *
        ((wirtingerSelfDualWeyl μ Λ U V a Y p).im : ℂ) := by
    have hlam_dd : dzConformal μ (dbarConformal μ (fun q => (lam q : ℂ))) p =
        (1 / 4 : ℂ) * (conformalLaplacian μ lam p : ℂ) := by
      have h := dzConformal_dbarConformal_eq_quarter_laplacian μ (F := fun q => (lam q : ℂ)) hlam2
        (contDiffAt_const (c := (0 : ℝ)))
      simpa [hlap0] using h
    have hbetab_eq : (fun q => starRingEnd ℂ (coulombBoostDrift μ V Y lam q)) =
        fun q => -Complex.I * starRingEnd ℂ (wirtingerTwist μ V Y q) +
          dbarConformal μ (fun r => (lam r : ℂ)) q := by
      funext q
      unfold coulombBoostDrift
      rw [map_add, map_mul, Complex.conj_I, ← dbarConformal_conj]
      simp [Complex.conj_ofReal]
    have hjzb_diff : ComplexDiffAt (fun q => starRingEnd ℂ (wirtingerTwist μ V Y q)) p := by
      refine (ComplexDiffAt.conj ⟨?_, ?_⟩)
      · rw [hjz_re]; exact (differentiableAt_const _).fun_mul hdYx
      · rw [hjz_im]; exact (differentiableAt_const _).fun_mul hdYy
    have hdbar_lam_diff : ComplexDiffAt (dbarConformal μ (fun r => (lam r : ℂ))) p := by
      refine ⟨?_, ?_⟩
      · have : (fun q => (dbarConformal μ (fun r => (lam r : ℂ)) q).re) =
            fun q => (1 / 2) * μ⁻¹ * dxConformal lam q := by
          funext q; rw [dbarConformal_ofReal]; simp [Complex.mul_re]; ring
        rw [this]
        exact (differentiableAt_const _).fun_mul
          ((dir_contDiffAt_fd (k := 1) (directions 0) hlam2).differentiableAt (by decide))
      · have : (fun q => (dbarConformal μ (fun r => (lam r : ℂ)) q).im) =
            fun q => (1 / 2) * dyConformal lam q := by
          funext q; rw [dbarConformal_ofReal]; simp [Complex.mul_im]
        rw [this]
        exact (differentiableAt_const _).fun_mul
          ((dir_contDiffAt_fd (k := 1) (directions 1) hlam2).differentiableAt (by decide))
    rw [hbetab_eq, dzConformal_add μ ((ComplexDiffAt.const (-Complex.I) p).mul hjzb_diff) hdbar_lam_diff,
      dzConformal_const_mul μ (-Complex.I) hjzb_diff, hlam_dd, hCoul]
    have hjzb_re : (fun q => (starRingEnd ℂ (wirtingerTwist μ V Y q)).re) =
        fun q => (1 / 2) * μ⁻¹ * (dxConformal Y q / (V q) ^ 2) := by
      funext q; simp [Complex.conj_re, congrFun hjz_re q]
    have hjzb_im : (fun q => (starRingEnd ℂ (wirtingerTwist μ V Y q)).im) =
        fun q => (1 / 2) * (dyConformal Y q / (V q) ^ 2) := by
      funext q; simp [Complex.conj_im, congrFun hjz_im q]
    have hdz_jzb : dzConformal μ (fun q => starRingEnd ℂ (wirtingerTwist μ V Y q)) p =
        (((1 / 4) *
          (((dxConformal V p / V p - dxConformal U p / U p) * dxConformal Y p) / μ ^ 2 +
            (dyConformal V p / V p - dyConformal U p / U p) * dyConformal Y p) / (V p) ^ 2 : ℝ) : ℂ) -
        Complex.I *
          (((1 / 2) * μ⁻¹ *
            ((dxConformal V p / V p) * (dyConformal Y p / (V p) ^ 2) -
              (dyConformal V p / V p) * (dxConformal Y p / (V p) ^ 2)) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [dzConformal_re, hjzb_re, hjzb_im]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        dsimp only [dxConformal, dyConformal] at h_dx_Yx h_dy_Yy hLapY hdYx hdYy ⊢
        rw [directional_mul_real (directions 0) (differentiableAt_const _) hdYx,
          directional_const, zero_mul, zero_add, h_dx_Yx,
          directional_mul_real (directions 1) (differentiableAt_const _) hdYy,
          directional_const, zero_mul, zero_add, h_dy_Yy]
        have hcomb :
            1 / 2 *
              (μ⁻¹ *
                (1 / 2 * μ⁻¹ *
                  ((directional (directions 0) (directional (directions 0) Y) p * V p -
                    2 * directional (directions 0) Y p * directional (directions 0) V p) / V p ^ 3)) +
                1 / 2 *
                  ((directional (directions 1) (directional (directions 1) Y) p * V p -
                    2 * directional (directions 1) Y p * directional (directions 1) V p) / V p ^ 3)) =
            (1 / 4) *
              ((μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) Y) p +
                  directional (directions 1) (directional (directions 1) Y) p) / V p ^ 2 -
                2 * (μ⁻¹ ^ 2 * (directional (directions 0) V p * directional (directions 0) Y p) +
                  directional (directions 1) V p * directional (directions 1) Y p) / V p ^ 3) := by
          field_simp [hVp]; ring
        rw [hcomb, hLapY]
        field_simp [hUp, hVp, hμ]
        ring
      · rw [dzConformal_im, hjzb_re, hjzb_im]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        dsimp only [dxConformal, dyConformal] at h_dx_Yy h_dy_Yx hdYx hdYy ⊢
        rw [directional_mul_real (directions 0) (differentiableAt_const _) hdYy,
          directional_const, zero_mul, zero_add, h_dx_Yy,
          directional_mul_real (directions 1) (differentiableAt_const _) hdYx,
          directional_const, zero_mul, zero_add, h_dy_Yx]
        field_simp [hVp, hμ]
        ring
    rw [hdz_jzb]
    have him := hEre_im.2
    have hreal_part :
        (1 / 4) *
          (((dxConformal V p / V p - dxConformal U p / U p) * dxConformal Y p) / μ ^ 2 +
            (dyConformal V p / V p - dyConformal U p / U p) * dyConformal Y p) / (V p) ^ 2 =
        -(1 / 2) * (Real.exp (2 * a p) * (wirtingerSelfDualWeyl μ Λ U V a Y p).im) := by
      rw [mul_div_assoc] at him ⊢; linarith
    rw [hreal_part]
    set s : ℝ :=
      (dxConformal V p / V p) * (dyConformal Y p / (V p) ^ 2) -
        (dyConformal V p / V p) * (dxConformal Y p / (V p) ^ 2)
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    norm_num
    linear_combination ((μ⁻¹ : ℂ) * (s : ℂ) * (1 / 2 : ℂ)) * Complex.I_sq
  have hCoul_beta : dbarConformal μ (coulombBoostDrift μ V Y lam) p =
      -(Complex.I / 2) * (Real.exp (2 * a p) : ℂ) *
        ((wirtingerSelfDualWeyl μ Λ U V a Y p).im : ℂ) := by
    have h1 : coulombBoostDrift μ V Y lam =
        fun q => starRingEnd ℂ (starRingEnd ℂ (coulombBoostDrift μ V Y lam q)) := by
      funext q; exact (starRingEnd_self_apply _).symm
    rw [h1, dbarConformal_conj, hCoul_betab]
    simp only [map_mul, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
    ring
  -- (4) Prove dbarConformal μ Sz + (1/2) Lb * Sz = -(1/2) L * conj Sz - ‖jz‖²:
  have hdbar_Sz : dbarConformal μ (wirtingerRatioGrad μ U V) p +
      (1 / 2 : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p) * wirtingerRatioGrad μ U V p =
      -(1 / 2 : ℂ) * wirtingerAreaGrad μ U V p *
          starRingEnd ℂ (wirtingerRatioGrad μ U V p) -
        (Complex.normSq (wirtingerTwist μ V Y p) : ℂ) := by
    apply Complex.ext
    · rw [Complex.add_re, dbarConformal_re, hSz_re, hSz_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.normSq_apply,
        congrFun hL_re p, congrFun hL_im p, congrFun hSz_re p, congrFun hSz_im p,
        congrFun hjz_re p, congrFun hjz_im p]
      dsimp only [dxConformal, dyConformal] at h_dx_Vx h_dx_Ux h_dy_Vy h_dy_Uy hLapU hLapV hdUx hdUy hdVx hdVy ⊢
      rw [directional_mul_real (directions 0) (differentiableAt_const _) (hdVx.fun_sub hdUx),
        directional_const, zero_mul, zero_add,
        directional_sub_real (directions 0) hdVx hdUx, h_dx_Vx, h_dx_Ux,
        directional_mul_real (directions 1) (differentiableAt_const _) (hdVy.fun_sub hdUy),
        directional_const, zero_mul, zero_add,
        directional_sub_real (directions 1) hdVy hdUy, h_dy_Vy, h_dy_Uy]
      have hcomb :
          1 / 2 *
            (μ⁻¹ *
              (1 / 2 * μ⁻¹ *
                (((directional (directions 0) (directional (directions 0) V) p * V p -
                    directional (directions 0) V p ^ 2) / V p ^ 2) -
                  ((directional (directions 0) (directional (directions 0) U) p * U p -
                    directional (directions 0) U p ^ 2) / U p ^ 2))) -
              -(1 / 2) *
                (((directional (directions 1) (directional (directions 1) V) p * V p -
                    directional (directions 1) V p ^ 2) / V p ^ 2) -
                  ((directional (directions 1) (directional (directions 1) U) p * U p -
                    directional (directions 1) U p ^ 2) / U p ^ 2))) =
          (1 / 4) *
            ((μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) V) p +
                directional (directions 1) (directional (directions 1) V) p) / V p -
              (μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) U) p +
                directional (directions 1) (directional (directions 1) U) p) / U p -
              (μ⁻¹ ^ 2 * directional (directions 0) V p ^ 2 +
                directional (directions 1) V p ^ 2) / V p ^ 2 +
              (μ⁻¹ ^ 2 * directional (directions 0) U p ^ 2 +
                directional (directions 1) U p ^ 2) / U p ^ 2) := by
        field_simp [hUp, hVp]; ring
      rw [hcomb, hLapV, hLapU]
      norm_num
      field_simp [hUp, hVp, hμ]
      ring
    · rw [Complex.add_im, dbarConformal_im, hSz_re, hSz_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_im,
        congrFun hL_re p, congrFun hL_im p, congrFun hSz_re p, congrFun hSz_im p]
      dsimp only [dxConformal, dyConformal] at h_dx_Vy h_dx_Uy h_dy_Vx h_dy_Ux hdUx hdUy hdVx hdVy ⊢
      rw [directional_mul_real (directions 0) (differentiableAt_const _) (hdVy.fun_sub hdUy),
        directional_const, zero_mul, zero_add,
        directional_sub_real (directions 0) hdVy hdUy, h_dx_Vy, h_dx_Uy,
        directional_mul_real (directions 1) (differentiableAt_const _) (hdVx.fun_sub hdUx),
        directional_const, zero_mul, zero_add,
        directional_sub_real (directions 1) hdVx hdUx, h_dy_Vx, h_dy_Ux]
      norm_num
      field_simp [hUp, hVp]
      ring
  -- Also prove dbarConformal μ jz p = (Sz + (1/2) L) * conj jz - (1/2) Lb * jz:
  have hdbar_jz : dbarConformal μ (wirtingerTwist μ V Y) p =
      (wirtingerRatioGrad μ U V p + (1 / 2 : ℂ) * wirtingerAreaGrad μ U V p) *
          starRingEnd ℂ (wirtingerTwist μ V Y p) -
        (1 / 2 : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p) * wirtingerTwist μ V Y p := by
    apply Complex.ext
    · rw [dbarConformal_re, hjz_re, hjz_im]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im,
        congrFun hL_re p, congrFun hL_im p, congrFun hSz_re p, congrFun hSz_im p,
        congrFun hjz_re p, congrFun hjz_im p]
      dsimp only [dxConformal, dyConformal] at h_dx_Yx h_dy_Yy hLapY hdYx hdYy ⊢
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hdYx,
        directional_const, zero_mul, zero_add, h_dx_Yx,
        directional_mul_real (directions 1) (differentiableAt_const _) hdYy,
        directional_const, zero_mul, zero_add, h_dy_Yy]
      have hcomb :
          1 / 2 *
            (μ⁻¹ *
              (1 / 2 * μ⁻¹ *
                ((directional (directions 0) (directional (directions 0) Y) p * V p -
                  2 * directional (directions 0) Y p * directional (directions 0) V p) / V p ^ 3)) -
              -(1 / 2) *
                ((directional (directions 1) (directional (directions 1) Y) p * V p -
                  2 * directional (directions 1) Y p * directional (directions 1) V p) / V p ^ 3)) =
          (1 / 4) *
            ((μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) Y) p +
                directional (directions 1) (directional (directions 1) Y) p) / V p ^ 2 -
              2 * (μ⁻¹ ^ 2 * (directional (directions 0) V p * directional (directions 0) Y p) +
                directional (directions 1) V p * directional (directions 1) Y p) / V p ^ 3) := by
        field_simp [hVp]; ring
      rw [hcomb, hLapY]
      norm_num
      field_simp [hUp, hVp, hμ]
      ring
    · rw [dbarConformal_im, hjz_re, hjz_im]
      simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im,
        congrFun hL_re p, congrFun hL_im p, congrFun hSz_re p, congrFun hSz_im p,
        congrFun hjz_re p, congrFun hjz_im p]
      dsimp only [dxConformal, dyConformal] at h_dx_Yy h_dy_Yx hdYx hdYy ⊢
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hdYy,
        directional_const, zero_mul, zero_add, h_dx_Yy,
        directional_mul_real (directions 1) (differentiableAt_const _) hdYx,
        directional_const, zero_mul, zero_add, h_dy_Yx]
      norm_num
      field_simp [hUp, hVp, hμ]
      ring
  -- (5) Deduce Vekua PDEs (B3) for A and C from hdbar_Sz and hdbar_jz!
  have hSz_diff : ComplexDiffAt (wirtingerRatioGrad μ U V) p := by
    refine ⟨?_, ?_⟩
    · rw [hSz_re]; exact (differentiableAt_const _).fun_mul (hdVx.fun_sub hdUx)
    · rw [hSz_im]; exact (differentiableAt_const _).fun_mul (hdVy.fun_sub hdUy)
  have hjz_diff : ComplexDiffAt (wirtingerTwist μ V Y) p := by
    refine ⟨?_, ?_⟩
    · rw [hjz_re]; exact (differentiableAt_const _).fun_mul hdYx
    · rw [hjz_im]; exact (differentiableAt_const _).fun_mul hdYy
  have hexp_nlam_diff : ComplexDiffAt (fun q => (Real.exp (-lam q) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp p hdlam.fun_neg)
  have hexp_plam_diff : ComplexDiffAt (fun q => (Real.exp (lam q) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp p hdlam)
  have hB3_A : dbarConformal μ (coulombShearA μ U V Y lam) p =
      -starRingEnd ℂ (coulombBoostDrift μ V Y lam p) * coulombShearA μ U V Y lam p -
        (1 / 2 : ℂ) *
          (starRingEnd ℂ (wirtingerAreaGrad μ U V p) * coulombShearA μ U V Y lam p +
            wirtingerAreaGrad μ U V p * starRingEnd ℂ (coulombShearA μ U V Y lam p)) := by
    unfold coulombShearA
    rw [dbarConformal_mul μ hexp_nlam_diff (hSz_diff.add ((ComplexDiffAt.const Complex.I p).mul hjz_diff)),
      dbarConformal_exp_ofReal μ hdlam.fun_neg,
      dbarConformal_add μ hSz_diff ((ComplexDiffAt.const Complex.I p).mul hjz_diff),
      dbarConformal_const_mul μ Complex.I hjz_diff, hdbar_jz]
    have hdbar_nlam : dbarConformal μ (fun q => ((-lam q : ℝ) : ℂ)) p =
        -dbarConformal μ (fun q => (lam q : ℂ)) p := by
      have : (fun q => ((-lam q : ℝ) : ℂ)) = fun q => -(lam q : ℂ) := by funext q; push_cast; rfl
      rw [this, dbarConformal_neg]
    rw [hdbar_nlam]
    have hdbar_Sz' : dbarConformal μ (wirtingerRatioGrad μ U V) p =
        -(1 / 2 : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p) * wirtingerRatioGrad μ U V p -
          (1 / 2 : ℂ) * wirtingerAreaGrad μ U V p *
            starRingEnd ℂ (wirtingerRatioGrad μ U V p) -
          (Complex.normSq (wirtingerTwist μ V Y p) : ℂ) := by
      linear_combination hdbar_Sz
    rw [hdbar_Sz']
    have hnorm_jz : (Complex.normSq (wirtingerTwist μ V Y p) : ℂ) =
        wirtingerTwist μ V Y p * starRingEnd ℂ (wirtingerTwist μ V Y p) :=
      (Complex.mul_conj (wirtingerTwist μ V Y p)).symm
    rw [hnorm_jz]
    unfold coulombBoostDrift
    rw [map_add, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← dbarConformal_conj]
    have hconj_lam : (fun q => starRingEnd ℂ ((lam q : ℂ))) = fun q => (lam q : ℂ) := by
      funext q; exact Complex.conj_ofReal (lam q)
    rw [hconj_lam]
    simp only [map_add, map_mul, Complex.conj_I]
    linear_combination
      (-(Real.exp (-lam p) : ℂ) * wirtingerTwist μ V Y p *
        starRingEnd ℂ (wirtingerTwist μ V Y p)) * Complex.I_mul_I
  have hB3_C : dzConformal μ (coulombShearC μ U V Y lam) p =
      coulombBoostDrift μ V Y lam p * coulombShearC μ U V Y lam p -
        (1 / 2 : ℂ) *
          (wirtingerAreaGrad μ U V p * coulombShearC μ U V Y lam p +
            starRingEnd ℂ (wirtingerAreaGrad μ U V p) *
              starRingEnd ℂ (coulombShearC μ U V Y lam p)) := by
    unfold coulombShearC
    rw [dzConformal_mul μ hexp_plam_diff
        (hSz_diff.conj.add ((ComplexDiffAt.const Complex.I p).mul hjz_diff.conj)),
      dzConformal_exp_ofReal μ hdlam,
      dzConformal_add μ hSz_diff.conj ((ComplexDiffAt.const Complex.I p).mul hjz_diff.conj),
      dzConformal_const_mul μ Complex.I hjz_diff.conj,
      dzConformal_conj, dzConformal_conj, hdbar_jz]
    have hdbar_Sz' : dbarConformal μ (wirtingerRatioGrad μ U V) p =
        -(1 / 2 : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p) * wirtingerRatioGrad μ U V p -
          (1 / 2 : ℂ) * wirtingerAreaGrad μ U V p *
            starRingEnd ℂ (wirtingerRatioGrad μ U V p) -
          wirtingerTwist μ V Y p * starRingEnd ℂ (wirtingerTwist μ V Y p) := by
      rw [Complex.mul_conj (wirtingerTwist μ V Y p)]
      linear_combination hdbar_Sz
    rw [hdbar_Sz']
    unfold coulombBoostDrift
    simp only [map_sub, map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply]
    linear_combination
      (-(Real.exp (lam p) : ℂ) * wirtingerTwist μ V Y p *
        starRingEnd ℂ (wirtingerTwist μ V Y p)) * Complex.I_mul_I
  exact ⟨hB4a, hB4b, ⟨hCoul_betab, hCoul_beta⟩, hdbar_Sz, ⟨hB3_A, hB3_C⟩⟩

/-! ### 3. Theorem 7 — `E`-Free Linear Elliptic System `(L1)–(L4) ⟹ (I)–(II)` and Zero-Free Type-D Deduction -/

/-- **Theorem 7A — Exact First-Order Frame-Defect System `(L1)–(L4)` and Second-Order
Elimination `(I)–(II)` Canceling `E` Identically**:
For any complex fields `(E, N₊, N₋, A, C, L, β)` and real fields `(a)` satisfying `(B1)–(B5)`,
the Coulomb-gauge frame defects
`T₁ = 2 ∂̄_μ a + β̄ - L̄ - A`, `T₂ = 2 ∂_μ a - β - L - C`, and `M_± = N_± + E`
satisfy `(L1)–(L4)` and the smooth second-order linear elliptic system `(I)–(II)` in which
**`E`, `M₊`, and `M₋` cancel identically**:
- `(I)` `∂_μ ∂̄_μ T₁ + (β̄ + (1/2) L̄) ∂_μ T₁ = (1/2) A ∂̄_μ T₂ + (1/2) L Ā T₂ + (3/2) n² T₁`,
- `(II)` `∂_μ ∂̄_μ T₂ + ((1/2) L - β) ∂̄_μ T₂ = (1/2) C ∂_μ T₁ + (1/2) L̄ C̄ T₁ + (3/2) n² T₂`. -/
theorem theorem7_frame_defect_e_free_elliptic_system
    (μ Λ : ℝ) {a : OrbitPlane → ℝ}
    {E Np Nm A C L beta T₁ T₂ Mp Mm : OrbitPlane → ℂ} {p : OrbitPlane}
    (ha2 : ContDiffAt ℝ 2 a p)
    (hT₁_2 : ContDiffAt ℝ 2 (fun q => (T₁ q).re) p ∧ ContDiffAt ℝ 2 (fun q => (T₁ q).im) p)
    (hT₂_2 : ContDiffAt ℝ 2 (fun q => (T₂ q).re) p ∧ ContDiffAt ℝ 2 (fun q => (T₂ q).im) p)
    (hE_d : ComplexDiffAt E p) (hNp_d : ComplexDiffAt Np p) (hNm_d : ComplexDiffAt Nm p)
    (hA_d : ComplexDiffAt A p) (hC_d : ComplexDiffAt C p)
    (hL_d : ComplexDiffAt L p) (hbeta_d : ComplexDiffAt beta p)
    (hT₁_def : ∀ q, T₁ q = 2 * dbarConformal μ (fun r => (a r : ℂ)) q +
      starRingEnd ℂ (beta q) - starRingEnd ℂ (L q) - A q)
    (hT₂_def : ∀ q, T₂ q = 2 * dzConformal μ (fun r => (a r : ℂ)) q -
      beta q - L q - C q)
    (hMp_def : ∀ q, Mp q = Np q + E q)
    (hMm_def : ∀ q, Mm q = Nm q + E q)
    -- (B1):
    (hB1_z : dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p))
    (hB1_zb : dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p))
    -- (B2):
    (hB2_p : dbarConformal μ Np p =
      -(2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p)) * Np p +
        (1 / 2 : ℂ) * (E p * A p - starRingEnd ℂ (L p) * Np p))
    (hB2_m : dzConformal μ Nm p =
      -(2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p) * Nm p +
        (1 / 2 : ℂ) * (E p * C p - L p * Nm p))
    -- (B3):
    (hB3_Az : dzConformal μ A p =
      (2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p - L p) * A p -
        (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Np p)
    (hB3_Azb : dbarConformal μ A p =
      -starRingEnd ℂ (beta p) * A p -
        (1 / 2 : ℂ) * (starRingEnd ℂ (L p) * A p + L p * starRingEnd ℂ (A p)))
    (hB3_Czb : dbarConformal μ C p =
      (2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p) -
          starRingEnd ℂ (L p)) * C p -
        (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Nm p)
    (hB3_Cz : dzConformal μ C p =
      beta p * C p -
        (1 / 2 : ℂ) * (L p * C p + starRingEnd ℂ (L p) * starRingEnd ℂ (C p)))
    -- (B4) & Coulomb:
    (hB4_L : dzConformal μ (fun q => starRingEnd ℂ (L q)) p =
      -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) - L p * starRingEnd ℂ (L p))
    (hB4_a : 2 * dzConformal μ (dbarConformal μ (fun r => (a r : ℂ))) p =
      (1 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * (((E p).re : ℂ) - (Λ : ℂ) / 3))
    (hCoul_zb : dzConformal μ (fun q => starRingEnd ℂ (beta q)) p =
      (Complex.I / 2) * (Real.exp (2 * a p) : ℂ) * ((E p).im : ℂ))
    (hCoul_z : dbarConformal μ beta p =
      -(Complex.I / 2) * (Real.exp (2 * a p) : ℂ) * ((E p).im : ℂ))
    -- (B5):
    (hB5 : A p * C p =
      (Complex.normSq (L p) : ℂ) + ((Λ / 3 : ℝ) : ℂ) * (Real.exp (2 * a p) : ℂ) -
        (Real.exp (2 * a p) : ℂ) * E p)
    -- First-order equations (L3) & (L4) on a neighborhood (so second derivatives follow):
    (hL3_all : ∀ q, dzConformal μ T₁ q =
      (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * Mp q - A q * T₂ q)
    (hL4_all : ∀ q, dbarConformal μ T₂ q =
      (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) * Mm q - C q * T₁ q) :
    -- (L1) & (L2) at p:
    (dbarConformal μ Mp p =
      -(2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p) +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * Mp p +
        (3 / 2 : ℂ) * A p * Mm p + E p * T₁ p) ∧
    (dzConformal μ Mm p =
      -(2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p + (1 / 2 : ℂ) * L p) * Mm p +
        (3 / 2 : ℂ) * C p * Mp p + E p * T₂ p) ∧
    -- (L3) & (L4) derived at p:
    (dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p) ∧
    (dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p) ∧
    -- (I) & (II) with E canceled identically:
    (dzConformal μ (dbarConformal μ T₁) p +
        (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
      (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
        (3 / 2 : ℂ) * ((Complex.normSq (L p) : ℂ) +
          ((Λ / 3 : ℝ) : ℂ) * (Real.exp (2 * a p) : ℂ)) * T₁ p) ∧
    (dzConformal μ (dbarConformal μ T₂) p +
        ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
      (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
        (3 / 2 : ℂ) * ((Complex.normSq (L p) : ℂ) +
          ((Λ / 3 : ℝ) : ℂ) * (Real.exp (2 * a p) : ℂ)) * T₂ p) := by
  have hd_a : DifferentiableAt ℝ a p := ha2.differentiableAt (by decide)
  have hdbar_a_d : ComplexDiffAt (dbarConformal μ (fun r => (a r : ℂ))) p := by
    refine ⟨?_, ?_⟩
    · have : (fun q => (dbarConformal μ (fun r => (a r : ℂ)) q).re) =
          fun q => (1 / 2) * μ⁻¹ * dxConformal a q := by
        funext q; rw [dbarConformal_ofReal]; simp [Complex.mul_re]; ring
      rw [this]
      exact (differentiableAt_const _).fun_mul
        ((dir_contDiffAt_fd (k := 1) (directions 0) ha2).differentiableAt (by decide))
    · have : (fun q => (dbarConformal μ (fun r => (a r : ℂ)) q).im) =
          fun q => (1 / 2) * dyConformal a q := by
        funext q; rw [dbarConformal_ofReal]; simp [Complex.mul_im]
      rw [this]
      exact (differentiableAt_const _).fun_mul
        ((dir_contDiffAt_fd (k := 1) (directions 1) ha2).differentiableAt (by decide))
  have hdz_a_d : ComplexDiffAt (dzConformal μ (fun r => (a r : ℂ))) p := by
    have : dzConformal μ (fun r => (a r : ℂ)) =
        fun q => starRingEnd ℂ (dbarConformal μ (fun r => (a r : ℂ)) q) := by
      funext q
      rw [← dzConformal_conj]
      have hcr : (fun r => starRingEnd ℂ ((a r : ℂ))) = fun r => (a r : ℂ) := by
        funext r; exact Complex.conj_ofReal _
      rw [hcr]
    rw [this]; exact hdbar_a_d.conj
  have hT₁_d : ComplexDiffAt T₁ p :=
    ⟨hT₁_2.1.differentiableAt (by decide), hT₁_2.2.differentiableAt (by decide)⟩
  have hT₂_d : ComplexDiffAt T₂ p :=
    ⟨hT₂_2.1.differentiableAt (by decide), hT₂_2.2.differentiableAt (by decide)⟩
  have hMp_d : ComplexDiffAt Mp p := by
    have : Mp = fun q => Np q + E q := funext hMp_def
    rw [this]; exact hNp_d.add hE_d
  have hMm_d : ComplexDiffAt Mm p := by
    have : Mm = fun q => Nm q + E q := funext hMm_def
    rw [this]; exact hNm_d.add hE_d
  -- (L1):
  have hL1 : dbarConformal μ Mp p =
      -(2 * dbarConformal μ (fun r => (a r : ℂ)) p + starRingEnd ℂ (beta p) +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * Mp p +
        (3 / 2 : ℂ) * A p * Mm p + E p * T₁ p := by
    have hM : Mp = fun q => Np q + E q := funext hMp_def
    rw [hM, dbarConformal_add μ hNp_d hE_d, hB2_p, hB1_zb, hMm_def, hT₁_def]
    dsimp only; ring
  -- (L2):
  have hL2 : dzConformal μ Mm p =
      -(2 * dzConformal μ (fun r => (a r : ℂ)) p - beta p + (1 / 2 : ℂ) * L p) * Mm p +
        (3 / 2 : ℂ) * C p * Mp p + E p * T₂ p := by
    have hM : Mm = fun q => Nm q + E q := funext hMm_def
    rw [hM, dzConformal_add μ hNm_d hE_d, hB2_m, hB1_z, hMp_def, hT₂_def]
    dsimp only; ring
  -- Re + i Im = E:
  have hE_split : ((E p).re : ℂ) + Complex.I * ((E p).im : ℂ) = E p := by
    linear_combination Complex.re_add_im (E p)
  have hnormL : L p * starRingEnd ℂ (L p) = (Complex.normSq (L p) : ℂ) := Complex.mul_conj (L p)
  have hΛ3 : ((Λ / 3 : ℝ) : ℂ) = (Λ : ℂ) / 3 := by push_cast; ring
  -- (L3) derived at p directly from definitions and (B3)-(B5):
  have hL3 : dzConformal μ T₁ p =
      (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p := by
    have hT : T₁ = fun q => 2 * dbarConformal μ (fun r => (a r : ℂ)) q +
        starRingEnd ℂ (beta q) - starRingEnd ℂ (L q) - A q := funext hT₁_def
    rw [hT,
      dzConformal_sub μ
        (((ComplexDiffAt.const 2 p).mul hdbar_a_d).add hbeta_d.conj |>.sub hL_d.conj) hA_d,
      dzConformal_sub μ (((ComplexDiffAt.const 2 p).mul hdbar_a_d).add hbeta_d.conj) hL_d.conj,
      dzConformal_add μ ((ComplexDiffAt.const 2 p).mul hdbar_a_d) hbeta_d.conj,
      dzConformal_const_mul μ 2 hdbar_a_d,
      hB4_a, hCoul_zb, hB4_L, hB3_Az, hMp_def, hT₂_def, hnormL]
    have hB5' := hB5
    rw [hΛ3] at hB5'
    linear_combination
      (1 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * hE_split - hB5'
  -- (L4) derived at p directly from definitions and (B3)-(B5):
  have hL4 : dbarConformal μ T₂ p =
      (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p := by
    have hT : T₂ = fun q => 2 * dzConformal μ (fun r => (a r : ℂ)) q -
        beta q - L q - C q := funext hT₂_def
    have hcomm_a : dbarConformal μ (dzConformal μ (fun r => (a r : ℂ))) p =
        dzConformal μ (dbarConformal μ (fun r => (a r : ℂ))) p :=
      dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ ha2 (contDiffAt_const (c := (0 : ℝ)))
    have hdbar_L : dbarConformal μ L p =
        -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) - L p * starRingEnd ℂ (L p) := by
      have h1 : L = fun q => starRingEnd ℂ (starRingEnd ℂ (L q)) := by
        funext q; exact (starRingEnd_self_apply _).symm
      rw [h1, dbarConformal_conj, hB4_L, hnormL]
      simp only [map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat,
        Complex.conj_ofReal, starRingEnd_self_apply, hnormL]
    rw [hT,
      dbarConformal_sub μ
        (((ComplexDiffAt.const 2 p).mul hdz_a_d).sub hbeta_d |>.sub hL_d) hC_d,
      dbarConformal_sub μ (((ComplexDiffAt.const 2 p).mul hdz_a_d).sub hbeta_d) hL_d,
      dbarConformal_sub μ ((ComplexDiffAt.const 2 p).mul hdz_a_d) hbeta_d,
      dbarConformal_const_mul μ 2 hdz_a_d, hcomm_a,
      hB4_a, hCoul_z, hdbar_L, hB3_Czb, hMm_def, hT₁_def, hnormL]
    have hB5' := hB5
    rw [hΛ3] at hB5'
    linear_combination
      (1 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * hE_split - hB5'
  -- Differentiability of e^{2a}:
  have hd_2a : DifferentiableAt ℝ (fun q => 2 * a q) p := (differentiableAt_const 2).fun_mul hd_a
  have hexp_2a_d : ComplexDiffAt (fun q => (Real.exp (2 * a q) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp p hd_2a)
  have hdbar_2a : dbarConformal μ (fun q => ((2 * a q : ℝ) : ℂ)) p =
      2 * dbarConformal μ (fun q => (a q : ℂ)) p := by
    have : (fun q => ((2 * a q : ℝ) : ℂ)) = fun q => (2 : ℂ) * (a q : ℂ) := by
      funext q; push_cast; rfl
    rw [this, dbarConformal_const_mul μ 2 (ComplexDiffAt.ofReal hd_a)]
  have hdz_2a : dzConformal μ (fun q => ((2 * a q : ℝ) : ℂ)) p =
      2 * dzConformal μ (fun q => (a q : ℂ)) p := by
    have : (fun q => ((2 * a q : ℝ) : ℂ)) = fun q => (2 : ℂ) * (a q : ℂ) := by
      funext q; push_cast; rfl
    rw [this, dzConformal_const_mul μ 2 (ComplexDiffAt.ofReal hd_a)]
  -- (I) Differentiate (L3) with dbarConformal μ and cancel E, Mp, Mm!
  have hEqI : dzConformal μ (dbarConformal μ T₁) p +
      (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
      (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
        (3 / 2 : ℂ) * ((Complex.normSq (L p) : ℂ) +
          ((Λ / 3 : ℝ) : ℂ) * (Real.exp (2 * a p) : ℂ)) * T₁ p := by
    rw [← dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ hT₁_2.1 hT₁_2.2]
    have hL3_fn : dzConformal μ T₁ =
        fun q => (3 / 2 : ℂ) * ((Real.exp (2 * a q) : ℂ) * Mp q) - A q * T₂ q := by
      funext q; rw [hL3_all q]; ring
    have hd1 : dbarConformal μ (dzConformal μ T₁) p =
        (3 / 2 : ℂ) * (dbarConformal μ (fun q => (Real.exp (2 * a q) : ℂ)) p * Mp p +
          (Real.exp (2 * a p) : ℂ) * dbarConformal μ Mp p) -
        (dbarConformal μ A p * T₂ p + A p * dbarConformal μ T₂ p) := by
      rw [hL3_fn,
        dbarConformal_sub μ ((ComplexDiffAt.const _ p).mul (hexp_2a_d.mul hMp_d)) (hA_d.mul hT₂_d),
        dbarConformal_const_mul μ (3 / 2 : ℂ) (hexp_2a_d.mul hMp_d),
        dbarConformal_mul μ hexp_2a_d hMp_d,
        dbarConformal_mul μ hA_d hT₂_d]
    rw [hd1, dbarConformal_exp_ofReal μ hd_2a, hdbar_2a, hL1, hB3_Azb, hL3, hL4]
    linear_combination (3 / 2 : ℂ) * T₁ p * hB5
  -- (II) Differentiate (L4) with dzConformal μ and cancel E, Mp, Mm!
  have hEqII : dzConformal μ (dbarConformal μ T₂) p +
      ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
      (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
        (3 / 2 : ℂ) * ((Complex.normSq (L p) : ℂ) +
          ((Λ / 3 : ℝ) : ℂ) * (Real.exp (2 * a p) : ℂ)) * T₂ p := by
    have hL4_fn : dbarConformal μ T₂ =
        fun q => (3 / 2 : ℂ) * ((Real.exp (2 * a q) : ℂ) * Mm q) - C q * T₁ q := by
      funext q; rw [hL4_all q]; ring
    have hd2 : dzConformal μ (dbarConformal μ T₂) p =
        (3 / 2 : ℂ) * (dzConformal μ (fun q => (Real.exp (2 * a q) : ℂ)) p * Mm p +
          (Real.exp (2 * a p) : ℂ) * dzConformal μ Mm p) -
        (dzConformal μ C p * T₁ p + C p * dzConformal μ T₁ p) := by
      rw [hL4_fn,
        dzConformal_sub μ ((ComplexDiffAt.const _ p).mul (hexp_2a_d.mul hMm_d)) (hC_d.mul hT₁_d),
        dzConformal_const_mul μ (3 / 2 : ℂ) (hexp_2a_d.mul hMm_d),
        dzConformal_mul μ hexp_2a_d hMm_d,
        dzConformal_mul μ hC_d hT₁_d]
    rw [hd2, dzConformal_exp_ofReal μ hd_2a, hdz_2a, hL2, hB3_Cz, hL3, hL4]
    linear_combination (3 / 2 : ℂ) * T₂ p * hB5
  exact ⟨hL1, hL2, hL3, hL4, hEqI, hEqII⟩

/-- 1D real exponential Grönwall invariance of zeros: if `f : ℝ → ℝ` is nonnegative and `C¹` on
`uIcc s₀ s₁` with `f'(t) = η(t) f(t)` for continuous `η`, then `f s₀ = 0 → f s₁ = 0`. -/
private theorem zero_propagation_1d_linear_ode
    {s₀ s₁ : ℝ} {f η : ℝ → ℝ}
    (hf_nn : ∀ t ∈ uIcc s₀ s₁, 0 ≤ f t)
    (hf_cont : ContinuousOn f (uIcc s₀ s₁))
    (hη_cont : ContinuousOn η (uIcc s₀ s₁))
    (hode : ∀ t ∈ uIcc s₀ s₁, HasDerivAt f (η t * f t) t)
    (hs₀ : f s₀ = 0) :
    f s₁ = 0 := by
  have hcomp : IsCompact (uIcc s₀ s₁) := isCompact_uIcc
  have hne : (uIcc s₀ s₁).Nonempty := nonempty_uIcc
  rcases hcomp.exists_isMaxOn hne hη_cont.abs with ⟨tm, htm, hMax⟩
  let M : ℝ := |η tm|
  rcases le_total s₀ s₁ with hle | hge
  · have huIcc : uIcc s₀ s₁ = Icc s₀ s₁ := uIcc_of_le hle
    let g : ℝ → ℝ := fun t => Real.exp (-M * t) * f t
    have hg_deriv : ∀ t ∈ uIcc s₀ s₁,
        HasDerivAt g (Real.exp (-M * t) * (η t - M) * f t) t := by
      intro t ht
      have h1 : HasDerivAt (fun r => -M * r) (-M * 1) t := (hasDerivAt_id t).const_mul (-M)
      rw [mul_one] at h1
      have h2 : HasDerivAt (fun r => Real.exp (-M * r)) (Real.exp (-M * t) * (-M)) t :=
        (Real.hasDerivAt_exp (-M * t)).comp t h1
      have h3 := h2.mul (hode t ht)
      convert h3 using 1; ring
    have hg'_cont : ContinuousOn (fun t => Real.exp (-M * t) * (η t - M) * f t) (uIcc s₀ s₁) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hη_cont.sub continuousOn_const)).mul hf_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (hg'_cont.intervalIntegrable)
    have hnonpos : ∫ t in s₀..s₁, Real.exp (-M * t) * (η t - M) * f t ≤ 0 := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_nonpos measurableSet_Ioc (fun t ht => ?_)
      have htU : t ∈ uIcc s₀ s₁ := by rw [huIcc]; exact Ioc_subset_Icc_self ht
      have hη_le : η t ≤ M := (le_abs_self (η t)).trans (hMax htU)
      have he : 0 ≤ Real.exp (-M * t) := (Real.exp_pos _).le
      have hf_le : 0 ≤ f t := hf_nn t htU
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he (by linarith)) hf_le
    have hgs₁_le : g s₁ ≤ g s₀ := by linarith
    dsimp only [g] at hgs₁_le
    rw [hs₀, mul_zero] at hgs₁_le
    have hgs₁_nn : 0 ≤ Real.exp (-M * s₁) * f s₁ :=
      mul_nonneg (Real.exp_pos _).le (hf_nn s₁ right_mem_uIcc)
    have hgs₁_zero : Real.exp (-M * s₁) * f s₁ = 0 := le_antisymm hgs₁_le hgs₁_nn
    exact (mul_eq_zero.mp hgs₁_zero).resolve_left (Real.exp_pos _).ne'
  · have huIcc : uIcc s₀ s₁ = Icc s₁ s₀ := uIcc_of_ge hge
    let g : ℝ → ℝ := fun t => Real.exp (M * t) * f t
    have hg_deriv : ∀ t ∈ uIcc s₁ s₀,
        HasDerivAt g (Real.exp (M * t) * (η t + M) * f t) t := by
      intro t ht
      have ht' : t ∈ uIcc s₀ s₁ := by rwa [uIcc_comm]
      have h1 : HasDerivAt (fun r => M * r) (M * 1) t := (hasDerivAt_id t).const_mul M
      rw [mul_one] at h1
      have h2 : HasDerivAt (fun r => Real.exp (M * r)) (Real.exp (M * t) * M) t :=
        (Real.hasDerivAt_exp (M * t)).comp t h1
      have h3 := h2.mul (hode t ht')
      convert h3 using 1; ring
    have hg'_cont : ContinuousOn (fun t => Real.exp (M * t) * (η t + M) * f t) (uIcc s₁ s₀) := by
      rw [uIcc_comm]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hη_cont.add continuousOn_const)).mul hf_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (hg'_cont.intervalIntegrable)
    have hnonneg : 0 ≤ ∫ t in s₁..s₀, Real.exp (M * t) * (η t + M) * f t := by
      rw [intervalIntegral.integral_of_le hge]
      refine setIntegral_nonneg measurableSet_Ioc (fun t ht => ?_)
      have htU : t ∈ uIcc s₀ s₁ := by rw [huIcc]; exact Ioc_subset_Icc_self ht
      have hη_ge : -M ≤ η t := by
        have habs : |η t| ≤ M := hMax htU
        exact (neg_le_of_abs_le habs)
      have he : 0 ≤ Real.exp (M * t) := (Real.exp_pos _).le
      have hf_le : 0 ≤ f t := hf_nn t htU
      exact mul_nonneg (mul_nonneg he (by linarith)) hf_le
    have hgs₁_le : g s₁ ≤ g s₀ := by linarith
    dsimp only [g] at hgs₁_le
    rw [hs₀, mul_zero] at hgs₁_le
    have hgs₁_nn : 0 ≤ Real.exp (M * s₁) * f s₁ :=
      mul_nonneg (Real.exp_pos _).le (hf_nn s₁ right_mem_uIcc)
    have hgs₁_zero : Real.exp (M * s₁) * f s₁ = 0 := le_antisymm hgs₁_le hgs₁_nn
    exact (mul_eq_zero.mp hgs₁_zero).resolve_left (Real.exp_pos _).ne'

/-- **Theorem 7B — Vanishing Frame Defects Force Everywhere Non-Vanishing `E ≠ 0` and Global
Mars–Simon Petrov Type D (`R₊ ≡ -1, R₋ ≡ -1, Q_C ≡ 1`)**:
On `(a₁, b₁) × (a₂, b₂)` (`μ ≠ 0`), if `T₁ ≡ 0` and `T₂ ≡ 0`, `(L3)–(L4)` and `(B1)` hold with
continuous `A, C, L` and `C¹` `E`, and `E p₀ ≠ 0` at even a single point `p₀ ∈ (a₁, b₁) × (a₂, b₂)`
(guaranteed unconditionally for `Λ > 0` by Theorem 2's `∫_D e^{2a} Re E = (Λ / 3) ∫_D e^{2a} > 0`
or Theorem 5(1)'s `E(z₀) ≥ Λ / 3 > 0` at the zero of `A`), then at **every** point
`p ∈ (a₁, b₁) × (a₂, b₂)`:
`Mp p = 0`, `Mm p = 0`, **`E p ≠ 0`**, `Np p / E p = -1`, `Nm p / E p = -1`, and
`(Np p / E p) * (Nm p / E p) = 1`. -/
theorem theorem7_zero_defects_imply_nonvanishing_weyl_and_typeD
    {μ a₁ b₁ a₂ b₂ : ℝ} (hμ : μ ≠ 0)
    {a : OrbitPlane → ℝ} {E Np Nm A C L T₁ T₂ Mp Mm : OrbitPlane → ℂ}
    (hE_re : ContDiffOn ℝ 1 (fun q => (E q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hE_im : ContDiffOn ℝ 1 (fun q => (E q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hA_c : ContinuousOn A (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hC_c : ContinuousOn C (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hL_c : ContinuousOn L (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hT₁_zero : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, T₁ p = 0)
    (hT₂_zero : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, T₂ p = 0)
    (hMp_def : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mp p = Np p + E p)
    (hMm_def : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mm p = Nm p + E p)
    (hL3 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p)
    (hL4 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p)
    (hB1_z : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p))
    (hB1_zb : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p))
    (hExistsNe : ∃ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, E p₀ ≠ 0) :
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1 := by
  let Ω := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  -- Step 1: dz T₁ = 0 and dbar T₂ = 0 on open Ω, forcing Mp = 0 and Mm = 0:
  have hMp_zero : ∀ q ∈ Ω, Mp q = 0 := by
    intro q hq
    have hdz0 : dzConformal μ T₁ q = 0 := by
      have hre_ev : (fun r => (T₁ r).re) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hO.mem_nhds hq] with r hr; simp [hT₁_zero r hr]
      have him_ev : (fun r => (T₁ r).im) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hO.mem_nhds hq] with r hr; simp [hT₁_zero r hr]
      apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
      · rw [dzConformal_re]
        unfold dxConformal dyConformal
        rw [directional_congr (directions 0) hre_ev, directional_congr (directions 1) him_ev,
          directional_const, directional_const]; ring
      · rw [dzConformal_im]
        unfold dxConformal dyConformal
        rw [directional_congr (directions 0) him_ev, directional_congr (directions 1) hre_ev,
          directional_const, directional_const]; ring
    have hl := hL3 q hq
    rw [hdz0, hT₂_zero q hq, mul_zero, sub_zero] at hl
    have hc_ne : (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast (Real.exp_pos _).ne')
    exact (mul_eq_zero.mp hl.symm).resolve_left hc_ne
  have hMm_zero : ∀ q ∈ Ω, Mm q = 0 := by
    intro q hq
    have hdbar0 : dbarConformal μ T₂ q = 0 := by
      have hre_ev : (fun r => (T₂ r).re) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hO.mem_nhds hq] with r hr; simp [hT₂_zero r hr]
      have him_ev : (fun r => (T₂ r).im) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hO.mem_nhds hq] with r hr; simp [hT₂_zero r hr]
      apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
      · rw [dbarConformal_re]
        unfold dxConformal dyConformal
        rw [directional_congr (directions 0) hre_ev, directional_congr (directions 1) him_ev,
          directional_const, directional_const]; ring
      · rw [dbarConformal_im]
        unfold dxConformal dyConformal
        rw [directional_congr (directions 0) him_ev, directional_congr (directions 1) hre_ev,
          directional_const, directional_const]; ring
    have hl := hL4 q hq
    rw [hdbar0, hT₁_zero q hq, mul_zero, sub_zero] at hl
    have hc_ne : (3 / 2 : ℂ) * (Real.exp (2 * a q) : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast (Real.exp_pos _).ne')
    exact (mul_eq_zero.mp hl.symm).resolve_left hc_ne
  -- Step 2: Homogeneous linear gradient ODE for ‖E‖²:
  let ηx : OrbitPlane → ℝ := fun q =>
    2 * ((μ : ℂ) * (-(3 / 2 : ℂ)) * (C q + L q + A q + starRingEnd ℂ (L q))).re
  let ηy : OrbitPlane → ℝ := fun q =>
    2 * (Complex.I * (-(3 / 2 : ℂ)) * (C q + L q - A q - starRingEnd ℂ (L q))).re
  have hηx_c : ContinuousOn ηx Ω := by
    dsimp only [ηx]
    have h1 : ContinuousOn (fun q => (μ : ℂ) * (-(3 / 2 : ℂ)) *
        (C q + L q + A q + starRingEnd ℂ (L q))) Ω :=
      continuousOn_const.mul (((hC_c.add hL_c).add hA_c).add
        (Complex.continuous_conj.comp_continuousOn hL_c))
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1)
  have hηy_c : ContinuousOn ηy Ω := by
    dsimp only [ηy]
    have h1 : ContinuousOn (fun q => Complex.I * (-(3 / 2 : ℂ)) *
        (C q + L q - A q - starRingEnd ℂ (L q))) Ω :=
      continuousOn_const.mul (((hC_c.add hL_c).sub hA_c).sub
        (Complex.continuous_conj.comp_continuousOn hL_c))
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1)
  have hdx_normSq : ∀ q ∈ Ω,
      dxConformal (fun r => Complex.normSq (E r)) q = ηx q * Complex.normSq (E q) := by
    intro q hq
    have hdre : DifferentiableAt ℝ (fun r => (E r).re) q :=
      (hE_re.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hdim : DifferentiableAt ℝ (fun r => (E r).im) q :=
      (hE_im.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hNp_eq : Np q = -E q := by
      have hm := hMp_def q hq; rw [hMp_zero q hq] at hm; linear_combination -hm
    have hNm_eq : Nm q = -E q := by
      have hm := hMm_def q hq; rw [hMm_zero q hq] at hm; linear_combination -hm
    have hsum : (μ : ℂ) * (dzConformal μ E q + dbarConformal μ E q) =
        ((μ : ℂ) * (-(3 / 2 : ℂ)) * (C q + L q + A q + starRingEnd ℂ (L q))) * E q := by
      rw [hB1_z q hq, hB1_zb q hq, hNp_eq, hNm_eq]; ring
    have hsum_lhs : (μ : ℂ) * (dzConformal μ E q + dbarConformal μ E q) =
        (dxConformal (fun r => (E r).re) q : ℂ) +
          Complex.I * (dxConformal (fun r => (E r).im) q : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re, Complex.add_re, Complex.add_im,
          dzConformal_re, dzConformal_im, dbarConformal_re, dbarConformal_im]
        field_simp [hμ]; ring
      · simp [Complex.mul_im, Complex.add_re, Complex.add_im,
          dzConformal_re, dzConformal_im, dbarConformal_re, dbarConformal_im]
        field_simp [hμ]; ring
    rw [hsum_lhs] at hsum
    have hre_dx : dxConformal (fun r => (E r).re) q =
        (((μ : ℂ) * (-(3 / 2 : ℂ)) * (C q + L q + A q + starRingEnd ℂ (L q))) * E q).re := by
      have := congrArg Complex.re hsum; simpa using this
    have him_dx : dxConformal (fun r => (E r).im) q =
        (((μ : ℂ) * (-(3 / 2 : ℂ)) * (C q + L q + A q + starRingEnd ℂ (L q))) * E q).im := by
      have := congrArg Complex.im hsum; simpa using this
    have hnorm_fn : (fun r => Complex.normSq (E r)) =
        fun r => (E r).re * (E r).re + (E r).im * (E r).im := by
      funext r; exact Complex.normSq_apply (E r)
    rw [hnorm_fn]
    unfold dxConformal at hre_dx him_dx ⊢
    rw [directional_add_real (directions 0) (hdre.fun_mul hdre) (hdim.fun_mul hdim),
      directional_mul_real (directions 0) hdre hdre,
      directional_mul_real (directions 0) hdim hdim, hre_dx, him_dx]
    dsimp only [ηx]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hdy_normSq : ∀ q ∈ Ω,
      dyConformal (fun r => Complex.normSq (E r)) q = ηy q * Complex.normSq (E q) := by
    intro q hq
    have hdre : DifferentiableAt ℝ (fun r => (E r).re) q :=
      (hE_re.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hdim : DifferentiableAt ℝ (fun r => (E r).im) q :=
      (hE_im.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hNp_eq : Np q = -E q := by
      have hm := hMp_def q hq; rw [hMp_zero q hq] at hm; linear_combination -hm
    have hNm_eq : Nm q = -E q := by
      have hm := hMm_def q hq; rw [hMm_zero q hq] at hm; linear_combination -hm
    have hdiff : Complex.I * (dzConformal μ E q - dbarConformal μ E q) =
        (Complex.I * (-(3 / 2 : ℂ)) * (C q + L q - A q - starRingEnd ℂ (L q))) * E q := by
      rw [hB1_z q hq, hB1_zb q hq, hNp_eq, hNm_eq]; ring
    have hdiff_lhs : Complex.I * (dzConformal μ E q - dbarConformal μ E q) =
        (dyConformal (fun r => (E r).re) q : ℂ) +
          Complex.I * (dyConformal (fun r => (E r).im) q : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re, Complex.sub_re, Complex.sub_im,
          dzConformal_re, dzConformal_im, dbarConformal_re, dbarConformal_im]; ring
      · simp [Complex.mul_im, Complex.sub_re, Complex.sub_im,
          dzConformal_re, dzConformal_im, dbarConformal_re, dbarConformal_im]; ring
    rw [hdiff_lhs] at hdiff
    have hre_dy : dyConformal (fun r => (E r).re) q =
        ((Complex.I * (-(3 / 2 : ℂ)) * (C q + L q - A q - starRingEnd ℂ (L q))) * E q).re := by
      have := congrArg Complex.re hdiff; simpa using this
    have him_dy : dyConformal (fun r => (E r).im) q =
        ((Complex.I * (-(3 / 2 : ℂ)) * (C q + L q - A q - starRingEnd ℂ (L q))) * E q).im := by
      have := congrArg Complex.im hdiff; simpa using this
    have hnorm_fn : (fun r => Complex.normSq (E r)) =
        fun r => (E r).re * (E r).re + (E r).im * (E r).im := by
      funext r; exact Complex.normSq_apply (E r)
    rw [hnorm_fn]
    unfold dyConformal at hre_dy him_dy ⊢
    rw [directional_add_real (directions 1) (hdre.fun_mul hdre) (hdim.fun_mul hdim),
      directional_mul_real (directions 1) hdre hdre,
      directional_mul_real (directions 1) hdim hdim, hre_dy, him_dy]
    dsimp only [ηy]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  -- Step 3: Propagate E ≠ 0 from p₀ to every p ∈ Ω along x then y:
  rcases hExistsNe with ⟨p₀, hp₀, hEp₀_ne⟩
  have hnorm_c : ContinuousOn (fun r => Complex.normSq (E r)) Ω := by
    have hfn : (fun r => Complex.normSq (E r)) =
        fun r => (E r).re * (E r).re + (E r).im * (E r).im := by
      funext r; exact Complex.normSq_apply (E r)
    rw [hfn]
    exact (hE_re.continuousOn.mul hE_re.continuousOn).add
      (hE_im.continuousOn.mul hE_im.continuousOn)
  intro p hp
  have hEp_ne : E p ≠ 0 := by
    intro hEp0
    have hnorm_p0 : Complex.normSq (E p) = 0 := by simp [hEp0]
    -- First propagate zero along y from (p.1, p.2) to (p.1, p₀.2):
    have hy_sub : ∀ t ∈ uIcc p.2 p₀.2, (p.1, t) ∈ Ω := by
      intro t ht
      refine ⟨hp.1, ?_⟩
      exact ⟨lt_of_lt_of_le (lt_min hp.2.1 hp₀.2.1) (by
        rcases le_total p.2 p₀.2 with h | h
        · rw [uIcc_of_le h] at ht; linarith [ht.1, min_le_left p.2 p₀.2]
        · rw [uIcc_of_ge h] at ht; linarith [ht.1, min_le_right p.2 p₀.2]),
        lt_of_le_of_lt (by
          rcases le_total p.2 p₀.2 with h | h
          · rw [uIcc_of_le h] at ht; linarith [ht.2, le_max_right p.2 p₀.2]
          · rw [uIcc_of_ge h] at ht; linarith [ht.2, le_max_left p.2 p₀.2])
          (max_lt hp.2.2 hp₀.2.2)⟩
    have hmid0 : Complex.normSq (E (p.1, p₀.2)) = 0 := by
      refine zero_propagation_1d_linear_ode
        (f := fun t => Complex.normSq (E (p.1, t)))
        (η := fun t => ηy (p.1, t))
        (fun t _ => Complex.normSq_nonneg _)
        (hnorm_c.comp (continuous_const.prodMk continuous_id).continuousOn hy_sub)
        (hηy_c.comp (continuous_const.prodMk continuous_id).continuousOn hy_sub)
        (fun t ht => ?_) hnorm_p0
      have hqt := hy_sub t ht
      have hdre : DifferentiableAt ℝ (fun r => (E r).re) (p.1, t) :=
        (hE_re.contDiffAt (hO.mem_nhds hqt)).differentiableAt (by decide)
      have hdim : DifferentiableAt ℝ (fun r => (E r).im) (p.1, t) :=
        (hE_im.contDiffAt (hO.mem_nhds hqt)).differentiableAt (by decide)
      have hdiff_norm : DifferentiableAt ℝ (fun r => Complex.normSq (E r)) (p.1, t) := by
        have hfn : (fun r => Complex.normSq (E r)) =
            fun r => (E r).re * (E r).re + (E r).im * (E r).im := by
          funext r; exact Complex.normSq_apply (E r)
        rw [hfn]; exact (hdre.fun_mul hdre).fun_add (hdim.fun_mul hdim)
      have hsl := hasDerivAt_slice_second hdiff_norm
      change HasDerivAt (fun s => Complex.normSq (E (p.1, s)))
        (dyConformal (fun r => Complex.normSq (E r)) (p.1, t)) t at hsl
      rw [hdy_normSq (p.1, t) hqt] at hsl
      exact hsl
    -- Next propagate zero along x from (p.1, p₀.2) to (p₀.1, p₀.2) = p₀:
    have hx_sub : ∀ t ∈ uIcc p.1 p₀.1, (t, p₀.2) ∈ Ω := by
      intro t ht
      refine ⟨?_, hp₀.2⟩
      exact ⟨lt_of_lt_of_le (lt_min hp.1.1 hp₀.1.1) (by
        rcases le_total p.1 p₀.1 with h | h
        · rw [uIcc_of_le h] at ht; linarith [ht.1, min_le_left p.1 p₀.1]
        · rw [uIcc_of_ge h] at ht; linarith [ht.1, min_le_right p.1 p₀.1]),
        lt_of_le_of_lt (by
          rcases le_total p.1 p₀.1 with h | h
          · rw [uIcc_of_le h] at ht; linarith [ht.2, le_max_right p.1 p₀.1]
          · rw [uIcc_of_ge h] at ht; linarith [ht.2, le_max_left p.1 p₀.1])
          (max_lt hp.1.2 hp₀.1.2)⟩
    have hp₀_zero : Complex.normSq (E (p₀.1, p₀.2)) = 0 := by
      refine zero_propagation_1d_linear_ode
        (f := fun t => Complex.normSq (E (t, p₀.2)))
        (η := fun t => ηx (t, p₀.2))
        (fun t _ => Complex.normSq_nonneg _)
        (hnorm_c.comp (continuous_id.prodMk continuous_const).continuousOn hx_sub)
        (hηx_c.comp (continuous_id.prodMk continuous_const).continuousOn hx_sub)
        (fun t ht => ?_) hmid0
      have hqt := hx_sub t ht
      have hdre : DifferentiableAt ℝ (fun r => (E r).re) (t, p₀.2) :=
        (hE_re.contDiffAt (hO.mem_nhds hqt)).differentiableAt (by decide)
      have hdim : DifferentiableAt ℝ (fun r => (E r).im) (t, p₀.2) :=
        (hE_im.contDiffAt (hO.mem_nhds hqt)).differentiableAt (by decide)
      have hdiff_norm : DifferentiableAt ℝ (fun r => Complex.normSq (E r)) (t, p₀.2) := by
        have hfn : (fun r => Complex.normSq (E r)) =
            fun r => (E r).re * (E r).re + (E r).im * (E r).im := by
          funext r; exact Complex.normSq_apply (E r)
        rw [hfn]; exact (hdre.fun_mul hdre).fun_add (hdim.fun_mul hdim)
      have hsl := hasDerivAt_slice_first hdiff_norm
      change HasDerivAt (fun s => Complex.normSq (E (s, p₀.2)))
        (dxConformal (fun r => Complex.normSq (E r)) (t, p₀.2)) t at hsl
      rw [hdx_normSq (t, p₀.2) hqt] at hsl
      exact hsl
    exact hEp₀_ne (Complex.normSq_eq_zero.mp hp₀_zero)
  have hNp_eq : Np p = -E p := by
    have hm := hMp_def p hp; rw [hMp_zero p hp] at hm; linear_combination -hm
  have hNm_eq : Nm p = -E p := by
    have hm := hMm_def p hp; rw [hMm_zero p hp] at hm; linear_combination -hm
  have hRp : Np p / E p = -1 := by rw [hNp_eq, neg_div, div_self hEp_ne]
  have hRm : Nm p / E p = -1 := by rw [hNm_eq, neg_div, div_self hEp_ne]
  refine ⟨hMp_zero p hp, hMm_zero p hp, hEp_ne, hRp, hRm, ?_⟩
  rw [hRp, hRm]; ring

/-! ### 4. Theorems 8–10, 11-Barrier, 12, & 17 — `Ω`-Shifted & Four-Current Coercivity and Universal Hyperbolic Bounds -/

theorem dzConformal_sqrt_ofReal (μ : ℝ) {ρ : OrbitPlane → ℝ} {p : OrbitPlane}
    (hρ : DifferentiableAt ℝ ρ p) (hpos : 0 < ρ p) :
    dzConformal μ (fun q => (Real.sqrt (ρ q) : ℂ)) p =
      (1 / 2 : ℂ) * (Real.sqrt (ρ p) : ℂ) *
        (dzConformal μ (fun q => (ρ q : ℂ)) p / (ρ p : ℂ)) := by
  rw [dzConformal_ofReal, dzConformal_ofReal]
  have hsq : Real.sqrt (ρ p) ^ 2 = ρ p := Real.sq_sqrt hpos.le
  have hsne : (Real.sqrt (ρ p) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hρne : (ρ p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsqC : (Real.sqrt (ρ p) : ℂ) ^ 2 = (ρ p : ℂ) := by exact_mod_cast hsq
  have hdx : dxConformal (fun q => Real.sqrt (ρ q)) p =
      dxConformal ρ p / (2 * Real.sqrt (ρ p)) := dir_sqrt_fd (directions 0) hρ hpos
  have hdy : dyConformal (fun q => Real.sqrt (ρ q)) p =
      dyConformal ρ p / (2 * Real.sqrt (ρ p)) := dir_sqrt_fd (directions 1) hρ hpos
  rw [hdx, hdy]
  push_cast
  field_simp [hsne, hρne]
  rw [hsqC]
  ring

private theorem complexDiffAt_dz_of_c2 (μ : ℝ) {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hre : ContDiffAt ℝ 2 (fun q => (F q).re) p)
    (him : ContDiffAt ℝ 2 (fun q => (F q).im) p) :
    ComplexDiffAt (dzConformal μ F) p := by
  have hdx_re : DifferentiableAt ℝ (dxConformal (fun q => (F q).re)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hre).differentiableAt (by decide)
  have hdy_re : DifferentiableAt ℝ (dyConformal (fun q => (F q).re)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hre).differentiableAt (by decide)
  have hdx_im : DifferentiableAt ℝ (dxConformal (fun q => (F q).im)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) him).differentiableAt (by decide)
  have hdy_im : DifferentiableAt ℝ (dyConformal (fun q => (F q).im)) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) him).differentiableAt (by decide)
  refine ⟨?_, ?_⟩
  · have : (fun q => (dzConformal μ F q).re) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).re) q +
          dyConformal (fun r => (F r).im) q) := funext (dzConformal_re μ F)
    rw [this]
    exact (differentiableAt_const _).fun_mul (((differentiableAt_const _).fun_mul hdx_re).fun_add hdy_im)
  · have : (fun q => (dzConformal μ F q).im) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).im) q -
          dyConformal (fun r => (F r).re) q) := funext (dzConformal_im μ F)
    rw [this]
    exact (differentiableAt_const _).fun_mul (((differentiableAt_const _).fun_mul hdx_im).fun_sub hdy_re)

private theorem complexDiffAt_dbar_of_c2 (μ : ℝ) {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hre : ContDiffAt ℝ 2 (fun q => (F q).re) p)
    (him : ContDiffAt ℝ 2 (fun q => (F q).im) p) :
    ComplexDiffAt (dbarConformal μ F) p := by
  have h := (complexDiffAt_dz_of_c2 μ (F := fun q => starRingEnd ℂ (F q))
    (by simpa [Complex.conj_re] using hre)
    (by simpa [Complex.conj_im] using him.neg)).conj
  have heq : (fun q => starRingEnd ℂ (dzConformal μ (fun r => starRingEnd ℂ (F r)) q)) =
      dbarConformal μ F := by
    funext q; rw [dzConformal_conj, starRingEnd_self_apply]
  rwa [heq] at h

/-- Real part `(dbarConformal μ F p).re` equals the 2D `weightedDivergence` with weights
`((1/2) μ⁻¹, -(1/2))` and vector `(Re F, Im F)`. -/
theorem dbarConformal_re_eq_weightedDivergence
    (μ : ℝ) {F : OrbitPlane → ℂ} {p : OrbitPlane} (hF : ComplexDiffAt F p) :
    (dbarConformal μ F p).re =
      weightedDivergence directions (dbarRealFluxWeights μ) (complexReImVec F) p := by
  rw [dbarConformal_re]
  unfold weightedDivergence dbarRealFluxWeights complexReImVec dxConformal dyConformal
  rw [Fin.sum_univ_two]
  simp only [smul_eq_mul]
  rw [directional_mul_real (directions 0) (differentiableAt_const _) hF.1,
    directional_mul_real (directions 1) (differentiableAt_const _) hF.2,
    directional_const, directional_const]
  ring

/-- Real part `(dbarConformal μ J₁ p + dzConformal μ J₂ p).re` equals the 2D `weightedDivergence`
of `fourCurrentCombinedVec J₁ J₂ = complexReImVec (J₁ + conj J₂)`. -/
theorem dbar_dz_re_eq_weightedDivergence
    (μ : ℝ) {J₁ J₂ : OrbitPlane → ℂ} {p : OrbitPlane}
    (hJ₁ : ComplexDiffAt J₁ p) (hJ₂ : ComplexDiffAt J₂ p) :
    (dbarConformal μ J₁ p + dzConformal μ J₂ p).re =
      weightedDivergence directions (dbarRealFluxWeights μ) (fourCurrentCombinedVec J₁ J₂) p := by
  unfold fourCurrentCombinedVec
  rw [← dbarConformal_re_eq_weightedDivergence μ (hJ₁.add hJ₂.conj),
    dbarConformal_add μ hJ₁ hJ₂.conj, dbarConformal_conj]
  simp [Complex.add_re, Complex.conj_re]

/-- General `Real.sqrt`-free rational `2 × 2` Hermitian coercivity lemma:
whenever `0 < K11`, `0 < K22`, and `‖K12‖² < K11 * K22`, setting
`c := (K11 * K22 - ‖K12‖²) / (K11 + K22) > 0` gives
`c (‖u₁‖² + ‖u₂‖²) ≤ K11 ‖u₁‖² + K22 ‖u₂‖² + 2 Re(K12 conj(u₁) u₂)` for all `u₁, u₂ ∈ ℂ`. -/
theorem hermitian_2x2_coercive_of_pos_det
    {K11 K22 : ℝ} {K12 : ℂ}
    (hK11 : 0 < K11) (hK22 : 0 < K22) (hDet : Complex.normSq K12 < K11 * K22) :
    let c := (K11 * K22 - Complex.normSq K12) / (K11 + K22)
    0 < c ∧
    ∀ u1 u2 : ℂ,
      c * (Complex.normSq u1 + Complex.normSq u2) ≤
        K11 * Complex.normSq u1 + K22 * Complex.normSq u2 +
          2 * (K12 * starRingEnd ℂ u1 * u2).re := by
  dsimp only
  set c := (K11 * K22 - Complex.normSq K12) / (K11 + K22)
  have hsum : 0 < K11 + K22 := by linarith
  have hc_pos : 0 < c := div_pos (by linarith) hsum
  have hK11_sub : 0 < K11 - c := by
    dsimp only [c]
    rw [sub_pos, div_lt_iff₀ hsum]
    nlinarith [Complex.normSq_nonneg K12]
  have hdet_sub : (K11 - c) * (K22 - c) - Complex.normSq K12 = c ^ 2 := by
    dsimp only [c]
    field_simp [hsum.ne']
    ring
  refine ⟨hc_pos, fun u1 u2 => ?_⟩
  have hid :
      (K11 - c) *
        ((K11 * Complex.normSq u1 + K22 * Complex.normSq u2 +
            2 * (K12 * starRingEnd ℂ u1 * u2).re) -
          c * (Complex.normSq u1 + Complex.normSq u2)) =
      Complex.normSq (((K11 - c : ℝ) : ℂ) * u1 + K12 * u2) +
        ((K11 - c) * (K22 - c) - Complex.normSq K12) * Complex.normSq u2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hdet_sub] at hid
  have hrhs_nn :
      0 ≤ Complex.normSq (((K11 - c : ℝ) : ℂ) * u1 + K12 * u2) +
        c ^ 2 * Complex.normSq u2 :=
    add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (sq_nonneg c) (Complex.normSq_nonneg u2))
  nlinarith

/-- Fixed-margin `Real.sqrt`-free `2 × 2` Hermitian coercivity criterion:
whenever `c < K11` and `‖K12‖² ≤ (K11 - c) * (K22 - c)`,
`c (‖u₁‖² + ‖u₂‖²) ≤ K11 ‖u₁‖² + K22 ‖u₂‖² + 2 Re(K12 conj(u₁) u₂)` for all `u₁, u₂ ∈ ℂ`. -/
theorem hermitian_2x2_coercive_of_margin
    {K11 K22 c : ℝ} {K12 : ℂ}
    (hK11 : c < K11) (hDet : Complex.normSq K12 ≤ (K11 - c) * (K22 - c))
    (u1 u2 : ℂ) :
    c * (Complex.normSq u1 + Complex.normSq u2) ≤
      K11 * Complex.normSq u1 + K22 * Complex.normSq u2 +
        2 * (K12 * starRingEnd ℂ u1 * u2).re := by
  have hid :
      (K11 - c) *
        ((K11 * Complex.normSq u1 + K22 * Complex.normSq u2 +
            2 * (K12 * starRingEnd ℂ u1 * u2).re) -
          c * (Complex.normSq u1 + Complex.normSq u2)) =
      Complex.normSq (((K11 - c : ℝ) : ℂ) * u1 + K12 * u2) +
        ((K11 - c) * (K22 - c) - Complex.normSq K12) * Complex.normSq u2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrhs_nn :
      0 ≤ Complex.normSq (((K11 - c : ℝ) : ℂ) * u1 + K12 * u2) +
        ((K11 - c) * (K22 - c) - Complex.normSq K12) * Complex.normSq u2 :=
    add_nonneg (Complex.normSq_nonneg _)
      (mul_nonneg (by linarith) (Complex.normSq_nonneg u2))
  have hpos : 0 < K11 - c := by linarith
  nlinarith

/-- **Exact `λ`-Canceling `Ω`-Shifted Divergence Square-Completion Identity**:
On every `C²` solution `(T₁, T₂)` of the `E`-free linear elliptic frame-defect system `(I)–(II)`
with `0 < ρ p` and `∂̄_μ ρ = ρ L̄`, the `Ω`-shifted complex flux `frameDefectFluxOmega` satisfies
`Re(∂̄_μ F_Ω) = √ρ (‖p₁ + α₁‖² + ‖p₂ + α₂‖² + K₁₁(Ω) ‖u₁‖² + K₂₂(Ω) ‖u₂‖² + 2 Re(K₁₂(Ω) ū₁ u₂))`,
where `e^{±λ}` and `∂_μ λ` cancel identically from `K(Ω)`. -/
theorem dbar_frameDefectFluxOmega_re_eq_squares
    (μ : ℝ) {ρ lam n2 : OrbitPlane → ℝ}
    {L Sz jz beta A C T₁ T₂ Ω : OrbitPlane → ℂ} {p : OrbitPlane}
    (hρ_pos : 0 < ρ p)
    (hd_rho : DifferentiableAt ℝ ρ p)
    (hd_lam : DifferentiableAt ℝ lam p)
    (hT₁_2 : ContDiffAt ℝ 2 (fun q => (T₁ q).re) p ∧ ContDiffAt ℝ 2 (fun q => (T₁ q).im) p)
    (hT₂_2 : ContDiffAt ℝ 2 (fun q => (T₂ q).re) p ∧ ContDiffAt ℝ 2 (fun q => (T₂ q).im) p)
    (hΩ_d : ComplexDiffAt Ω p)
    (hdbar_rho : dbarConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * starRingEnd ℂ (L p))
    (hbeta : beta p = Complex.I * jz p + dzConformal μ (fun q => (lam q : ℂ)) p)
    (hA : A p = (Real.exp (-lam p) : ℂ) * (Sz p + Complex.I * jz p))
    (hC : C p = (Real.exp (lam p) : ℂ) * (starRingEnd ℂ (Sz p) + Complex.I * starRingEnd ℂ (jz p)))
    (hEqI : dzConformal μ (dbarConformal μ T₁) p +
        (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
      (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p)
    (hEqII : dzConformal μ (dbarConformal μ T₂) p +
        ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
      (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) :
    let u₁ := (Real.exp (lam p / 2) : ℂ) * T₁ p
    let u₂ := (Real.exp (-(lam p / 2)) : ℂ) * T₂ p
    let p₁ := (Real.exp (lam p / 2) : ℂ) * dzConformal μ T₁ p
    let p₂ := (Real.exp (-(lam p / 2)) : ℂ) * dbarConformal μ T₂ p
    let α₁ := (1 / 2 : ℂ) * (-Complex.I * jz p * u₁ +
      ((1 / 2 : ℂ) * (Sz p - Complex.I * jz p) + Ω p) * u₂)
    let α₂ := (1 / 2 : ℂ) * (-Complex.I * starRingEnd ℂ (jz p) * u₂ +
      ((1 / 2 : ℂ) * (starRingEnd ℂ (Sz p) - Complex.I * starRingEnd ℂ (jz p)) +
        starRingEnd ℂ (Ω p)) * u₁)
    (dbarConformal μ (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω) p).re =
      Real.sqrt (ρ p) *
        (Complex.normSq (p₁ + α₁) + Complex.normSq (p₂ + α₂) +
          frameDefectHermitianK11 (n2 p) (Sz p) (jz p) (Ω p) * Complex.normSq u₁ +
          frameDefectHermitianK22 (n2 p) (Sz p) (jz p) (Ω p) * Complex.normSq u₂ +
          2 * (frameDefectHermitianK12 (L p) (Sz p) (jz p) (Ω p) (dbarConformal μ Ω p) *
            starRingEnd ℂ u₁ * u₂).re) := by
  dsimp only
  have hT₁_d : ComplexDiffAt T₁ p :=
    ⟨hT₁_2.1.differentiableAt (by decide), hT₁_2.2.differentiableAt (by decide)⟩
  have hT₂_d : ComplexDiffAt T₂ p :=
    ⟨hT₂_2.1.differentiableAt (by decide), hT₂_2.2.differentiableAt (by decide)⟩
  have hdzT₁_d : ComplexDiffAt (dzConformal μ T₁) p :=
    complexDiffAt_dz_of_c2 μ hT₁_2.1 hT₁_2.2
  have hdbarT₂_d : ComplexDiffAt (dbarConformal μ T₂) p :=
    complexDiffAt_dbar_of_c2 μ hT₂_2.1 hT₂_2.2
  have hdz_cT₂_eq : (fun q => dzConformal μ (fun r => starRingEnd ℂ (T₂ r)) q) =
      fun q => starRingEnd ℂ (dbarConformal μ T₂ q) := funext (dzConformal_conj μ T₂)
  have hsqrt_d : ComplexDiffAt (fun q => (Real.sqrt (ρ q) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.hasDerivAt_sqrt hρ_pos.ne').comp_hasFDerivAt p
      hd_rho.hasFDerivAt).differentiableAt
  have hepl_d : ComplexDiffAt (fun q => (Real.exp (lam q) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp p hd_lam)
  have henl_d : ComplexDiffAt (fun q => (Real.exp (-lam q) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp p hd_lam.fun_neg)
  have hρ_ne : (ρ p : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
  have hdbar_sqrt : dbarConformal μ (fun q => (Real.sqrt (ρ q) : ℂ)) p =
      (1 / 2 : ℂ) * (Real.sqrt (ρ p) : ℂ) * starRingEnd ℂ (L p) := by
    rw [dbarConformal_sqrt_ofReal μ hd_rho hρ_pos, hdbar_rho, mul_div_cancel_left₀ _ hρ_ne]
  have hdbar_nlam : dbarConformal μ (fun q => ((-lam q : ℝ) : ℂ)) p =
      -dbarConformal μ (fun q => (lam q : ℂ)) p := by
    have : (fun q => ((-lam q : ℝ) : ℂ)) = fun q => -(lam q : ℂ) := by funext q; push_cast; rfl
    rw [this, dbarConformal_neg]
  have hEqI' : dbarConformal μ (dzConformal μ T₁) p =
      -(starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p := by
    rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ hT₁_2.1 hT₁_2.2]
    linear_combination hEqI
  have hEqII' : dbarConformal μ (fun q => starRingEnd ℂ (dbarConformal μ T₂ q)) p =
      starRingEnd ℂ (-((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) := by
    rw [dbarConformal_conj]
    congr 1
    linear_combination hEqII
  have hF_eq : frameDefectFluxOmega μ ρ lam T₁ T₂ Ω =
      fun q => (Real.sqrt (ρ q) : ℂ) *
        (((Real.exp (lam q) : ℂ) * starRingEnd ℂ (T₁ q)) * dzConformal μ T₁ q +
          ((Real.exp (-lam q) : ℂ) * T₂ q) * starRingEnd ℂ (dbarConformal μ T₂ q) +
          (Ω q * starRingEnd ℂ (T₁ q)) * T₂ q) := by
    funext q; unfold frameDefectFluxOmega; rw [dzConformal_conj]
  rw [hF_eq,
    dbarConformal_mul μ hsqrt_d
      ((((hepl_d.mul hT₁_d.conj).mul hdzT₁_d).add ((henl_d.mul hT₂_d).mul hdbarT₂_d.conj)).add
        ((hΩ_d.mul hT₁_d.conj).mul hT₂_d)),
    hdbar_sqrt,
    dbarConformal_add μ
      (((hepl_d.mul hT₁_d.conj).mul hdzT₁_d).add ((henl_d.mul hT₂_d).mul hdbarT₂_d.conj))
      ((hΩ_d.mul hT₁_d.conj).mul hT₂_d),
    dbarConformal_add μ
      ((hepl_d.mul hT₁_d.conj).mul hdzT₁_d)
      ((henl_d.mul hT₂_d).mul hdbarT₂_d.conj),
    dbarConformal_mul μ (hepl_d.mul hT₁_d.conj) hdzT₁_d,
    dbarConformal_mul μ hepl_d hT₁_d.conj,
    dbarConformal_mul μ (henl_d.mul hT₂_d) hdbarT₂_d.conj,
    dbarConformal_mul μ henl_d hT₂_d,
    dbarConformal_mul μ (hΩ_d.mul hT₁_d.conj) hT₂_d,
    dbarConformal_mul μ hΩ_d hT₁_d.conj,
    dbarConformal_exp_ofReal μ hd_lam,
    dbarConformal_exp_ofReal μ hd_lam.fun_neg,
    hdbar_nlam,
    dbarConformal_conj μ T₁,
    hEqI', hEqII', hbeta, hA, hC]
  have hdz_lam_conj : starRingEnd ℂ (dzConformal μ (fun q => (lam q : ℂ)) p) =
      dbarConformal μ (fun q => (lam q : ℂ)) p := by
    rw [← dbarConformal_conj]
    have hc : (fun q => starRingEnd ℂ ((lam q : ℂ))) = fun q => (lam q : ℂ) :=
      funext fun q => Complex.conj_ofReal (lam q)
    rw [hc]
  simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply, hdz_lam_conj]
  set eR : ℝ := Real.exp (lam p / 2)
  have heR_ne : eR ≠ 0 := (Real.exp_pos _).ne'
  have henh : Real.exp (-(lam p / 2)) = eR⁻¹ := Real.exp_neg (lam p / 2)
  have hep2 : Real.exp (lam p) = eR * eR := by
    dsimp only [eR]; rw [← Real.exp_add]; ring_nf
  have hen2 : Real.exp (-lam p) = eR⁻¹ * eR⁻¹ := by
    rw [Real.exp_neg, hep2, mul_inv]
  rw [henh, hep2, hen2]
  unfold frameDefectHermitianK11 frameDefectHermitianK22 frameDefectHermitianK12
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num
  field_simp [heR_ne]
  ring

/-- **Global `Ω`-Shifted Coercivity Vanishing & Zero-Free Petrov Type-D Theorem**:
On `(a₁, b₁) × (a₂, b₂)` (`μ ≠ 0`), if `(T₁, T₂)` solves `(I)–(II)` with `0 < ρ`,
shrunk-rectangle flux `frameDefectFluxOmega` tending to `0` as `δ → 0⁺`, and pointwise
Hermitian determinant positivity `0 < K₁₁(Ω)`, `0 < K₂₂(Ω)`, `‖K₁₂(Ω)‖² < K₁₁(Ω) K₂₂(Ω)`,
then `T₁ ≡ 0 ∧ T₂ ≡ 0`, and whenever `(L3)–(L4)` and `(B1)` hold with `∃ p₀, E p₀ ≠ 0`,
`E(p) ≠ 0`, `N₊(p) / E(p) = -1`, `N₋(p) / E(p) = -1`, and `(N₊(p) / E(p))(N₋(p) / E(p)) = 1`
hold at **every** interior point `p ∈ (a₁, b₁) × (a₂, b₂)`. -/
theorem frame_defect_vanishing_and_typeD_of_omega_coercive
    {μ a₁ b₁ a₂ b₂ : ℝ} (hμ : μ ≠ 0)
    {ρ lam a n2 : OrbitPlane → ℝ}
    {E Np Nm L Sz jz beta A C T₁ T₂ Mp Mm Ω : OrbitPlane → ℂ}
    (hF₀_c1 : ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 0 p * complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω) 0 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hF₁_c1 : ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 1 p * complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω) 1 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hρ : ContDiffOn ℝ 1 ρ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hlam : ContDiffOn ℝ 1 lam (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hT₁_2 : ContDiffOn ℝ 2 (fun q => (T₁ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₁ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hT₂_2 : ContDiffOn ℝ 2 (fun q => (T₂ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₂ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hΩ_c1 : ContDiffOn ℝ 1 (fun q => (Ω q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 1 (fun q => (Ω q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hρ_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < ρ p)
    (hdbar_rho : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * starRingEnd ℂ (L p))
    (hbeta : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      beta p = Complex.I * jz p + dzConformal μ (fun q => (lam q : ℂ)) p)
    (hA : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      A p = (Real.exp (-lam p) : ℂ) * (Sz p + Complex.I * jz p))
    (hC : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      C p = (Real.exp (lam p) : ℂ) * (starRingEnd ℂ (Sz p) + Complex.I * starRingEnd ℂ (jz p)))
    (hEqI : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₁) p +
          (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
          (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p)
    (hEqII : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₂) p +
          ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p)
    (hCoerc : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      0 < frameDefectHermitianK11 (n2 p) (Sz p) (jz p) (Ω p) ∧
      0 < frameDefectHermitianK22 (n2 p) (Sz p) (jz p) (Ω p) ∧
      Complex.normSq (frameDefectHermitianK12 (L p) (Sz p) (jz p) (Ω p) (dbarConformal μ Ω p)) <
        frameDefectHermitianK11 (n2 p) (Sz p) (jz p) (Ω p) *
          frameDefectHermitianK22 (n2 p) (Sz p) (jz p) (Ω p))
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (dbarRealFluxWeights μ)
      (complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω))) (𝓝[>] 0) (𝓝 0))
    (hE_re : ContDiffOn ℝ 1 (fun q => (E q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hE_im : ContDiffOn ℝ 1 (fun q => (E q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hA_c : ContinuousOn A (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hC_c : ContinuousOn C (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hL_c : ContinuousOn L (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hMp_def : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mp p = Np p + E p)
    (hMm_def : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mm p = Nm p + E p)
    (hL3 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p)
    (hL4 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p)
    (hB1_z : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p))
    (hB1_zb : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p))
    (hExistsNe : ∃ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, E p₀ ≠ 0) :
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1 := by
  let D := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hF_diff : ∀ q ∈ D, ComplexDiffAt (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω) q := by
    intro q hq
    have hd_rho_q := (hρ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hd_lam_q := (hlam.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hT₁_2q : ContDiffAt ℝ 2 (fun r => (T₁ r).re) q ∧ ContDiffAt ℝ 2 (fun r => (T₁ r).im) q :=
      ⟨hT₁_2.1.contDiffAt (hO.mem_nhds hq), hT₁_2.2.contDiffAt (hO.mem_nhds hq)⟩
    have hT₂_2q : ContDiffAt ℝ 2 (fun r => (T₂ r).re) q ∧ ContDiffAt ℝ 2 (fun r => (T₂ r).im) q :=
      ⟨hT₂_2.1.contDiffAt (hO.mem_nhds hq), hT₂_2.2.contDiffAt (hO.mem_nhds hq)⟩
    have hT₁_dq : ComplexDiffAt T₁ q :=
      ⟨hT₁_2q.1.differentiableAt (by decide), hT₁_2q.2.differentiableAt (by decide)⟩
    have hT₂_dq : ComplexDiffAt T₂ q :=
      ⟨hT₂_2q.1.differentiableAt (by decide), hT₂_2q.2.differentiableAt (by decide)⟩
    have hΩ_dq : ComplexDiffAt Ω q :=
      ⟨(hΩ_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hΩ_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
    have hsqrt_dq : ComplexDiffAt (fun r => (Real.sqrt (ρ r) : ℂ)) q :=
      ComplexDiffAt.ofReal ((Real.hasDerivAt_sqrt (hρ_pos q hq).ne').comp_hasFDerivAt q
        hd_rho_q.hasFDerivAt).differentiableAt
    have hepl_dq : ComplexDiffAt (fun r => (Real.exp (lam r) : ℂ)) q :=
      ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp q hd_lam_q)
    have henl_dq : ComplexDiffAt (fun r => (Real.exp (-lam r) : ℂ)) q :=
      ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp q hd_lam_q.fun_neg)
    have hdzT₁_dq := complexDiffAt_dz_of_c2 μ hT₁_2q.1 hT₁_2q.2
    have hdzcT₂_dq := complexDiffAt_dz_of_c2 μ (F := fun r => starRingEnd ℂ (T₂ r))
      (by simpa [Complex.conj_re] using hT₂_2q.1)
      (by simpa [Complex.conj_im] using hT₂_2q.2.neg)
    unfold frameDefectFluxOmega
    exact hsqrt_dq.mul
      ((((hepl_dq.mul hT₁_dq.conj).mul hdzT₁_dq).add
        ((henl_dq.mul hT₂_dq).mul hdzcT₂_dq)).add
        ((hΩ_dq.mul hT₁_dq.conj).mul hT₂_dq))
  have hDivEq : ∀ q ∈ D,
      weightedDivergence directions (dbarRealFluxWeights μ)
        (complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω)) q =
      (dbarConformal μ (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω) q).re :=
    fun q hq => (dbarConformal_re_eq_weightedDivergence μ (hF_diff q hq)).symm
  have hDivNonneg : ∀ q ∈ D,
      0 ≤ weightedDivergence directions (dbarRealFluxWeights μ)
        (complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω)) q := by
    intro q hq
    rw [hDivEq q hq]
    have hsq := dbar_frameDefectFluxOmega_re_eq_squares μ (hρ_pos q hq)
      ((hρ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ((hlam.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ⟨hT₁_2.1.contDiffAt (hO.mem_nhds hq), hT₁_2.2.contDiffAt (hO.mem_nhds hq)⟩
      ⟨hT₂_2.1.contDiffAt (hO.mem_nhds hq), hT₂_2.2.contDiffAt (hO.mem_nhds hq)⟩
      ⟨(hΩ_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hΩ_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
      (hdbar_rho q hq) (hbeta q hq) (hA q hq) (hC q hq) (hEqI q hq) (hEqII q hq)
    dsimp only at hsq
    rw [hsq]
    rcases hCoerc q hq with ⟨hK11, hK22, hDet⟩
    rcases hermitian_2x2_coercive_of_pos_det hK11 hK22 hDet with ⟨hc_pos, hc_le⟩
    have hu := hc_le ((Real.exp (lam q / 2) : ℂ) * T₁ q) ((Real.exp (-(lam q / 2)) : ℂ) * T₂ q)
    have hcu_nn : 0 ≤ ((frameDefectHermitianK11 (n2 q) (Sz q) (jz q) (Ω q) *
        frameDefectHermitianK22 (n2 q) (Sz q) (jz q) (Ω q) -
        Complex.normSq (frameDefectHermitianK12 (L q) (Sz q) (jz q) (Ω q) (dbarConformal μ Ω q))) /
        (frameDefectHermitianK11 (n2 q) (Sz q) (jz q) (Ω q) +
          frameDefectHermitianK22 (n2 q) (Sz q) (jz q) (Ω q))) *
        (Complex.normSq ((Real.exp (lam q / 2) : ℂ) * T₁ q) +
          Complex.normSq ((Real.exp (-(lam q / 2)) : ℂ) * T₂ q)) :=
      mul_nonneg hc_pos.le (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    linarith [Complex.normSq_nonneg ((Real.exp (lam q / 2) : ℂ) * dzConformal μ T₁ q +
        (1 / 2 : ℂ) * (-Complex.I * jz q * ((Real.exp (lam q / 2) : ℂ) * T₁ q) +
          ((1 / 2 : ℂ) * (Sz q - Complex.I * jz q) + Ω q) *
            ((Real.exp (-(lam q / 2)) : ℂ) * T₂ q))),
      Complex.normSq_nonneg ((Real.exp (-(lam q / 2)) : ℂ) * dbarConformal μ T₂ q +
        (1 / 2 : ℂ) * (-Complex.I * starRingEnd ℂ (jz q) *
            ((Real.exp (-(lam q / 2)) : ℂ) * T₂ q) +
          ((1 / 2 : ℂ) * (starRingEnd ℂ (Sz q) - Complex.I * starRingEnd ℂ (jz q)) +
            starRingEnd ℂ (Ω q)) * ((Real.exp (lam q / 2) : ℂ) * T₁ q)))]
  have hDivZero := nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    hF₀_c1 hF₁_c1 hDivNonneg hFlux
  have hT_zero : ∀ q ∈ D, T₁ q = 0 ∧ T₂ q = 0 := by
    intro q hq
    have hz := hDivZero q hq
    rw [hDivEq q hq] at hz
    have hsq := dbar_frameDefectFluxOmega_re_eq_squares μ (hρ_pos q hq)
      ((hρ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ((hlam.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ⟨hT₁_2.1.contDiffAt (hO.mem_nhds hq), hT₁_2.2.contDiffAt (hO.mem_nhds hq)⟩
      ⟨hT₂_2.1.contDiffAt (hO.mem_nhds hq), hT₂_2.2.contDiffAt (hO.mem_nhds hq)⟩
      ⟨(hΩ_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hΩ_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
      (hdbar_rho q hq) (hbeta q hq) (hA q hq) (hC q hq) (hEqI q hq) (hEqII q hq)
    dsimp only at hsq
    rw [hsq] at hz
    have hsqrt_pos : 0 < Real.sqrt (ρ q) := Real.sqrt_pos.mpr (hρ_pos q hq)
    have hinner0 := (mul_eq_zero.mp hz).resolve_left hsqrt_pos.ne'
    rcases hCoerc q hq with ⟨hK11, hK22, hDet⟩
    rcases hermitian_2x2_coercive_of_pos_det hK11 hK22 hDet with ⟨hc_pos, hc_le⟩
    set u₁ := (Real.exp (lam q / 2) : ℂ) * T₁ q
    set u₂ := (Real.exp (-(lam q / 2)) : ℂ) * T₂ q
    have hu := hc_le u₁ u₂
    have hp1_nn := Complex.normSq_nonneg ((Real.exp (lam q / 2) : ℂ) * dzConformal μ T₁ q +
      (1 / 2 : ℂ) * (-Complex.I * jz q * u₁ +
        ((1 / 2 : ℂ) * (Sz q - Complex.I * jz q) + Ω q) * u₂))
    have hp2_nn := Complex.normSq_nonneg ((Real.exp (-(lam q / 2)) : ℂ) * dbarConformal μ T₂ q +
      (1 / 2 : ℂ) * (-Complex.I * starRingEnd ℂ (jz q) * u₂ +
        ((1 / 2 : ℂ) * (starRingEnd ℂ (Sz q) - Complex.I * starRingEnd ℂ (jz q)) +
          starRingEnd ℂ (Ω q)) * u₁))
    have hu1_nn := Complex.normSq_nonneg u₁
    have hu2_nn := Complex.normSq_nonneg u₂
    have hsum_u0 : Complex.normSq u₁ + Complex.normSq u₂ = 0 := by nlinarith
    have hu1_0 : u₁ = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hu2_0 : u₂ = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have he1 : (Real.exp (lam q / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have he2 : (Real.exp (-(lam q / 2)) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    exact ⟨(mul_eq_zero.mp hu1_0).resolve_left he1, (mul_eq_zero.mp hu2_0).resolve_left he2⟩
  have hTD := theorem7_zero_defects_imply_nonvanishing_weyl_and_typeD hμ
    hE_re hE_im hA_c hC_c hL_c
    (fun q hq => (hT_zero q hq).1) (fun q hq => (hT_zero q hq).2)
    hMp_def hMm_def hL3 hL4 hB1_z hB1_zb hExistsNe
  intro p hp
  rcases hTD p hp with ⟨hMp, hMm, hEne, hRp, hRm, hQ⟩
  exact ⟨(hT_zero p hp).1, (hT_zero p hp).2, hMp, hMm, hEne, hRp, hRm, hQ⟩

/-- **Theorem 8 Algebraic Coercivity (`Ω = 0`, `Re E ≥ 0`, `|j|_μ ≤ 2 n ⟹ c = (1/12) n² > 0`)**:
With zero assumption that `E ≠ 0`, whenever `0 < n2`, `‖L‖² ≤ n2`, `‖S_z‖² ≤ n2 + ‖j_z‖²`
(`Re E ≥ 0`), and `‖j_z‖² ≤ n2` (`|j|_μ ≤ 2 n`), `K(0)` is strictly positive definite with
explicit eigenvalue margin `(1 / 12) * n2 > 0`. -/
theorem theorem8_reE_nonneg_low_twist_coercive
    {n2 : ℝ} {L Sz jz : ℂ}
    (hn2 : 0 < n2)
    (hL : Complex.normSq L ≤ n2)
    (hReE : Complex.normSq Sz ≤ n2 + Complex.normSq jz)
    (hjz : Complex.normSq jz ≤ n2) :
    0 < frameDefectHermitianK11 n2 Sz jz 0 ∧
    0 < frameDefectHermitianK22 n2 Sz jz 0 ∧
    Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) <
      frameDefectHermitianK11 n2 Sz jz 0 * frameDefectHermitianK22 n2 Sz jz 0 ∧
    ∀ u₁ u₂ : ℂ,
      (1 / 12) * n2 * (Complex.normSq u₁ + Complex.normSq u₂) ≤
        frameDefectHermitianK11 n2 Sz jz 0 * Complex.normSq u₁ +
          frameDefectHermitianK22 n2 Sz jz 0 * Complex.normSq u₂ +
          2 * (frameDefectHermitianK12 L Sz jz 0 0 * starRingEnd ℂ u₁ * u₂).re := by
  set L2 := Complex.normSq L
  set S2 := Complex.normSq Sz
  set J2 := Complex.normSq jz
  set cross := Sz.re * jz.im - Sz.im * jz.re
  have hL2_nn : 0 ≤ L2 := Complex.normSq_nonneg L
  have hS2_nn : 0 ≤ S2 := Complex.normSq_nonneg Sz
  have hJ2_nn : 0 ≤ J2 := Complex.normSq_nonneg jz
  have hcross_sq : cross ^ 2 ≤ S2 * J2 := by
    have : S2 * J2 - cross ^ 2 = (Sz.re * jz.re + Sz.im * jz.im) ^ 2 := by
      dsimp only [S2, J2, cross]; simp only [Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (Sz.re * jz.re + Sz.im * jz.im)]
  have hK11_eq : frameDefectHermitianK11 n2 Sz jz 0 =
      (3 / 2) * n2 - (5 / 16) * J2 - (1 / 16) * S2 + (1 / 8) * cross := by
    unfold frameDefectHermitianK11
    dsimp only [S2, J2, cross]
    simp only [add_zero, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num; ring
  have hK22_eq : frameDefectHermitianK22 n2 Sz jz 0 =
      (3 / 2) * n2 - (5 / 16) * J2 - (1 / 16) * S2 - (1 / 8) * cross := by
    unfold frameDefectHermitianK22
    dsimp only [S2, J2, cross]
    simp only [map_zero, add_zero, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num; ring
  have hK12_ub : Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) ≤
      (1 / 3) * L2 * S2 + (1 / 4) * J2 ^ 2 := by
    have hdiff :
        (1 / 3) * L2 * S2 + (1 / 4) * J2 ^ 2 -
          Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) =
        (1 / 12) * ((L.re * Sz.re + L.im * Sz.im) + (3 / 2) * J2) ^ 2 +
          (1 / 12) * (L.im * Sz.re - L.re * Sz.im) ^ 2 := by
      unfold frameDefectHermitianK12
      dsimp only [L2, S2, J2]
      simp only [mul_zero, add_zero, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num; ring
    nlinarith [sq_nonneg ((L.re * Sz.re + L.im * Sz.im) + (3 / 2) * J2),
      sq_nonneg (L.im * Sz.re - L.re * Sz.im)]
  have hcross_abs : -(S2 + J2) ≤ 2 * cross ∧ 2 * cross ≤ S2 + J2 := by
    have h1 : (Sz.re - jz.im) ^ 2 + (Sz.im + jz.re) ^ 2 = S2 + J2 - 2 * cross := by
      dsimp only [S2, J2, cross]; simp only [Complex.normSq_apply]; ring
    have h2 : (Sz.re + jz.im) ^ 2 + (Sz.im - jz.re) ^ 2 = S2 + J2 + 2 * cross := by
      dsimp only [S2, J2, cross]; simp only [Complex.normSq_apply]; ring
    constructor <;> nlinarith [sq_nonneg (Sz.re - jz.im), sq_nonneg (Sz.im + jz.re),
      sq_nonneg (Sz.re + jz.im), sq_nonneg (Sz.im - jz.re)]
  have hK11_sub : (1 / 12) * n2 < frameDefectHermitianK11 n2 Sz jz 0 := by
    rw [hK11_eq]; linarith [hcross_abs.1]
  have hK22_sub : (1 / 12) * n2 < frameDefectHermitianK22 n2 Sz jz 0 := by
    rw [hK22_eq]; linarith [hcross_abs.2]
  have hDet_c :
      Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) <
        (frameDefectHermitianK11 n2 Sz jz 0 - (1 / 12) * n2) *
          (frameDefectHermitianK22 n2 Sz jz 0 - (1 / 12) * n2) := by
    have hprod :
        (frameDefectHermitianK11 n2 Sz jz 0 - (1 / 12) * n2) *
          (frameDefectHermitianK22 n2 Sz jz 0 - (1 / 12) * n2) =
        ((17 / 12) * n2 - (5 / 16) * J2 - (1 / 16) * S2) ^ 2 - (1 / 64) * cross ^ 2 := by
      rw [hK11_eq, hK22_eq]; ring
    rw [hprod]
    have hKavg_ge : (65 / 48) * n2 - (3 / 8) * J2 ≤
        (17 / 12) * n2 - (5 / 16) * J2 - (1 / 16) * S2 := by linarith
    have hKavg_nn : 0 ≤ (65 / 48) * n2 - (3 / 8) * J2 := by linarith
    have hKavg_sq :
        ((65 / 48) * n2 - (3 / 8) * J2) ^ 2 ≤
          ((17 / 12) * n2 - (5 / 16) * J2 - (1 / 16) * S2) ^ 2 := by nlinarith
    have hLS : L2 * S2 ≤ n2 * (n2 + J2) := by
      have : L2 * S2 ≤ n2 * S2 := mul_le_mul_of_nonneg_right hL hS2_nn
      nlinarith
    have hSJ : S2 * J2 ≤ (n2 + J2) * J2 := mul_le_mul_of_nonneg_right hReE hJ2_nn
    have hpoly :
        ((65 / 48) * n2 - (3 / 8) * J2) ^ 2 - (1 / 64) * ((n2 + J2) * J2) -
          ((1 / 3) * (n2 * (n2 + J2)) + (1 / 4) * J2 ^ 2) =
        (n2 - J2) * (288 * J2 + 3432 * n2) / 2304 + (25 / 2304) * n2 ^ 2 := by
      ring
    have hpos1 : 0 ≤ (n2 - J2) * (288 * J2 + 3432 * n2) / 2304 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have hpos2 : 0 < (25 / 2304) * n2 ^ 2 := by positivity
    linarith
  refine ⟨by linarith, by linarith, ?_, fun u₁ u₂ =>
    hermitian_2x2_coercive_of_margin hK11_sub hDet_c.le u₁ u₂⟩
  have hprod_ge :
      (frameDefectHermitianK11 n2 Sz jz 0 - (1 / 12) * n2) *
        (frameDefectHermitianK22 n2 Sz jz 0 - (1 / 12) * n2) ≤
      frameDefectHermitianK11 n2 Sz jz 0 * frameDefectHermitianK22 n2 Sz jz 0 := by
    nlinarith
  linarith

/-- **Theorem 9 Static Frame-Defect Coercivity (`j_z = 0`, `Re E ≥ 0 ⟹ c = (15 / 16) n² > 0`)**:
In the zero-twist static slice `j_z = 0` with `0 < n2`, `‖L‖² ≤ n2`, and `‖S_z‖² ≤ n2` (`E ≥ 0`),
`K(0)` has sharp coercivity constant `(15 / 16) * n2 > 0`. -/
theorem theorem9_static_reE_nonneg_coercive
    {n2 : ℝ} {L Sz : ℂ}
    (hn2 : 0 < n2) (hL : Complex.normSq L ≤ n2) (hSz : Complex.normSq Sz ≤ n2)
    (u₁ u₂ : ℂ) :
    (15 / 16) * n2 * (Complex.normSq u₁ + Complex.normSq u₂) ≤
      frameDefectHermitianK11 n2 Sz 0 0 * Complex.normSq u₁ +
        frameDefectHermitianK22 n2 Sz 0 0 * Complex.normSq u₂ +
        2 * (frameDefectHermitianK12 L Sz 0 0 0 * starRingEnd ℂ u₁ * u₂).re := by
  set S2 := Complex.normSq Sz
  have hS2_nn : 0 ≤ S2 := Complex.normSq_nonneg Sz
  have hK11 : frameDefectHermitianK11 n2 Sz 0 0 = (3 / 2) * n2 - (1 / 16) * S2 := by
    unfold frameDefectHermitianK11
    dsimp only [S2]
    simp only [mul_zero, add_zero, Complex.normSq_apply]
    norm_num; ring
  have hK22 : frameDefectHermitianK22 n2 Sz 0 0 = (3 / 2) * n2 - (1 / 16) * S2 := by
    unfold frameDefectHermitianK22
    dsimp only [S2]
    simp only [map_zero, mul_zero, add_zero, Complex.normSq_apply]
    norm_num; ring
  have hK12 : Complex.normSq (frameDefectHermitianK12 L Sz 0 0 0) ≤ (1 / 4) * n2 * S2 := by
    unfold frameDefectHermitianK12
    simp only [mul_zero, add_zero, Complex.normSq_zero, Complex.ofReal_zero, sub_zero,
      Complex.normSq_mul, Complex.normSq_conj]
    have hquarter : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
      simp; norm_num
    rw [hquarter]
    have : Complex.normSq L * S2 ≤ n2 * S2 := mul_le_mul_of_nonneg_right hL hS2_nn
    dsimp only [S2] at this ⊢
    linarith
  refine hermitian_2x2_coercive_of_margin ?_ ?_ u₁ u₂
  · rw [hK11]; linarith
  · rw [hK11, hK22]
    have hid :
        ((3 / 2) * n2 - (1 / 16) * S2 - (15 / 16) * n2) *
          ((3 / 2) * n2 - (1 / 16) * S2 - (15 / 16) * n2) -
        (1 / 4) * n2 * S2 =
        (n2 - S2) * (81 * n2 - S2) / 256 := by ring
    nlinarith

/-- **Theorem 11 & 16 Negative-`Re E` Barrier Coercivity (`e^{2a} Re E ≥ -(127/100) n²` and
`‖j_z‖² ≤ (121/400) n² ⟹ c = (13/50) n² > 0`)**:
Without assuming `Re E ≥ 0`, the interior-minimum barrier bounds `‖S_z‖² ≤ (227 / 100) n² + ‖j_z‖²`
(`e^{2a} Re E ≥ -(127 / 100) n²`) and `‖j_z‖² ≤ (121 / 400) n²` (`|j_z| ≤ 0.55 n`) make `K(0)`
strictly positive definite with explicit margin `(13 / 50) * n2 = 0.26 * n2 > 0`. -/
theorem theorem11_negative_reE_barrier_coercive
    {n2 : ℝ} {L Sz jz : ℂ}
    (hn2 : 0 < n2)
    (hL : Complex.normSq L ≤ n2)
    (hReE : Complex.normSq Sz ≤ (227 / 100) * n2 + Complex.normSq jz)
    (hjz : Complex.normSq jz ≤ (121 / 400) * n2) :
    0 < frameDefectHermitianK11 n2 Sz jz 0 ∧
    0 < frameDefectHermitianK22 n2 Sz jz 0 ∧
    Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) <
      frameDefectHermitianK11 n2 Sz jz 0 * frameDefectHermitianK22 n2 Sz jz 0 ∧
    ∀ u₁ u₂ : ℂ,
      (13 / 50) * n2 * (Complex.normSq u₁ + Complex.normSq u₂) ≤
        frameDefectHermitianK11 n2 Sz jz 0 * Complex.normSq u₁ +
          frameDefectHermitianK22 n2 Sz jz 0 * Complex.normSq u₂ +
          2 * (frameDefectHermitianK12 L Sz jz 0 0 * starRingEnd ℂ u₁ * u₂).re := by
  set L2 := Complex.normSq L
  set S2 := Complex.normSq Sz
  set J2 := Complex.normSq jz
  set cross := Sz.re * jz.im - Sz.im * jz.re
  have hS2_nn : 0 ≤ S2 := Complex.normSq_nonneg Sz
  have hJ2_nn : 0 ≤ J2 := Complex.normSq_nonneg jz
  have hS2_ub : S2 ≤ (1029 / 400) * n2 := by linarith
  have hcross_sq : cross ^ 2 ≤ S2 * J2 := by
    have : S2 * J2 - cross ^ 2 = (Sz.re * jz.re + Sz.im * jz.im) ^ 2 := by
      dsimp only [S2, J2, cross]; simp only [Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (Sz.re * jz.re + Sz.im * jz.im)]
  have hcross_abs : -(S2 + J2) ≤ 2 * cross ∧ 2 * cross ≤ S2 + J2 := by
    have h1 : (Sz.re - jz.im) ^ 2 + (Sz.im + jz.re) ^ 2 = S2 + J2 - 2 * cross := by
      dsimp only [S2, J2, cross]; simp only [Complex.normSq_apply]; ring
    have h2 : (Sz.re + jz.im) ^ 2 + (Sz.im - jz.re) ^ 2 = S2 + J2 + 2 * cross := by
      dsimp only [S2, J2, cross]; simp only [Complex.normSq_apply]; ring
    constructor <;> nlinarith [sq_nonneg (Sz.re - jz.im), sq_nonneg (Sz.im + jz.re),
      sq_nonneg (Sz.re + jz.im), sq_nonneg (Sz.im - jz.re)]
  have hK11_eq : frameDefectHermitianK11 n2 Sz jz 0 =
      (3 / 2) * n2 - (5 / 16) * J2 - (1 / 16) * S2 + (1 / 8) * cross := by
    unfold frameDefectHermitianK11; dsimp only [S2, J2, cross]
    simp only [add_zero, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num; ring
  have hK22_eq : frameDefectHermitianK22 n2 Sz jz 0 =
      (3 / 2) * n2 - (5 / 16) * J2 - (1 / 16) * S2 - (1 / 8) * cross := by
    unfold frameDefectHermitianK22; dsimp only [S2, J2, cross]
    simp only [map_zero, add_zero, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num; ring
  have hK12_ub : Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) ≤
      (5 / 16) * L2 * S2 + (5 / 16) * J2 ^ 2 := by
    have hdiff :
        (5 / 16) * L2 * S2 + (5 / 16) * J2 ^ 2 -
          Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) =
        (1 / 16) * ((L.re * Sz.re + L.im * Sz.im) + 2 * J2) ^ 2 +
          (1 / 16) * (L.im * Sz.re - L.re * Sz.im) ^ 2 := by
      unfold frameDefectHermitianK12; dsimp only [L2, S2, J2]
      simp only [mul_zero, add_zero, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num; ring
    nlinarith [sq_nonneg ((L.re * Sz.re + L.im * Sz.im) + 2 * J2),
      sq_nonneg (L.im * Sz.re - L.re * Sz.im)]
  have hK11_sub : (13 / 50) * n2 < frameDefectHermitianK11 n2 Sz jz 0 := by
    rw [hK11_eq]; linarith [hcross_abs.1]
  have hK22_sub : (13 / 50) * n2 < frameDefectHermitianK22 n2 Sz jz 0 := by
    rw [hK22_eq]; linarith [hcross_abs.2]
  have hDet_c :
      Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) <
        (frameDefectHermitianK11 n2 Sz jz 0 - (13 / 50) * n2) *
          (frameDefectHermitianK22 n2 Sz jz 0 - (13 / 50) * n2) := by
    have hprod :
        (frameDefectHermitianK11 n2 Sz jz 0 - (13 / 50) * n2) *
          (frameDefectHermitianK22 n2 Sz jz 0 - (13 / 50) * n2) =
        ((31 / 25) * n2 - (5 / 16) * J2 - (1 / 16) * S2) ^ 2 - (1 / 64) * cross ^ 2 := by
      rw [hK11_eq, hK22_eq]; ring
    rw [hprod]
    have hKavg_ge : (3151 / 3200) * n2 ≤ (31 / 25) * n2 - (5 / 16) * J2 - (1 / 16) * S2 := by
      linarith
    have hKavg_sq : ((3151 / 3200) * n2) ^ 2 ≤
        ((31 / 25) * n2 - (5 / 16) * J2 - (1 / 16) * S2) ^ 2 := by nlinarith
    have hLS : L2 * S2 ≤ (1029 / 400) * n2 ^ 2 := by
      have : L2 * S2 ≤ n2 * S2 := mul_le_mul_of_nonneg_right hL hS2_nn
      nlinarith
    have hSJ : S2 * J2 ≤ (1029 / 400) * (121 / 400) * n2 ^ 2 := by nlinarith
    have hJ4 : J2 ^ 2 ≤ ((121 / 400) * n2) ^ 2 := by nlinarith
    nlinarith
  refine ⟨by linarith, by linarith, ?_, fun u₁ u₂ =>
    hermitian_2x2_coercive_of_margin hK11_sub hDet_c.le u₁ u₂⟩
  nlinarith

/-- **Shifted First-Derivative Cone Coercivity (`Ω = -(1 / 2) S_z`)**:
Using `∂̄_μ S_z + (1 / 2) L̄ S_z = -(1 / 2) L S̄_z - ‖j_z‖²`, setting `Ω = -(1 / 2) S_z`
eliminates `‖S_z‖²` from `K₁₁, K₂₂` and `‖j_z‖²` from `K₁₂`, collapsing `K(-(1/2) S_z)` to
`K₁₁ = K₂₂ = (3 / 2) n² - (5 / 16) ‖j_z‖²` and `K₁₂ = (5 / 8) L S̄_z`, which is positive definite
under `5 ‖j_z‖² < 24 n² ∧ 100 ‖L‖² ‖S_z‖² < (24 n² - 5 ‖j_z‖²)²` (allowing `Re E < 0` down to
`e^{2a} Re E > -(119 / 25) n²`). -/
theorem shifted_first_deriv_cone_coercive
    (μ : ℝ) {n2 : ℝ} {L Sz jz : ℂ} {SzFn : OrbitPlane → ℂ} {p : OrbitPlane}
    (hSz_d : ComplexDiffAt SzFn p)
    (hSz_val : SzFn p = Sz)
    (hdbar_Sz : dbarConformal μ SzFn p + (1 / 2 : ℂ) * starRingEnd ℂ L * Sz =
      -(1 / 2 : ℂ) * L * starRingEnd ℂ Sz - (Complex.normSq jz : ℂ))
    (hjz : 5 * Complex.normSq jz < 24 * n2)
    (hCone : 100 * Complex.normSq L * Complex.normSq Sz < (24 * n2 - 5 * Complex.normSq jz) ^ 2) :
    let Ω : OrbitPlane → ℂ := fun q => -(1 / 2 : ℂ) * SzFn q
    frameDefectHermitianK11 n2 Sz jz (Ω p) = (3 / 2) * n2 - (5 / 16) * Complex.normSq jz ∧
    frameDefectHermitianK22 n2 Sz jz (Ω p) = (3 / 2) * n2 - (5 / 16) * Complex.normSq jz ∧
    frameDefectHermitianK12 L Sz jz (Ω p) (dbarConformal μ Ω p) =
      (5 / 8 : ℂ) * L * starRingEnd ℂ Sz ∧
    0 < frameDefectHermitianK11 n2 Sz jz (Ω p) ∧
    0 < frameDefectHermitianK22 n2 Sz jz (Ω p) ∧
    Complex.normSq (frameDefectHermitianK12 L Sz jz (Ω p) (dbarConformal μ Ω p)) <
      frameDefectHermitianK11 n2 Sz jz (Ω p) * frameDefectHermitianK22 n2 Sz jz (Ω p) := by
  dsimp only
  have hK11 : frameDefectHermitianK11 n2 Sz jz (-(1 / 2 : ℂ) * SzFn p) =
      (3 / 2) * n2 - (5 / 16) * Complex.normSq jz := by
    rw [hSz_val]; unfold frameDefectHermitianK11
    have h1 : (1 / 2 : ℂ) * (Sz + Complex.I * jz) + -(1 / 2 : ℂ) * Sz =
        ((1 / 2 : ℂ) * Complex.I) * jz := by ring
    rw [h1, Complex.normSq_mul]
    have h2 : Complex.normSq ((1 / 2 : ℂ) * Complex.I) = 1 / 4 := by
      simp [Complex.normSq_mul]; norm_num
    rw [h2]; ring
  have hK22 : frameDefectHermitianK22 n2 Sz jz (-(1 / 2 : ℂ) * SzFn p) =
      (3 / 2) * n2 - (5 / 16) * Complex.normSq jz := by
    rw [hSz_val]; unfold frameDefectHermitianK22
    have h1 : (1 / 2 : ℂ) * (starRingEnd ℂ Sz + Complex.I * starRingEnd ℂ jz) +
        starRingEnd ℂ (-(1 / 2 : ℂ) * Sz) =
        ((1 / 2 : ℂ) * Complex.I) * starRingEnd ℂ jz := by
      simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
    rw [h1, Complex.normSq_mul, Complex.normSq_conj]
    have h2 : Complex.normSq ((1 / 2 : ℂ) * Complex.I) = 1 / 4 := by
      simp [Complex.normSq_mul]; norm_num
    rw [h2]; ring
  have hK12 : frameDefectHermitianK12 L Sz jz (-(1 / 2 : ℂ) * SzFn p)
      (dbarConformal μ (fun q => -(1 / 2 : ℂ) * SzFn q) p) =
      (5 / 8 : ℂ) * L * starRingEnd ℂ Sz := by
    rw [dbarConformal_const_mul μ (-(1 / 2 : ℂ)) hSz_d, hSz_val]
    unfold frameDefectHermitianK12
    have hd : dbarConformal μ SzFn p =
        -(1 / 2 : ℂ) * starRingEnd ℂ L * Sz -
          (1 / 2 : ℂ) * L * starRingEnd ℂ Sz - (Complex.normSq jz : ℂ) := by
      linear_combination hdbar_Sz
    rw [hd]; ring
  refine ⟨hK11, hK22, hK12, ?_, ?_, ?_⟩
  · rw [hK11]; linarith
  · rw [hK22]; linarith
  · rw [hK11, hK22, hK12, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj]
    have hc : Complex.normSq (5 / 8 : ℂ) = 25 / 64 := by
      simp; norm_num
    rw [hc]
    nlinarith

/-- **Theorem 10 — All-Spin Four-Current Square-Completion Identity (`(lam₁, lam₂, μ_c, ν_c)`)**:
Completely free of `E` and `N_±`, for any real parameters `0 < lam₁`, `0 < lam₂`, `μc, νc ∈ ℝ`
(including `(12, 5, 4, 1)`), every `C²` solution `(T₁, T₂)` of `(I)–(II)` with `(B3)` shears
`(A, C)` and `0 < ρ` (`∂̄_μ ρ = ρ L̄`, `∂_μ ρ = ρ L`) satisfies
`Re(∂̄_μ J₁ + ∂_μ J₂) = √ρ (lam₁ ‖q₁‖² + lam₂ ‖q₂‖² + K₁₁ ‖T₁‖² + K₂₂ ‖T₂‖² + Re(κ T₂ conj T₁))`. -/
theorem theorem10_four_current_re_eq_squares
    (μ lam₁ lam₂ μc νc : ℝ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {ρ n2 : OrbitPlane → ℝ}
    {L beta A C T₁ T₂ : OrbitPlane → ℂ} {p : OrbitPlane}
    (hρ_pos : 0 < ρ p)
    (hd_rho : DifferentiableAt ℝ ρ p)
    (hA_d : ComplexDiffAt A p) (hC_d : ComplexDiffAt C p)
    (hT₁_2 : ContDiffAt ℝ 2 (fun q => (T₁ q).re) p ∧ ContDiffAt ℝ 2 (fun q => (T₁ q).im) p)
    (hT₂_2 : ContDiffAt ℝ 2 (fun q => (T₂ q).re) p ∧ ContDiffAt ℝ 2 (fun q => (T₂ q).im) p)
    (hdbar_rho : dbarConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * starRingEnd ℂ (L p))
    (hdz_rho : dzConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * L p)
    (hB3_Azb : dbarConformal μ A p =
      -starRingEnd ℂ (beta p) * A p -
        (1 / 2 : ℂ) * (starRingEnd ℂ (L p) * A p + L p * starRingEnd ℂ (A p)))
    (hB3_Cz : dzConformal μ C p =
      beta p * C p -
        (1 / 2 : ℂ) * (L p * C p + starRingEnd ℂ (L p) * starRingEnd ℂ (C p)))
    (hEqI : dzConformal μ (dbarConformal μ T₁) p +
        (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
      (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p)
    (hEqII : dzConformal μ (dbarConformal μ T₂) p +
        ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
      (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) :
    let q₁ := dzConformal μ T₁ p - (1 / 2 : ℂ) * beta p * T₁ p +
      (((lam₂ / 2 - νc : ℝ) : ℂ) * starRingEnd ℂ (C p) - (μc : ℂ) * A p) /
        ((2 * lam₁ : ℝ) : ℂ) * T₂ p
    let q₂ := dbarConformal μ T₂ p + (1 / 2 : ℂ) * starRingEnd ℂ (beta p) * T₂ p +
      (((lam₁ / 2 - μc : ℝ) : ℂ) * starRingEnd ℂ (A p) - (νc : ℂ) * C p) /
        ((2 * lam₂ : ℝ) : ℂ) * T₁ p
    (dbarConformal μ (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂) p +
        dzConformal μ (fourCurrentFluxDz μ lam₂ ρ T₂) p).re =
      Real.sqrt (ρ p) *
        (lam₁ * Complex.normSq q₁ + lam₂ * Complex.normSq q₂ +
          fourCurrentK11 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) * Complex.normSq (T₁ p) +
          fourCurrentK22 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) * Complex.normSq (T₂ p) +
          (fourCurrentKappa lam₁ lam₂ μc νc (L p) (A p) (C p) (beta p) *
            T₂ p * starRingEnd ℂ (T₁ p)).re) := by
  dsimp only
  have hT₁_d : ComplexDiffAt T₁ p :=
    ⟨hT₁_2.1.differentiableAt (by decide), hT₁_2.2.differentiableAt (by decide)⟩
  have hT₂_d : ComplexDiffAt T₂ p :=
    ⟨hT₂_2.1.differentiableAt (by decide), hT₂_2.2.differentiableAt (by decide)⟩
  have hdzT₁_d := complexDiffAt_dz_of_c2 μ hT₁_2.1 hT₁_2.2
  have hdbarT₂_d := complexDiffAt_dbar_of_c2 μ hT₂_2.1 hT₂_2.2
  have hsqrt_d : ComplexDiffAt (fun q => (Real.sqrt (ρ q) : ℂ)) p :=
    ComplexDiffAt.ofReal ((Real.hasDerivAt_sqrt hρ_pos.ne').comp_hasFDerivAt p
      hd_rho.hasFDerivAt).differentiableAt
  have hρ_ne : (ρ p : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
  have hdbar_sqrt : dbarConformal μ (fun q => (Real.sqrt (ρ q) : ℂ)) p =
      (1 / 2 : ℂ) * (Real.sqrt (ρ p) : ℂ) * starRingEnd ℂ (L p) := by
    rw [dbarConformal_sqrt_ofReal μ hd_rho hρ_pos, hdbar_rho, mul_div_cancel_left₀ _ hρ_ne]
  have hdz_sqrt : dzConformal μ (fun q => (Real.sqrt (ρ q) : ℂ)) p =
      (1 / 2 : ℂ) * (Real.sqrt (ρ p) : ℂ) * L p := by
    rw [dzConformal_sqrt_ofReal μ hd_rho hρ_pos, hdz_rho, mul_div_cancel_left₀ _ hρ_ne]
  have hEqI' : dbarConformal μ (dzConformal μ T₁) p =
      -(starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p := by
    rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ hT₁_2.1 hT₁_2.2]
    linear_combination hEqI
  have hEqII' : dzConformal μ (dbarConformal μ T₂) p =
      -((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p +
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
        (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
        (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p := by
    linear_combination hEqII
  have hM_d : ComplexDiffAt (fun q => (μc : ℂ) * A q + (νc : ℂ) * starRingEnd ℂ (C q)) p :=
    ((ComplexDiffAt.const (μc : ℂ) p).mul hA_d).add
      ((ComplexDiffAt.const (νc : ℂ) p).mul hC_d.conj)
  unfold fourCurrentFluxDbar fourCurrentFluxDz
  have hJ2_fn : (fun q => (lam₂ : ℂ) * (Real.sqrt (ρ q) : ℂ) *
      dbarConformal μ T₂ q * starRingEnd ℂ (T₂ q)) =
      fun q => (lam₂ : ℂ) * ((Real.sqrt (ρ q) : ℂ) *
        (dbarConformal μ T₂ q * starRingEnd ℂ (T₂ q))) := by funext q; ring
  rw [dbarConformal_mul μ hsqrt_d
      ((((ComplexDiffAt.const (lam₁ : ℂ) p).mul hdzT₁_d).mul hT₁_d.conj).sub
        ((hT₂_d.mul hT₁_d.conj).mul hM_d)),
    hdbar_sqrt,
    dbarConformal_sub μ (((ComplexDiffAt.const (lam₁ : ℂ) p).mul hdzT₁_d).mul hT₁_d.conj)
      ((hT₂_d.mul hT₁_d.conj).mul hM_d),
    dbarConformal_mul μ ((ComplexDiffAt.const (lam₁ : ℂ) p).mul hdzT₁_d) hT₁_d.conj,
    dbarConformal_const_mul μ (lam₁ : ℂ) hdzT₁_d,
    dbarConformal_mul μ (hT₂_d.mul hT₁_d.conj) hM_d,
    dbarConformal_mul μ hT₂_d hT₁_d.conj,
    dbarConformal_add μ ((ComplexDiffAt.const (μc : ℂ) p).mul hA_d)
      ((ComplexDiffAt.const (νc : ℂ) p).mul hC_d.conj),
    dbarConformal_const_mul μ (μc : ℂ) hA_d,
    dbarConformal_const_mul μ (νc : ℂ) hC_d.conj,
    dbarConformal_conj μ T₁, dbarConformal_conj μ C,
    hJ2_fn,
    dzConformal_const_mul μ (lam₂ : ℂ) (hsqrt_d.mul (hdbarT₂_d.mul hT₂_d.conj)),
    dzConformal_mul μ hsqrt_d (hdbarT₂_d.mul hT₂_d.conj),
    hdz_sqrt,
    dzConformal_mul μ hdbarT₂_d hT₂_d.conj,
    dzConformal_conj μ T₂,
    hEqI', hEqII', hB3_Azb, hB3_Cz]
  unfold fourCurrentK11 fourCurrentK22 fourCurrentKappa
  simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat,
    starRingEnd_self_apply, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num
  field_simp [hlam₁.ne', hlam₂.ne']
  ring

/-- **Theorem 10 Global Vanishing & Zero-Free Type-D Deduction**:
Under `0 < lam₁`, `0 < lam₂`, `0 < K₁₁`, and `‖κ‖² < 4 K₁₁ K₂₂` on `(a₁, b₁) × (a₂, b₂)`
with vanishing shrunk-rectangle Four-Current flux, `T₁ ≡ 0 ∧ T₂ ≡ 0` globally, and
`E ≠ 0 ∧ N_± / E = -1 ∧ Q_ℂ = 1` everywhere on `(a₁, b₁) × (a₂, b₂)`. -/
theorem theorem10_four_current_vanishing_and_typeD
    {μ lam₁ lam₂ μc νc a₁ b₁ a₂ b₂ : ℝ} (hμ : μ ≠ 0) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {ρ a n2 : OrbitPlane → ℝ}
    {E Np Nm L beta A C T₁ T₂ Mp Mm : OrbitPlane → ℂ}
    (hF₀_c1 : ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 0 p *
        fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
          (fourCurrentFluxDz μ lam₂ ρ T₂) 0 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hF₁_c1 : ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 1 p *
        fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
          (fourCurrentFluxDz μ lam₂ ρ T₂) 1 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hρ : ContDiffOn ℝ 1 ρ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hA_c1 : ContDiffOn ℝ 1 (fun q => (A q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 1 (fun q => (A q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hC_c1 : ContDiffOn ℝ 1 (fun q => (C q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 1 (fun q => (C q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hT₁_2 : ContDiffOn ℝ 2 (fun q => (T₁ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₁ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hT₂_2 : ContDiffOn ℝ 2 (fun q => (T₂ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₂ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hρ_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < ρ p)
    (hdbar_rho : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * starRingEnd ℂ (L p))
    (hdz_rho : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * L p)
    (hB3_Azb : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ A p =
        -starRingEnd ℂ (beta p) * A p -
          (1 / 2 : ℂ) * (starRingEnd ℂ (L p) * A p + L p * starRingEnd ℂ (A p)))
    (hB3_Cz : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ C p =
        beta p * C p -
          (1 / 2 : ℂ) * (L p * C p + starRingEnd ℂ (L p) * starRingEnd ℂ (C p)))
    (hEqI : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₁) p +
          (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
          (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p)
    (hEqII : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₂) p +
          ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p)
    (hCoerc : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      0 < fourCurrentK11 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) ∧
      Complex.normSq (fourCurrentKappa lam₁ lam₂ μc νc (L p) (A p) (C p) (beta p)) <
        4 * fourCurrentK11 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) *
          fourCurrentK22 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p))
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (dbarRealFluxWeights μ)
      (fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
        (fourCurrentFluxDz μ lam₂ ρ T₂))) (𝓝[>] 0) (𝓝 0))
    (hE_re : ContDiffOn ℝ 1 (fun q => (E q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hE_im : ContDiffOn ℝ 1 (fun q => (E q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hL_c : ContinuousOn L (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hMp_def : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mp p = Np p + E p)
    (hMm_def : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mm p = Nm p + E p)
    (hL3 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p)
    (hL4 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p)
    (hB1_z : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p))
    (hB1_zb : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p))
    (hExistsNe : ∃ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, E p₀ ≠ 0) :
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1 := by
  let D := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  let J₁ := fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂
  let J₂ := fourCurrentFluxDz μ lam₂ ρ T₂
  have hJ_diff : ∀ q ∈ D, ComplexDiffAt J₁ q ∧ ComplexDiffAt J₂ q := by
    intro q hq
    have hd_rho_q := (hρ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hT₁_2q : ContDiffAt ℝ 2 (fun r => (T₁ r).re) q ∧ ContDiffAt ℝ 2 (fun r => (T₁ r).im) q :=
      ⟨hT₁_2.1.contDiffAt (hO.mem_nhds hq), hT₁_2.2.contDiffAt (hO.mem_nhds hq)⟩
    have hT₂_2q : ContDiffAt ℝ 2 (fun r => (T₂ r).re) q ∧ ContDiffAt ℝ 2 (fun r => (T₂ r).im) q :=
      ⟨hT₂_2.1.contDiffAt (hO.mem_nhds hq), hT₂_2.2.contDiffAt (hO.mem_nhds hq)⟩
    have hT₁_dq : ComplexDiffAt T₁ q :=
      ⟨hT₁_2q.1.differentiableAt (by decide), hT₁_2q.2.differentiableAt (by decide)⟩
    have hT₂_dq : ComplexDiffAt T₂ q :=
      ⟨hT₂_2q.1.differentiableAt (by decide), hT₂_2q.2.differentiableAt (by decide)⟩
    have hA_dq : ComplexDiffAt A q :=
      ⟨(hA_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hA_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
    have hC_dq : ComplexDiffAt C q :=
      ⟨(hC_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hC_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
    have hsqrt_dq : ComplexDiffAt (fun r => (Real.sqrt (ρ r) : ℂ)) q :=
      ComplexDiffAt.ofReal ((Real.hasDerivAt_sqrt (hρ_pos q hq).ne').comp_hasFDerivAt q
        hd_rho_q.hasFDerivAt).differentiableAt
    have hdzT₁_dq := complexDiffAt_dz_of_c2 μ hT₁_2q.1 hT₁_2q.2
    have hdbarT₂_dq := complexDiffAt_dbar_of_c2 μ hT₂_2q.1 hT₂_2q.2
    refine ⟨?_, ?_⟩
    · dsimp only [J₁]; unfold fourCurrentFluxDbar
      exact hsqrt_dq.mul
        ((((ComplexDiffAt.const (lam₁ : ℂ) q).mul hdzT₁_dq).mul hT₁_dq.conj).sub
          ((hT₂_dq.mul hT₁_dq.conj).mul
            (((ComplexDiffAt.const (μc : ℂ) q).mul hA_dq).add
              ((ComplexDiffAt.const (νc : ℂ) q).mul hC_dq.conj))))
    · dsimp only [J₂]; unfold fourCurrentFluxDz
      exact (((ComplexDiffAt.const (lam₂ : ℂ) q).mul hsqrt_dq).mul hdbarT₂_dq).mul hT₂_dq.conj
  have hDivEq : ∀ q ∈ D,
      weightedDivergence directions (dbarRealFluxWeights μ) (fourCurrentCombinedVec J₁ J₂) q =
      (dbarConformal μ J₁ q + dzConformal μ J₂ q).re :=
    fun q hq => (dbar_dz_re_eq_weightedDivergence μ (hJ_diff q hq).1 (hJ_diff q hq).2).symm
  have hK_coerc : ∀ q ∈ D,
      let K11 := fourCurrentK11 lam₁ lam₂ μc νc (n2 q) (A q) (C q) (beta q)
      let K22 := fourCurrentK22 lam₁ lam₂ μc νc (n2 q) (A q) (C q) (beta q)
      let K12 := (1 / 2 : ℂ) * fourCurrentKappa lam₁ lam₂ μc νc (L q) (A q) (C q) (beta q)
      0 < K11 ∧ 0 < K22 ∧ Complex.normSq K12 < K11 * K22 := by
    intro q hq; dsimp only
    rcases hCoerc q hq with ⟨hK11, h4⟩
    have hnn := Complex.normSq_nonneg
      (fourCurrentKappa lam₁ lam₂ μc νc (L q) (A q) (C q) (beta q))
    have hK22 : 0 < fourCurrentK22 lam₁ lam₂ μc νc (n2 q) (A q) (C q) (beta q) := by nlinarith
    have hquarter : Complex.normSq ((1 / 2 : ℂ) *
        fourCurrentKappa lam₁ lam₂ μc νc (L q) (A q) (C q) (beta q)) =
        (1 / 4) * Complex.normSq
          (fourCurrentKappa lam₁ lam₂ μc νc (L q) (A q) (C q) (beta q)) := by
      rw [Complex.normSq_mul]
      have : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by simp; norm_num
      rw [this]
    refine ⟨hK11, hK22, ?_⟩
    rw [hquarter]; linarith
  have hkap_rew (kap t1 t2 : ℂ) :
      (kap * t2 * starRingEnd ℂ t1).re =
        2 * (((1 / 2 : ℂ) * kap) * starRingEnd ℂ t1 * t2).re := by
    have : kap * t2 * starRingEnd ℂ t1 = (2 : ℂ) * (((1 / 2 : ℂ) * kap) * starRingEnd ℂ t1 * t2) := by
      ring
    rw [this]
    simp [Complex.mul_re]
  have hDivNonneg : ∀ q ∈ D,
      0 ≤ weightedDivergence directions (dbarRealFluxWeights μ) (fourCurrentCombinedVec J₁ J₂) q := by
    intro q hq
    rw [hDivEq q hq]
    have hsq := theorem10_four_current_re_eq_squares μ lam₁ lam₂ μc νc hlam₁ hlam₂
      (hρ_pos q hq) ((hρ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ⟨(hA_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hA_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
      ⟨(hC_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hC_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
      ⟨hT₁_2.1.contDiffAt (hO.mem_nhds hq), hT₁_2.2.contDiffAt (hO.mem_nhds hq)⟩
      ⟨hT₂_2.1.contDiffAt (hO.mem_nhds hq), hT₂_2.2.contDiffAt (hO.mem_nhds hq)⟩
      (hdbar_rho q hq) (hdz_rho q hq) (hB3_Azb q hq) (hB3_Cz q hq) (hEqI q hq) (hEqII q hq)
    dsimp only [J₁, J₂] at hsq ⊢
    rw [hsq, hkap_rew]
    rcases hK_coerc q hq with ⟨hK11, hK22, hDet⟩
    rcases hermitian_2x2_coercive_of_pos_det hK11 hK22 hDet with ⟨hc_pos, hc_le⟩
    have hu := hc_le (T₁ q) (T₂ q)
    have hcu_nn := mul_nonneg hc_pos.le
      (add_nonneg (Complex.normSq_nonneg (T₁ q)) (Complex.normSq_nonneg (T₂ q)))
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    have hq1_nn := mul_nonneg hlam₁.le (Complex.normSq_nonneg (dzConformal μ T₁ q -
      (1 / 2 : ℂ) * beta q * T₁ q +
      (((lam₂ / 2 - νc : ℝ) : ℂ) * starRingEnd ℂ (C q) - (μc : ℂ) * A q) /
        ((2 * lam₁ : ℝ) : ℂ) * T₂ q))
    have hq2_nn := mul_nonneg hlam₂.le (Complex.normSq_nonneg (dbarConformal μ T₂ q +
      (1 / 2 : ℂ) * starRingEnd ℂ (beta q) * T₂ q +
      (((lam₁ / 2 - μc : ℝ) : ℂ) * starRingEnd ℂ (A q) - (νc : ℂ) * C q) /
        ((2 * lam₂ : ℝ) : ℂ) * T₁ q))
    linarith
  have hDivZero := nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    hF₀_c1 hF₁_c1 hDivNonneg hFlux
  have hT_zero : ∀ q ∈ D, T₁ q = 0 ∧ T₂ q = 0 := by
    intro q hq
    have hz := hDivZero q hq
    rw [hDivEq q hq] at hz
    have hsq := theorem10_four_current_re_eq_squares μ lam₁ lam₂ μc νc hlam₁ hlam₂
      (hρ_pos q hq) ((hρ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ⟨(hA_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hA_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
      ⟨(hC_c1.1.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide),
       (hC_c1.2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)⟩
      ⟨hT₁_2.1.contDiffAt (hO.mem_nhds hq), hT₁_2.2.contDiffAt (hO.mem_nhds hq)⟩
      ⟨hT₂_2.1.contDiffAt (hO.mem_nhds hq), hT₂_2.2.contDiffAt (hO.mem_nhds hq)⟩
      (hdbar_rho q hq) (hdz_rho q hq) (hB3_Azb q hq) (hB3_Cz q hq) (hEqI q hq) (hEqII q hq)
    dsimp only [J₁, J₂] at hz hsq
    rw [hsq, hkap_rew] at hz
    have hsqrt_pos : 0 < Real.sqrt (ρ q) := Real.sqrt_pos.mpr (hρ_pos q hq)
    have hinner0 := (mul_eq_zero.mp hz).resolve_left hsqrt_pos.ne'
    rcases hK_coerc q hq with ⟨hK11, hK22, hDet⟩
    rcases hermitian_2x2_coercive_of_pos_det hK11 hK22 hDet with ⟨hc_pos, hc_le⟩
    have hu := hc_le (T₁ q) (T₂ q)
    have hq1_nn := mul_nonneg hlam₁.le (Complex.normSq_nonneg (dzConformal μ T₁ q -
      (1 / 2 : ℂ) * beta q * T₁ q +
      (((lam₂ / 2 - νc : ℝ) : ℂ) * starRingEnd ℂ (C q) - (μc : ℂ) * A q) /
        ((2 * lam₁ : ℝ) : ℂ) * T₂ q))
    have hq2_nn := mul_nonneg hlam₂.le (Complex.normSq_nonneg (dbarConformal μ T₂ q +
      (1 / 2 : ℂ) * starRingEnd ℂ (beta q) * T₂ q +
      (((lam₁ / 2 - μc : ℝ) : ℂ) * starRingEnd ℂ (A q) - (νc : ℂ) * C q) /
        ((2 * lam₂ : ℝ) : ℂ) * T₁ q))
    have ht1_nn := Complex.normSq_nonneg (T₁ q)
    have ht2_nn := Complex.normSq_nonneg (T₂ q)
    have hsum0 : Complex.normSq (T₁ q) + Complex.normSq (T₂ q) = 0 := by nlinarith
    exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith)⟩
  have hA_c : ContinuousOn A D := by
    have : A = fun q => ((A q).re : ℂ) + Complex.I * ((A q).im : ℂ) :=
      funext fun q => by linear_combination (Complex.re_add_im (A q)).symm
    rw [this]
    exact (Complex.continuous_ofReal.comp_continuousOn hA_c1.1.continuousOn).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hA_c1.2.continuousOn))
  have hC_c : ContinuousOn C D := by
    have : C = fun q => ((C q).re : ℂ) + Complex.I * ((C q).im : ℂ) :=
      funext fun q => by linear_combination (Complex.re_add_im (C q)).symm
    rw [this]
    exact (Complex.continuous_ofReal.comp_continuousOn hC_c1.1.continuousOn).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hC_c1.2.continuousOn))
  have hTD := theorem7_zero_defects_imply_nonvanishing_weyl_and_typeD hμ
    hE_re hE_im hA_c hC_c hL_c
    (fun q hq => (hT_zero q hq).1) (fun q hq => (hT_zero q hq).2)
    hMp_def hMm_def hL3 hL4 hB1_z hB1_zb hExistsNe
  intro p hp
  rcases hTD p hp with ⟨hMp, hMm, hEne, hRp, hRm, hQ⟩
  exact ⟨(hT_zero p hp).1, (hT_zero p hp).2, hMp, hMm, hEne, hRp, hRm, hQ⟩

/-- Universal 1-jet Virasoro Wirtinger identity:
`∂_μ L = 2 (∂_μ a) L - (1 / 2) (L² + S_z² + j_z²) - (virasoroSym + i virasoroIm) / (4 U V)`. -/
theorem virasoro_dz_areaGrad_identity
    {μ : ℝ} (hμ : μ ≠ 0) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU2 : ContDiffAt ℝ 2 U p) (hV2 : ContDiffAt ℝ 2 V p)
    (hUp : U p ≠ 0) (hVp : V p ≠ 0) :
    dzConformal μ (wirtingerAreaGrad μ U V) p =
      2 * dzConformal μ (fun q => (a q : ℂ)) p * wirtingerAreaGrad μ U V p -
        (1 / 2 : ℂ) * ((wirtingerAreaGrad μ U V p) ^ 2 +
          (wirtingerRatioGrad μ U V p) ^ 2 + (wirtingerTwist μ V Y p) ^ 2) -
        ((virasoroSym μ U V a Y p : ℂ) + Complex.I * (virasoroIm μ U V a Y p : ℂ)) /
          (4 * (U p : ℂ) * (V p : ℂ)) := by
  have hdU : DifferentiableAt ℝ U p := hU2.differentiableAt (by decide)
  have hdV : DifferentiableAt ℝ V p := hV2.differentiableAt (by decide)
  have hdxU : DifferentiableAt ℝ (dxConformal U) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hU2).differentiableAt (by decide)
  have hdyU : DifferentiableAt ℝ (dyConformal U) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hU2).differentiableAt (by decide)
  have hdxV : DifferentiableAt ℝ (dxConformal V) p :=
    (dir_contDiffAt_fd (k := 1) (directions 0) hV2).differentiableAt (by decide)
  have hdyV : DifferentiableAt ℝ (dyConformal V) p :=
    (dir_contDiffAt_fd (k := 1) (directions 1) hV2).differentiableAt (by decide)
  have hcommU := dx_dy_comm_fd hU2
  have hcommV := dx_dy_comm_fd hV2
  have hdUx := diffAt_div_fd hdxU hdU hUp
  have hdUy := diffAt_div_fd hdyU hdU hUp
  have hdVx := diffAt_div_fd hdxV hdV hVp
  have hdVy := diffAt_div_fd hdyV hdV hVp
  have h_dx_Ux : dxConformal (fun q => dxConformal U q / U q) p =
      (dxConformal (dxConformal U) p * U p - (dxConformal U p) ^ 2) / (U p) ^ 2 := by
    simpa [dxConformal, sq] using dir_div_fd (directions 0) hdxU hdU hUp
  have h_dy_Uy : dyConformal (fun q => dyConformal U q / U q) p =
      (dyConformal (dyConformal U) p * U p - (dyConformal U p) ^ 2) / (U p) ^ 2 := by
    simpa [dyConformal, sq] using dir_div_fd (directions 1) hdyU hdU hUp
  have h_dx_Uy : dxConformal (fun q => dyConformal U q / U q) p =
      (dxConformal (dyConformal U) p * U p - dyConformal U p * dxConformal U p) / (U p) ^ 2 := by
    simpa [dxConformal] using dir_div_fd (directions 0) hdyU hdU hUp
  have h_dy_Ux : dyConformal (fun q => dxConformal U q / U q) p =
      (dxConformal (dyConformal U) p * U p - dxConformal U p * dyConformal U p) / (U p) ^ 2 := by
    have h := dir_div_fd (directions 1) hdxU hdU hUp
    unfold dyConformal at hcommU ⊢; rw [h, ← hcommU]
  have h_dx_Vx : dxConformal (fun q => dxConformal V q / V q) p =
      (dxConformal (dxConformal V) p * V p - (dxConformal V p) ^ 2) / (V p) ^ 2 := by
    simpa [dxConformal, sq] using dir_div_fd (directions 0) hdxV hdV hVp
  have h_dy_Vy : dyConformal (fun q => dyConformal V q / V q) p =
      (dyConformal (dyConformal V) p * V p - (dyConformal V p) ^ 2) / (V p) ^ 2 := by
    simpa [dyConformal, sq] using dir_div_fd (directions 1) hdyV hdV hVp
  have h_dx_Vy : dxConformal (fun q => dyConformal V q / V q) p =
      (dxConformal (dyConformal V) p * V p - dyConformal V p * dxConformal V p) / (V p) ^ 2 := by
    simpa [dxConformal] using dir_div_fd (directions 0) hdyV hdV hVp
  have h_dy_Vx : dyConformal (fun q => dxConformal V q / V q) p =
      (dxConformal (dyConformal V) p * V p - dxConformal V p * dyConformal V p) / (V p) ^ 2 := by
    have h := dir_div_fd (directions 1) hdxV hdV hVp
    unfold dyConformal at hcommV ⊢; rw [h, ← hcommV]
  have hL_re : (fun q => (wirtingerAreaGrad μ U V q).re) =
      fun q => (1 / 2) * μ⁻¹ * (dxConformal U q / U q + dxConformal V q / V q) := by
    funext q; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re]; ring
  have hL_im : (fun q => (wirtingerAreaGrad μ U V q).im) =
      fun q => -(1 / 2) * (dyConformal U q / U q + dyConformal V q / V q) := by
    funext q; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
    simp [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im]; ring
  have hdiv_UV (z : ℂ) : z / (4 * (U p : ℂ) * (V p : ℂ)) =
      z / (((4 * U p * V p : ℝ) : ℂ)) := by push_cast; ring_nf
  have hdiv_V2 (z : ℂ) : z / ((V p : ℂ) ^ 2) = z / (((V p) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  apply Complex.ext
  · rw [dzConformal_re, hL_re, hL_im]
    unfold wirtingerAreaGrad wirtingerRatioGrad wirtingerTwist virasoroSym virasoroIm
    rw [dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal,
      hdiv_UV, hdiv_V2]
    simp only [sq, ← Complex.ofReal_inv, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    dsimp only [dxConformal, dyConformal] at h_dx_Ux h_dy_Uy h_dx_Vx h_dy_Vy hdUx hdUy hdVx hdVy ⊢
    rw [directional_mul_real (directions 0) (differentiableAt_const _) (hdUx.fun_add hdVx),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 0) hdUx hdVx,
      directional_mul_real (directions 1) (differentiableAt_const _) (hdUy.fun_add hdVy),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 1) hdUy hdVy]
    simp only [sq] at h_dx_Ux h_dy_Uy h_dx_Vx h_dy_Vy
    rw [h_dx_Ux, h_dx_Vx, h_dy_Uy, h_dy_Vy]
    norm_num
    field_simp [hUp, hVp, hμ]
    ring
  · rw [dzConformal_im, hL_re, hL_im]
    unfold wirtingerAreaGrad wirtingerRatioGrad wirtingerTwist virasoroSym virasoroIm
    rw [dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal,
      hdiv_UV, hdiv_V2]
    simp only [sq, ← Complex.ofReal_inv, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    dsimp only [dxConformal, dyConformal] at h_dx_Uy h_dy_Ux h_dx_Vy h_dy_Vx hdUx hdUy hdVx hdVy ⊢
    rw [directional_mul_real (directions 0) (differentiableAt_const _) (hdUy.fun_add hdVy),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 0) hdUy hdVy, h_dx_Uy, h_dx_Vy,
      directional_mul_real (directions 1) (differentiableAt_const _) (hdUx.fun_add hdVx),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 1) hdUx hdVx, h_dy_Ux, h_dy_Vx]
    norm_num
    field_simp [hUp, hVp, hμ]
    ring

/-- **Theorem 12 — Universal Hyperbolic Curvature Identity on Every `N = 2` Einstein–Virasoro Solution**:
For **every** `C³` solution `(U, V, a, Y)` of `(conformalEqV, conformalEqU, conformalEqY,
conformalEqA, virasoroSym, virasoroIm) = 0` (`U ≠ 0`, `V ≠ 0`, `μ ≠ 0`, `0 < Λ`, arbitrary `J`),
`n² = wirtingerCosmoWeightSq μ Λ U V a` satisfies the `log`-free Wirtinger curvature identity
`(n²)(Δ_μ(n²)) - |∇(n²)|_μ² = 8 (n²)³ + (Λ / 3) e^{6a} ‖E‖² ≥ 8 (n²)³`
(equivalently `∂_μ ∂̄_μ ln(n²) = 2 n² + (Λ / 12) e^{6a} ‖E‖² / (n²)² ≥ 2 n²`, proving that
`n² |dz|²` has Gauss curvature `≤ -4` everywhere). -/
theorem theorem12_hyperbolic_curvature_cosmo_weight
    {μ Λ : ℝ} (hμ : μ ≠ 0) (hΛ : 0 < Λ)
    {U V a Y : OrbitPlane → ℝ} {Ωopen : Set OrbitPlane} {p : OrbitPlane}
    (hO : IsOpen Ωopen) (hp : p ∈ Ωopen)
    (hU3 : ContDiffOn ℝ 3 U Ωopen) (hV3 : ContDiffOn ℝ 3 V Ωopen)
    (ha2 : ContDiffOn ℝ 2 a Ωopen) (hY2 : ContDiffOn ℝ 2 Y Ωopen)
    (hU_ne : ∀ q ∈ Ωopen, U q ≠ 0) (hV_ne : ∀ q ∈ Ωopen, V q ≠ 0)
    (heqV : ∀ q ∈ Ωopen, conformalEqV μ Λ U V a Y q = 0)
    (heqU : ∀ q ∈ Ωopen, conformalEqU μ Λ U V a Y q = 0)
    (heqY : ∀ q ∈ Ωopen, conformalEqY μ U V Y q = 0)
    (heqA : ∀ q ∈ Ωopen, conformalEqA μ U V a Y q = 0)
    (hvirS : ∀ q ∈ Ωopen, virasoroSym μ U V a Y q = 0)
    (hvirI : ∀ q ∈ Ωopen, virasoroIm μ U V a Y q = 0) :
    let n2 := wirtingerCosmoWeightSq μ Λ U V a
    let E := wirtingerSelfDualWeyl μ Λ U V a Y
    (n2 p : ℂ) * dzConformal μ (dbarConformal μ (fun q => (n2 q : ℂ))) p -
        dzConformal μ (fun q => (n2 q : ℂ)) p * dbarConformal μ (fun q => (n2 q : ℂ)) p =
      ((2 * (n2 p) ^ 3 +
          (Λ / 12) * Real.exp (6 * a p) * Complex.normSq (E p) : ℝ) : ℂ) ∧
    8 * (n2 p) ^ 3 ≤ n2 p * conformalLaplacian μ n2 p - conformalDot μ n2 n2 p := by
  dsimp only
  set n2 := wirtingerCosmoWeightSq μ Λ U V a
  set L := wirtingerAreaGrad μ U V
  set Sz := wirtingerRatioGrad μ U V
  set jz := wirtingerTwist μ V Y
  set E := wirtingerSelfDualWeyl μ Λ U V a Y
  -- First establish the 1-jet formula for dzConformal μ n2 on all of Ωopen:
  have hdz_n2_on : ∀ q ∈ Ωopen,
      dzConformal μ (fun r => (n2 r : ℂ)) q =
        (2 * dzConformal μ (fun r => (a r : ℂ)) q - (3 / 2 : ℂ) * L q) * (n2 q : ℂ) -
          (1 / 2 : ℂ) * ((Sz q) ^ 2 + (jz q) ^ 2) * starRingEnd ℂ (L q) := by
    intro q hq
    have hnh := hO.mem_nhds hq
    have hU2q : ContDiffAt ℝ 2 U q := (hU3.contDiffAt hnh).of_le (by norm_num)
    have hV2q : ContDiffAt ℝ 2 V q := (hV3.contDiffAt hnh).of_le (by norm_num)
    have ha2q : ContDiffAt ℝ 2 a q := ha2.contDiffAt hnh
    have hY2q : ContDiffAt ℝ 2 Y q := hY2.contDiffAt hnh
    -- ComplexDiffAt of L at q:
    have hdU := hU2q.differentiableAt (by decide)
    have hdV := hV2q.differentiableAt (by decide)
    have hdxU := (dir_contDiffAt_fd (k := 1) (directions 0) hU2q).differentiableAt (by decide)
    have hdyU := (dir_contDiffAt_fd (k := 1) (directions 1) hU2q).differentiableAt (by decide)
    have hdxV := (dir_contDiffAt_fd (k := 1) (directions 0) hV2q).differentiableAt (by decide)
    have hdyV := (dir_contDiffAt_fd (k := 1) (directions 1) hV2q).differentiableAt (by decide)
    have hL_dq : ComplexDiffAt L q := by
      refine ⟨?_, ?_⟩
      · have : (fun r => (L r).re) =
            fun r => (1 / 2) * μ⁻¹ * (dxConformal U r / U r + dxConformal V r / V r) := by
          funext r; dsimp only [L]; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
          simp [Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re]; ring
        rw [this]
        exact (differentiableAt_const _).fun_mul
          ((diffAt_div_fd hdxU hdU (hU_ne q hq)).fun_add (diffAt_div_fd hdxV hdV (hV_ne q hq)))
      · have : (fun r => (L r).im) =
            fun r => -(1 / 2) * (dyConformal U r / U r + dyConformal V r / V r) := by
          funext r; dsimp only [L]; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
          simp [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im]; ring
        rw [this]
        exact (differentiableAt_const _).fun_mul
          ((diffAt_div_fd hdyU hdU (hU_ne q hq)).fun_add (diffAt_div_fd hdyV hdV (hV_ne q hq)))
    have hd_a := ha2q.differentiableAt (by decide)
    have hd_2a : DifferentiableAt ℝ (fun r => 2 * a r) q := (differentiableAt_const 2).fun_mul hd_a
    have hexp_d : ComplexDiffAt (fun r => (Real.exp (2 * a r) : ℂ)) q :=
      ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp q hd_2a)
    have hn2_fn : (fun r => (n2 r : ℂ)) =
        fun r => L r * starRingEnd ℂ (L r) + ((Λ / 3 : ℝ) : ℂ) * (Real.exp (2 * a r) : ℂ) := by
      funext r; dsimp only [n2]; unfold wirtingerCosmoWeightSq
      rw [Complex.ofReal_add, ← Complex.mul_conj (L r), Complex.ofReal_mul]
    have hdz_L := virasoro_dz_areaGrad_identity (a := a) (Y := Y) hμ hU2q hV2q
      (hU_ne q hq) (hV_ne q hq)
    rw [hvirS q hq, hvirI q hq] at hdz_L
    simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_div, sub_zero] at hdz_L
    -- Note (B4a) does not depend on lam (take lam := 0? Wait: hCoul requires Lap lam = ..., wait!):
    -- Look! Does (B4a) depend on lam? Let's prove (B4a) or extract it: wait — conformal_wirtinger_b3_b4_of_einstein
    -- took hCoul on lam, OR we can prove dbar L directly? Wait: at a SINGLE point q, ANY quadratic
    -- polynomial lam_q(x, y) := c_q * (y - q.2)^2 / 2 satisfies conformalLaplacian μ lam_q q = c_q!!
    let c_q : ℝ := 2 * μ⁻¹ *
      ((dxConformal V q / V q) * (dyConformal Y q / (V q) ^ 2) -
        (dyConformal V q / V q) * (dxConformal Y q / (V q) ^ 2))
    let lam_q : OrbitPlane → ℝ := fun r => (c_q / 2) * ((r.2 - q.2) * (r.2 - q.2))
    have hlam_q2 : ContDiffAt ℝ 2 lam_q q := by
      dsimp only [lam_q]
      exact contDiffAt_const.mul
        ((contDiff_snd.contDiffAt.sub contDiffAt_const).mul
          (contDiff_snd.contDiffAt.sub contDiffAt_const))
    have hCoul_q : conformalLaplacian μ lam_q q = c_q := by
      have hfd_q (r : OrbitPlane) : HasFDerivAt lam_q _ r :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := r).sub_const q.2).mul
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := r).sub_const q.2)).const_mul (c_q / 2)
      have hdx_lq : dxConformal lam_q = fun _ => 0 := by
        funext r; unfold dxConformal directional
        rw [(hfd_q r).fderiv]; simp [directions, Prolate.radial]
      have hdy_lq : dyConformal lam_q = fun r => c_q * (r.2 - q.2) := by
        funext r; unfold dyConformal directional
        rw [(hfd_q r).fderiv]; simp [directions, Prolate.polar]; ring
      unfold conformalLaplacian
      rw [hdx_lq, hdy_lq]
      have h0 : dxConformal (fun _ : OrbitPlane => (0 : ℝ)) q = 0 := directional_const 0
      have h1 : dyConformal (fun r : OrbitPlane => c_q * (r.2 - q.2)) q = c_q := by
        unfold dyConformal directional
        have hm : HasFDerivAt (fun r : OrbitPlane => c_q * (r.2 - q.2)) _ q :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q).sub_const q.2).const_mul c_q
        rw [hm.fderiv]; simp [directions, Prolate.polar]
      rw [h0, h1]; ring
    have hb4 := (conformal_wirtinger_b3_b4_of_einstein hμ hU2q hV2q ha2q hY2q hlam_q2
      (hU_ne q hq) (hV_ne q hq) (heqV q hq) (heqU q hq) (heqY q hq) (heqA q hq) hCoul_q).1
    have hdz_2a : dzConformal μ (fun r => ((2 * a r : ℝ) : ℂ)) q =
        2 * dzConformal μ (fun r => (a r : ℂ)) q := by
      have : (fun r => ((2 * a r : ℝ) : ℂ)) = fun r => (2 : ℂ) * (a r : ℂ) := by
        funext r; push_cast; rfl
      rw [this, dzConformal_const_mul μ 2 (ComplexDiffAt.ofReal hd_a)]
    rw [hn2_fn,
      dzConformal_add μ (hL_dq.mul hL_dq.conj) ((ComplexDiffAt.const _ q).mul hexp_d),
      dzConformal_mul μ hL_dq hL_dq.conj,
      dzConformal_const_mul μ ((Λ / 3 : ℝ) : ℂ) hexp_d,
      dzConformal_exp_ofReal μ hd_2a, hdz_2a]
    dsimp only [L, Sz, jz, n2] at hdz_L hb4 ⊢
    rw [hdz_L, hb4]
    unfold wirtingerCosmoWeightSq
    rw [Complex.ofReal_add, ← Complex.mul_conj (wirtingerAreaGrad μ U V q), Complex.ofReal_mul]
    have hΛ3 : ((Λ / 3 : ℝ) : ℂ) = (Λ : ℂ) / 3 := by push_cast; ring
    rw [hΛ3]
    ring
  -- Now differentiate dbar_n2 (conjugate of dz_n2) or differentiate dz_n2 with dbarConformal μ at p!
  have hnh_p := hO.mem_nhds hp
  have hU2p : ContDiffAt ℝ 2 U p := (hU3.contDiffAt hnh_p).of_le (by norm_num)
  have hV2p : ContDiffAt ℝ 2 V p := (hV3.contDiffAt hnh_p).of_le (by norm_num)
  have ha2p : ContDiffAt ℝ 2 a p := ha2.contDiffAt hnh_p
  have hY2p : ContDiffAt ℝ 2 Y p := hY2.contDiffAt hnh_p
  -- Construct local quadratic Coulomb gauge lam_p at p:
  let c_p : ℝ := 2 * μ⁻¹ *
    ((dxConformal V p / V p) * (dyConformal Y p / (V p) ^ 2) -
      (dyConformal V p / V p) * (dxConformal Y p / (V p) ^ 2))
  let lam_p : OrbitPlane → ℝ := fun r => (c_p / 2) * ((r.2 - p.2) * (r.2 - p.2))
  have hlam_p2 : ContDiffAt ℝ 2 lam_p p :=
    contDiffAt_const.mul
      ((contDiff_snd.contDiffAt.sub contDiffAt_const).mul
        (contDiff_snd.contDiffAt.sub contDiffAt_const))
  have hfd_p (r : OrbitPlane) : HasFDerivAt lam_p _ r :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := r).sub_const p.2).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := r).sub_const p.2)).const_mul (c_p / 2)
  have hCoul_p : conformalLaplacian μ lam_p p = c_p := by
    have hdx_lp : dxConformal lam_p = fun _ => 0 := by
      funext r; unfold dxConformal directional
      rw [(hfd_p r).fderiv]; simp [directions, Prolate.radial]
    have hdy_lp : dyConformal lam_p = fun r => c_p * (r.2 - p.2) := by
      funext r; unfold dyConformal directional
      rw [(hfd_p r).fderiv]; simp [directions, Prolate.polar]; ring
    unfold conformalLaplacian; rw [hdx_lp, hdy_lp]
    have h0 : dxConformal (fun _ : OrbitPlane => (0 : ℝ)) p = 0 := directional_const 0
    have h1 : dyConformal (fun r : OrbitPlane => c_p * (r.2 - p.2)) p = c_p := by
      unfold dyConformal directional
      have hm : HasFDerivAt (fun r : OrbitPlane => c_p * (r.2 - p.2)) _ p :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p).sub_const p.2).const_mul c_p
      rw [hm.fderiv]; simp [directions, Prolate.polar]
    rw [h0, h1]; ring
  have hB_all := conformal_wirtinger_b3_b4_of_einstein hμ hU2p hV2p ha2p hY2p hlam_p2
    (hU_ne p hp) (hV_ne p hp) (heqV p hp) (heqU p hp) (heqY p hp) (heqA p hp) hCoul_p
  -- C² regularity of n2 at p (since U, V are C³ and a is C²):
  have hn2_c2 : ContDiffAt ℝ 2 n2 p := by
    dsimp only [n2]; unfold wirtingerCosmoWeightSq
    have hL_re_fn : ∀ q, Complex.normSq (wirtingerAreaGrad μ U V q) =
        ((1 / 2) * μ⁻¹ * (dxConformal U q / U q + dxConformal V q / V q)) ^ 2 +
          (-(1 / 2) * (dyConformal U q / U q + dyConformal V q / V q)) ^ 2 := by
      intro q; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
      simp [Complex.normSq_apply, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hL_re_fn]
    have hU3p := hU3.contDiffAt hnh_p
    have hV3p := hV3.contDiffAt hnh_p
    have hUx2 : ContDiffAt ℝ 2 (dxConformal U) p := dir_contDiffAt_fd (k := 2) (directions 0) hU3p
    have hUy2 : ContDiffAt ℝ 2 (dyConformal U) p := dir_contDiffAt_fd (k := 2) (directions 1) hU3p
    have hVx2 : ContDiffAt ℝ 2 (dxConformal V) p := dir_contDiffAt_fd (k := 2) (directions 0) hV3p
    have hVy2 : ContDiffAt ℝ 2 (dyConformal V) p := dir_contDiffAt_fd (k := 2) (directions 1) hV3p
    have hq1 := (hUx2.div hU2p (hU_ne p hp)).add (hVx2.div hV2p (hV_ne p hp))
    have hq2' := (hUy2.div hU2p (hU_ne p hp)).add (hVy2.div hV2p (hV_ne p hp))
    exact (((contDiffAt_const.mul hq1).pow 2).add ((contDiffAt_const.mul hq2').pow 2)).add
      (contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp p (contDiffAt_const.mul ha2p)))
  have hcomm_n2 : dzConformal μ (dbarConformal μ (fun q => (n2 q : ℂ))) p =
      dbarConformal μ (dzConformal μ (fun q => (n2 q : ℂ))) p :=
    (dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ hn2_c2
      (contDiffAt_const (c := (0 : ℝ)))).symm
  -- Differentiability of L, Sz, jz, dz a, n2 at p:
  have hdU := hU2p.differentiableAt (by decide)
  have hdV := hV2p.differentiableAt (by decide)
  have hdxU := (dir_contDiffAt_fd (k := 1) (directions 0) hU2p).differentiableAt (by decide)
  have hdyU := (dir_contDiffAt_fd (k := 1) (directions 1) hU2p).differentiableAt (by decide)
  have hdxV := (dir_contDiffAt_fd (k := 1) (directions 0) hV2p).differentiableAt (by decide)
  have hdyV := (dir_contDiffAt_fd (k := 1) (directions 1) hV2p).differentiableAt (by decide)
  have hdxY := (dir_contDiffAt_fd (k := 1) (directions 0) hY2p).differentiableAt (by decide)
  have hdyY := (dir_contDiffAt_fd (k := 1) (directions 1) hY2p).differentiableAt (by decide)
  have hdUx := diffAt_div_fd hdxU hdU (hU_ne p hp)
  have hdUy := diffAt_div_fd hdyU hdU (hU_ne p hp)
  have hdVx := diffAt_div_fd hdxV hdV (hV_ne p hp)
  have hdVy := diffAt_div_fd hdyV hdV (hV_ne p hp)
  have hV2_ne : (V p) ^ 2 ≠ 0 := pow_ne_zero 2 (hV_ne p hp)
  have hdYx := diffAt_div_fd hdxY (hdV.fun_pow 2) hV2_ne
  have hdYy := diffAt_div_fd hdyY (hdV.fun_pow 2) hV2_ne
  have hL_d : ComplexDiffAt L p := by
    refine ⟨?_, ?_⟩
    · have : (fun r => (L r).re) =
          fun r => (1 / 2) * μ⁻¹ * (dxConformal U r / U r + dxConformal V r / V r) := by
        funext r; dsimp only [L]; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
        simp [Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re]; ring
      rw [this]; exact (differentiableAt_const _).fun_mul (hdUx.fun_add hdVx)
    · have : (fun r => (L r).im) =
          fun r => -(1 / 2) * (dyConformal U r / U r + dyConformal V r / V r) := by
        funext r; dsimp only [L]; unfold wirtingerAreaGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
        simp [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im]; ring
      rw [this]; exact (differentiableAt_const _).fun_mul (hdUy.fun_add hdVy)
  have hSz_d : ComplexDiffAt Sz p := by
    refine ⟨?_, ?_⟩
    · have : (fun r => (Sz r).re) =
          fun r => (1 / 2) * μ⁻¹ * (dxConformal V r / V r - dxConformal U r / U r) := by
        funext r; dsimp only [Sz]; unfold wirtingerRatioGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
        simp [Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re]; ring
      rw [this]; exact (differentiableAt_const _).fun_mul (hdVx.fun_sub hdUx)
    · have : (fun r => (Sz r).im) =
          fun r => -(1 / 2) * (dyConformal V r / V r - dyConformal U r / U r) := by
        funext r; dsimp only [Sz]; unfold wirtingerRatioGrad; rw [dzConformal_ofReal, dzConformal_ofReal]
        simp [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im]; ring
      rw [this]; exact (differentiableAt_const _).fun_mul (hdVy.fun_sub hdUy)
  have hjz_d : ComplexDiffAt jz p := by
    refine ⟨?_, ?_⟩
    · have : (fun r => (jz r).re) = fun r => (1 / 2) * μ⁻¹ * (dxConformal Y r / (V r) ^ 2) := by
        funext r; dsimp only [jz]; unfold wirtingerTwist; rw [dzConformal_ofReal]
        have hdiv (z : ℂ) : z / ((V r : ℂ) ^ 2) = z / (((V r) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hdiv]
        simp only [← Complex.ofReal_inv, Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
        norm_num; ring
      rw [this]; exact (differentiableAt_const _).fun_mul hdYx
    · have : (fun r => (jz r).im) = fun r => -(1 / 2) * (dyConformal Y r / (V r) ^ 2) := by
        funext r; dsimp only [jz]; unfold wirtingerTwist; rw [dzConformal_ofReal]
        have hdiv (z : ℂ) : z / ((V r : ℂ) ^ 2) = z / (((V r) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hdiv]
        simp only [← Complex.ofReal_inv, Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
        norm_num; ring
      rw [this]; exact (differentiableAt_const _).fun_mul hdYy
  have hdza_d : ComplexDiffAt (dzConformal μ (fun r => (a r : ℂ))) p :=
    complexDiffAt_dz_of_c2 μ ha2p (contDiffAt_const (c := (0 : ℝ)))
  have hn2_d : ComplexDiffAt (fun r => (n2 r : ℂ)) p :=
    ComplexDiffAt.ofReal (hn2_c2.differentiableAt (by decide))
  -- Rewrite dbarConformal μ (dzConformal μ n2) p by local eventual equality on Ωopen!
  let G : OrbitPlane → ℂ := fun q =>
    (2 * dzConformal μ (fun r => (a r : ℂ)) q - (3 / 2 : ℂ) * L q) * (n2 q : ℂ) -
      (1 / 2 : ℂ) * (Sz q * Sz q + jz q * jz q) * starRingEnd ℂ (L q)
  have hdbar_congr : dbarConformal μ (dzConformal μ (fun q => (n2 q : ℂ))) p =
      dbarConformal μ G p := by
    have hre_ev : (fun q => (dzConformal μ (fun r => (n2 r : ℂ)) q).re) =ᶠ[𝓝 p]
        fun q => (G q).re := by
      filter_upwards [hnh_p] with q hq
      rw [hdz_n2_on q hq]; dsimp only [G]; simp only [sq]
    have him_ev : (fun q => (dzConformal μ (fun r => (n2 r : ℂ)) q).im) =ᶠ[𝓝 p]
        fun q => (G q).im := by
      filter_upwards [hnh_p] with q hq
      rw [hdz_n2_on q hq]; dsimp only [G]; simp only [sq]
    apply Complex.ext
    · rw [dbarConformal_re, dbarConformal_re]
      unfold dxConformal dyConformal
      rw [directional_congr (directions 0) hre_ev, directional_congr (directions 1) him_ev]
    · rw [dbarConformal_im, dbarConformal_im]
      unfold dxConformal dyConformal
      rw [directional_congr (directions 0) him_ev, directional_congr (directions 1) hre_ev]
  have hdbar_n2_p : dbarConformal μ (fun q => (n2 q : ℂ)) p =
      starRingEnd ℂ (dzConformal μ (fun q => (n2 q : ℂ)) p) := by
    have : (fun q => (n2 q : ℂ)) = fun q => starRingEnd ℂ ((n2 q : ℂ)) :=
      funext fun q => (Complex.conj_ofReal (n2 q)).symm
    conv_lhs => rw [this]
    exact dbarConformal_conj μ (fun q => (n2 q : ℂ)) p
  have hdbar_L : dbarConformal μ L p =
      -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) - L p * starRingEnd ℂ (L p) := by
    have h1 : L = fun q => starRingEnd ℂ (starRingEnd ℂ (L q)) :=
      funext fun q => (starRingEnd_self_apply _).symm
    rw [h1, dbarConformal_conj]; dsimp only [L] at hB_all ⊢
    rw [hB_all.1]
    simp only [map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hdbar_Lb : dbarConformal μ (fun q => starRingEnd ℂ (L q)) p =
      2 * dbarConformal μ (fun r => (a r : ℂ)) p * starRingEnd ℂ (L p) -
        (1 / 2 : ℂ) * (starRingEnd ℂ (L p) ^ 2 + starRingEnd ℂ (Sz p) ^ 2 +
          starRingEnd ℂ (jz p) ^ 2) := by
    rw [dbarConformal_conj]
    have hdz_Lp := virasoro_dz_areaGrad_identity (a := a) (Y := Y) hμ hU2p hV2p
      (hU_ne p hp) (hV_ne p hp)
    rw [hvirS p hp, hvirI p hp] at hdz_Lp
    simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_div, sub_zero] at hdz_Lp
    dsimp only [L, Sz, jz]
    rw [hdz_Lp]
    have hdza_c : starRingEnd ℂ (dzConformal μ (fun q => (a q : ℂ)) p) =
        dbarConformal μ (fun q => (a q : ℂ)) p := by
      rw [← dbarConformal_conj]
      have : (fun q => starRingEnd ℂ ((a q : ℂ))) = fun q => (a q : ℂ) :=
        funext fun q => Complex.conj_ofReal (a q)
      rw [this]
    simp only [map_sub, map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat, hdza_c]
  have hdbar_dza : 2 * dbarConformal μ (dzConformal μ (fun r => (a r : ℂ))) p =
      (1 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * (((E p).re : ℂ) - (Λ : ℂ) / 3) := by
    rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ ha2p
      (contDiffAt_const (c := (0 : ℝ)))]
    exact hB_all.2.1
  have hdbar_Sz : dbarConformal μ Sz p =
      -(1 / 2 : ℂ) * starRingEnd ℂ (L p) * Sz p -
        (1 / 2 : ℂ) * L p * starRingEnd ℂ (Sz p) - (Complex.normSq (jz p) : ℂ) := by
    dsimp only [Sz, L, jz]; linear_combination hB_all.2.2.2.1
  -- Extract hdbar_jz from hB3_A at lam_p (note lam_p p = 0 and dbar lam_p p = 0!):
  have hdbar_jz : dbarConformal μ jz p =
      (Sz p + (1 / 2 : ℂ) * L p) * starRingEnd ℂ (jz p) -
        (1 / 2 : ℂ) * starRingEnd ℂ (L p) * jz p := by
    have hA_b3 := hB_all.2.2.2.2.1
    have hlp0 : lam_p p = 0 := by dsimp only [lam_p]; ring
    have hdxlp : dxConformal lam_p p = 0 := by
      unfold dxConformal directional
      rw [(hfd_p p).fderiv]; simp [directions, Prolate.radial]
    have hdylp : dyConformal lam_p p = 0 := by
      unfold dyConformal directional
      rw [(hfd_p p).fderiv]; simp [directions, Prolate.polar]
    have hdzlp0 : dzConformal μ (fun q => (lam_p q : ℂ)) p = 0 := by
      rw [dzConformal_ofReal, hdxlp, hdylp]; simp
    have hdbar_nlamp0 : dbarConformal μ (fun q => (Real.exp (-lam_p q) : ℂ)) p = 0 := by
      rw [dbarConformal_exp_ofReal μ (hlam_p2.differentiableAt (by decide)).fun_neg]
      have : (fun q => ((-lam_p q : ℝ) : ℂ)) = fun q => -(lam_p q : ℂ) := by
        funext q; push_cast; rfl
      rw [this, dbarConformal_neg, dbarConformal_ofReal, hdxlp, hdylp]; simp
    have henl_d : ComplexDiffAt (fun q => (Real.exp (-lam_p q) : ℂ)) p :=
      ComplexDiffAt.ofReal ((Real.differentiable_exp.differentiableAt).comp p
        (hlam_p2.differentiableAt (by decide)).fun_neg)
    unfold coulombShearA coulombBoostDrift at hA_b3
    dsimp only [Sz, jz, L] at hSz_d hjz_d hdbar_Sz ⊢
    rw [dbarConformal_mul μ henl_d (hSz_d.add ((ComplexDiffAt.const Complex.I p).mul hjz_d)),
      hdbar_nlamp0, zero_mul, zero_add, hlp0, neg_zero, Real.exp_zero, Complex.ofReal_one,
      hdzlp0, add_zero,
      dbarConformal_add μ hSz_d ((ComplexDiffAt.const Complex.I p).mul hjz_d),
      dbarConformal_const_mul μ Complex.I hjz_d, hdbar_Sz] at hA_b3
    simp only [one_mul] at hA_b3
    have hnorm_jz : (Complex.normSq (wirtingerTwist μ V Y p) : ℂ) =
        wirtingerTwist μ V Y p * starRingEnd ℂ (wirtingerTwist μ V Y p) :=
      (Complex.mul_conj _).symm
    rw [hnorm_jz] at hA_b3
    simp only [map_add, map_mul, Complex.conj_I] at hA_b3
    -- Cancel non-I terms using I * I = -1, then cancel Complex.I:
    have hmulI : Complex.I * dbarConformal μ (wirtingerTwist μ V Y) p =
        Complex.I *
          ((wirtingerRatioGrad μ U V p + (1 / 2 : ℂ) * wirtingerAreaGrad μ U V p) *
              starRingEnd ℂ (wirtingerTwist μ V Y p) -
            (1 / 2 : ℂ) * starRingEnd ℂ (wirtingerAreaGrad μ U V p) *
              wirtingerTwist μ V Y p) := by
      linear_combination hA_b3 +
        (wirtingerTwist μ V Y p * starRingEnd ℂ (wirtingerTwist μ V Y p)) * Complex.I_mul_I
    exact mul_left_cancel₀ Complex.I_ne_zero hmulI
  -- Now expand dbarConformal μ G p and verify the exact polynomial identity!
  have hdbar_G : dbarConformal μ G p =
      (2 * dbarConformal μ (dzConformal μ (fun r => (a r : ℂ))) p -
          (3 / 2 : ℂ) * dbarConformal μ L p) * (n2 p : ℂ) +
        (2 * dzConformal μ (fun r => (a r : ℂ)) p - (3 / 2 : ℂ) * L p) *
          dbarConformal μ (fun q => (n2 q : ℂ)) p -
        (1 / 2 : ℂ) * ((2 * Sz p * dbarConformal μ Sz p + 2 * jz p * dbarConformal μ jz p) *
            starRingEnd ℂ (L p) +
          (Sz p * Sz p + jz p * jz p) * dbarConformal μ (fun q => starRingEnd ℂ (L q)) p) := by
    dsimp only [G]
    rw [dbarConformal_sub μ
        ((((ComplexDiffAt.const 2 p).mul hdza_d).sub ((ComplexDiffAt.const (3 / 2 : ℂ) p).mul hL_d)).mul hn2_d)
        (((ComplexDiffAt.const (1 / 2 : ℂ) p).mul ((hSz_d.mul hSz_d).add (hjz_d.mul hjz_d))).mul hL_d.conj),
      dbarConformal_mul μ
        (((ComplexDiffAt.const 2 p).mul hdza_d).sub ((ComplexDiffAt.const (3 / 2 : ℂ) p).mul hL_d)) hn2_d,
      dbarConformal_sub μ ((ComplexDiffAt.const 2 p).mul hdza_d)
        ((ComplexDiffAt.const (3 / 2 : ℂ) p).mul hL_d),
      dbarConformal_const_mul μ 2 hdza_d,
      dbarConformal_const_mul μ (3 / 2 : ℂ) hL_d,
      dbarConformal_mul μ
        ((ComplexDiffAt.const (1 / 2 : ℂ) p).mul ((hSz_d.mul hSz_d).add (hjz_d.mul hjz_d))) hL_d.conj,
      dbarConformal_const_mul μ (1 / 2 : ℂ) ((hSz_d.mul hSz_d).add (hjz_d.mul hjz_d)),
      dbarConformal_add μ (hSz_d.mul hSz_d) (hjz_d.mul hjz_d),
      dbarConformal_mul μ hSz_d hSz_d,
      dbarConformal_mul μ hjz_d hjz_d]
    ring
  have hIdC :
      (n2 p : ℂ) * dzConformal μ (dbarConformal μ (fun q => (n2 q : ℂ))) p -
          dzConformal μ (fun q => (n2 q : ℂ)) p * dbarConformal μ (fun q => (n2 q : ℂ)) p =
        ((2 * (n2 p) ^ 3 +
            (Λ / 12) * Real.exp (6 * a p) * Complex.normSq (E p) : ℝ) : ℂ) := by
    rw [hcomm_n2, hdbar_congr, hdbar_G, hdbar_dza, hdbar_L, hdbar_Sz, hdbar_jz, hdbar_Lb,
      hdbar_n2_p, hdz_n2_on p hp]
    have hdza_c : starRingEnd ℂ (dzConformal μ (fun q => (a q : ℂ)) p) =
        dbarConformal μ (fun q => (a q : ℂ)) p := by
      rw [← dbarConformal_conj]
      have : (fun q => starRingEnd ℂ ((a q : ℂ))) = fun q => (a q : ℂ) :=
        funext fun q => Complex.conj_ofReal (a q)
      rw [this]
    have hexp6 : Real.exp (6 * a p) = Real.exp (2 * a p) * Real.exp (2 * a p) * Real.exp (2 * a p) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hexp_inv : Real.exp (-(2 * a p)) = (Real.exp (2 * a p))⁻¹ := Real.exp_neg (2 * a p)
    have he2a_ne : Real.exp (2 * a p) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [E, n2, L, Sz, jz]
    unfold wirtingerSelfDualWeyl wirtingerCosmoWeightSq
    rw [hexp6, hexp_inv]
    simp only [map_sub, map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal, starRingEnd_self_apply, hdza_c]
    apply Complex.ext
    · simp only [Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, sq]
      norm_num
      field_simp [he2a_ne]
      ring
    · simp only [Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, sq]
      norm_num
      field_simp [he2a_ne]
      ring
  refine ⟨hIdC, ?_⟩
  -- Real coordinate form: 4 * Re(LHS) = n2 * Δ_μ n2 - |∇n2|_μ²!
  have hlap_n2 : dzConformal μ (dbarConformal μ (fun q => (n2 q : ℂ))) p =
      (1 / 4 : ℂ) * (conformalLaplacian μ n2 p : ℂ) := by
    have h := dzConformal_dbarConformal_eq_quarter_laplacian μ
      (F := fun q => (n2 q : ℂ)) hn2_c2 (contDiffAt_const (c := (0 : ℝ)))
    have hdir0 (v : OrbitPlane) : directional v (fun _ : OrbitPlane => (0 : ℝ)) = fun _ => 0 := by
      funext q; exact directional_const (0 : ℝ)
    have h0 : conformalLaplacian μ (fun _ => (0 : ℝ)) p = 0 := by
      simp [conformalLaplacian, dxConformal, dyConformal, hdir0]
    simpa [h0] using h
  have hdot_n2 : (dzConformal μ (fun q => (n2 q : ℂ)) p *
      dbarConformal μ (fun q => (n2 q : ℂ)) p).re =
      (1 / 4) * conformalDot μ n2 n2 p := by
    rw [dzConformal_ofReal, dbarConformal_ofReal]
    unfold conformalDot
    simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num; ring
  have hre_id := congrArg Complex.re hIdC
  rw [Complex.sub_re, hlap_n2, hdot_n2] at hre_id
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im] at hre_id
  have hextra_nn : 0 ≤ (Λ / 12) * Real.exp (6 * a p) * Complex.normSq (E p) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (Complex.normSq_nonneg _)
  linarith

/-- **Theorem 17 — Closed-Form Trigonometric Ahlfors–Schwarz Supersolution Identity on `(0, π)²`**:
For every `μ ≠ 0` and `p ∈ (0, π)²` (`sin p.1 ≠ 0`, `sin p.2 ≠ 0`),
`F(x, y) = trigHyperbolicDensity μ (x, y) = 1 / (4 μ² sin² x) + 1 / (4 sin² y)` satisfies the
exact rational identity
`4 F(p)³ - (F(p) Δ_μ F(p) - |∇F(p)|_μ²) / 2 = (μ² + 1) / (8 μ⁴ sin²(p.1) sin²(p.2)) > 0`
(equivalently `Δ_μ((1/2) ln F) < 4 F` everywhere on `(0, π)²`). -/
theorem theorem17_trig_hyperbolic_supersolution
    {μ : ℝ} (hμ : μ ≠ 0) {p : OrbitPlane}
    (hs1 : Real.sin p.1 ≠ 0) (hs2 : Real.sin p.2 ≠ 0) :
    let F := trigHyperbolicDensity μ
    4 * (F p) ^ 3 - (F p * conformalLaplacian μ F p - conformalDot μ F F p) / 2 =
      (μ ^ 2 + 1) / (8 * μ ^ 4 * (Real.sin p.1) ^ 2 * (Real.sin p.2) ^ 2) ∧
    (F p * conformalLaplacian μ F p - conformalDot μ F F p) / 2 < 4 * (F p) ^ 3 := by
  dsimp only
  have hφ1 : ∀ (c t : ℝ), c ≠ 0 → Real.sin t ≠ 0 →
      HasDerivAt (fun s => 1 / (c * (Real.sin s) ^ 2))
        (-(2 * Real.cos t) / (c * (Real.sin t) ^ 3)) t := by
    intro c t hc ht
    have hsin2 : HasDerivAt (fun s => (Real.sin s) ^ 2) (2 * Real.sin t * Real.cos t) t := by
      have hsq : (fun s => (Real.sin s) ^ 2) = fun s => Real.sin s * Real.sin s :=
        funext fun _ => sq _
      rw [hsq]
      have hm := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)
      have heq : Real.cos t * Real.sin t + Real.sin t * Real.cos t =
          2 * Real.sin t * Real.cos t := by ring
      rwa [heq] at hm
    have hden : HasDerivAt (fun s => c * (Real.sin s) ^ 2)
        (c * (2 * Real.sin t * Real.cos t)) t := hsin2.const_mul c
    have hne : c * (Real.sin t) ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 ht)
    have hdiv := (hasDerivAt_const t (1 : ℝ)).div hden hne
    have heq : (0 * (c * (Real.sin t) ^ 2) - 1 * (c * (2 * Real.sin t * Real.cos t))) /
          (c * (Real.sin t) ^ 2) ^ 2 =
        -(2 * Real.cos t) / (c * (Real.sin t) ^ 3) := by
      field_simp [hc, ht]; ring
    rwa [heq] at hdiv
  have hφ2 : ∀ (c t : ℝ), c ≠ 0 → Real.sin t ≠ 0 →
      HasDerivAt (fun s => -(2 * Real.cos s) / (c * (Real.sin s) ^ 3))
        ((2 * (Real.sin t) ^ 2 + 6 * (Real.cos t) ^ 2) / (c * (Real.sin t) ^ 4)) t := by
    intro c t hc ht
    have hnum : HasDerivAt (fun s => -(2 * Real.cos s)) (2 * Real.sin t) t := by
      have hm := ((Real.hasDerivAt_cos t).const_mul 2).neg
      have heq : -(2 * -Real.sin t) = 2 * Real.sin t := by ring
      rwa [heq] at hm
    have hsin3 : HasDerivAt (fun s => (Real.sin s) ^ 3)
        (3 * (Real.sin t) ^ 2 * Real.cos t) t := by
      have hsin2 : HasDerivAt (fun s => (Real.sin s) ^ 2) (2 * Real.sin t * Real.cos t) t := by
        have hsq : (fun s => (Real.sin s) ^ 2) = fun s => Real.sin s * Real.sin s :=
          funext fun _ => sq _
        rw [hsq]
        have hm : HasDerivAt (fun s => Real.sin s * Real.sin s) _ t :=
          (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)
        have heq : Real.cos t * Real.sin t + Real.sin t * Real.cos t =
            2 * Real.sin t * Real.cos t := by ring
        rwa [heq] at hm
      have hcb : (fun s => (Real.sin s) ^ 3) =
          fun s => (Real.sin s) ^ 2 * Real.sin s :=
        funext fun _ => by ring
      rw [hcb]
      have hm : HasDerivAt (fun s => (Real.sin s) ^ 2 * Real.sin s) _ t :=
        hsin2.mul (Real.hasDerivAt_sin t)
      have heq : 2 * Real.sin t * Real.cos t * Real.sin t +
          (Real.sin t) ^ 2 * Real.cos t =
          3 * (Real.sin t) ^ 2 * Real.cos t := by ring
      rwa [heq] at hm
    have hden : HasDerivAt (fun s => c * (Real.sin s) ^ 3)
        (c * (3 * (Real.sin t) ^ 2 * Real.cos t)) t := hsin3.const_mul c
    have hne : c * (Real.sin t) ^ 3 ≠ 0 := mul_ne_zero hc (pow_ne_zero 3 ht)
    have hdiv := hnum.div hden hne
    have heq : (2 * Real.sin t * (c * (Real.sin t) ^ 3) -
          -(2 * Real.cos t) * (c * (3 * (Real.sin t) ^ 2 * Real.cos t))) /
          (c * (Real.sin t) ^ 3) ^ 2 =
        (2 * (Real.sin t) ^ 2 + 6 * (Real.cos t) ^ 2) / (c * (Real.sin t) ^ 4) := by
      field_simp [hc, ht]; ring
    rwa [heq] at hdiv
  let U_trig : Set OrbitPlane := {q : OrbitPlane | Real.sin q.1 ≠ 0 ∧ Real.sin q.2 ≠ 0}
  have hU_open : IsOpen U_trig :=
    (isOpen_compl_singleton.preimage (Real.continuous_sin.comp continuous_fst)).inter
      (isOpen_compl_singleton.preimage (Real.continuous_sin.comp continuous_snd))
  have hpU : p ∈ U_trig := ⟨hs1, hs2⟩
  have hc1_ne : 4 * μ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hμ)
  have hc2_ne : (4 : ℝ) ≠ 0 := by norm_num
  have hF_fd : ∀ q ∈ U_trig,
      HasFDerivAt (trigHyperbolicDensity μ)
        ((-(2 * Real.cos q.1) / ((4 * μ ^ 2) * (Real.sin q.1) ^ 3)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(2 * Real.cos q.2) / (4 * (Real.sin q.2) ^ 3)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro q hq
    unfold trigHyperbolicDensity
    exact ((hφ1 (4 * μ ^ 2) q.1 hc1_ne hq.1).comp_hasFDerivAt q
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).add
      ((hφ1 4 q.2 hc2_ne hq.2).comp_hasFDerivAt q
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have hdx_on : ∀ q ∈ U_trig,
      dxConformal (trigHyperbolicDensity μ) q =
        -(2 * Real.cos q.1) / ((4 * μ ^ 2) * (Real.sin q.1) ^ 3) := by
    intro q hq
    unfold dxConformal directional
    rw [(hF_fd q hq).fderiv]
    simp [directions, Prolate.radial]
  have hdy_on : ∀ q ∈ U_trig,
      dyConformal (trigHyperbolicDensity μ) q =
        -(2 * Real.cos q.2) / (4 * (Real.sin q.2) ^ 3) := by
    intro q hq
    unfold dyConformal directional
    rw [(hF_fd q hq).fderiv]
    simp [directions, Prolate.polar]
  have hdxx : dxConformal (dxConformal (trigHyperbolicDensity μ)) p =
      (2 * (Real.sin p.1) ^ 2 + 6 * (Real.cos p.1) ^ 2) /
        ((4 * μ ^ 2) * (Real.sin p.1) ^ 4) := by
    have hev : dxConformal (trigHyperbolicDensity μ) =ᶠ[𝓝 p]
        fun q : OrbitPlane => -(2 * Real.cos q.1) / ((4 * μ ^ 2) * (Real.sin q.1) ^ 3) := by
      filter_upwards [hU_open.mem_nhds hpU] with q hq using hdx_on q hq
    change directional (directions 0) (dxConformal (trigHyperbolicDensity μ)) p = _
    rw [directional_congr (directions 0) hev]
    have hfd : HasFDerivAt
        (fun q : OrbitPlane => -(2 * Real.cos q.1) / ((4 * μ ^ 2) * (Real.sin q.1) ^ 3)) _ p :=
      (hφ2 (4 * μ ^ 2) p.1 hc1_ne hs1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    unfold directional; rw [hfd.fderiv]
    simp [directions, Prolate.radial]
  have hdyy : dyConformal (dyConformal (trigHyperbolicDensity μ)) p =
      (2 * (Real.sin p.2) ^ 2 + 6 * (Real.cos p.2) ^ 2) /
        (4 * (Real.sin p.2) ^ 4) := by
    have hev : dyConformal (trigHyperbolicDensity μ) =ᶠ[𝓝 p]
        fun q : OrbitPlane => -(2 * Real.cos q.2) / (4 * (Real.sin q.2) ^ 3) := by
      filter_upwards [hU_open.mem_nhds hpU] with q hq using hdy_on q hq
    change directional (directions 1) (dyConformal (trigHyperbolicDensity μ)) p = _
    rw [directional_congr (directions 1) hev]
    have hfd : HasFDerivAt
        (fun q : OrbitPlane => -(2 * Real.cos q.2) / (4 * (Real.sin q.2) ^ 3)) _ p :=
      (hφ2 4 p.2 hc2_ne hs2).comp_hasFDerivAt p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    unfold directional; rw [hfd.fderiv]
    simp [directions, Prolate.polar]
  have hid :
      4 * (trigHyperbolicDensity μ p) ^ 3 -
        (trigHyperbolicDensity μ p * conformalLaplacian μ (trigHyperbolicDensity μ) p -
          conformalDot μ (trigHyperbolicDensity μ) (trigHyperbolicDensity μ) p) / 2 =
      (μ ^ 2 + 1) / (8 * μ ^ 4 * (Real.sin p.1) ^ 2 * (Real.sin p.2) ^ 2) := by
    unfold conformalLaplacian conformalDot
    rw [hdxx, hdyy, hdx_on p hpU, hdy_on p hpU]
    unfold trigHyperbolicDensity
    have hcos1 : (Real.cos p.1) ^ 2 = 1 - (Real.sin p.1) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq p.1]
    have hcos2 : (Real.cos p.2) ^ 2 = 1 - (Real.sin p.2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq p.2]
    rw [← sq (-(2 * Real.cos p.1) / ((4 * μ ^ 2) * (Real.sin p.1) ^ 3)),
      ← sq (-(2 * Real.cos p.2) / (4 * (Real.sin p.2) ^ 3))]
    simp only [div_pow, neg_sq, mul_pow, hcos1, hcos2]
    field_simp [hμ, hs1, hs2]
    ring
  refine ⟨hid, ?_⟩
  have hpos : 0 < (μ ^ 2 + 1) / (8 * μ ^ 4 * (Real.sin p.1) ^ 2 * (Real.sin p.2) ^ 2) := by
    have h1 : 0 < μ ^ 2 + 1 := by positivity
    have h2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
    have h3 : 0 < (Real.sin p.1) ^ 2 := sq_pos_of_ne_zero hs1
    have h4 : 0 < (Real.sin p.2) ^ 2 := sq_pos_of_ne_zero hs2
    have h24 : 0 < μ ^ 4 := by nlinarith
    positivity
  linarith

end TruthMines.Results.KerrDeSitterUniqueness
end

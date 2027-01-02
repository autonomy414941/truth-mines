/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The exact horizon action-angle divergence identity, recovered from the
verified Kerr-de Sitter flagship asset at c9f123c2683d. Its independent
scalar proof is used with the native horizon curvature limit. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness

/-- **Theorem 37(a) — Exact Horizon Second-Variation Action-Angle Divergence Identity**:
For any `C²` functions `a, w : ℝ → ℝ` and `C¹` displacement `F : ℝ → ℝ` at `y ∈ ℝ`, setting
`k = a + w`, `V = exp w`, `ψ = exp a · F`, and `k_XX = -k''(y) - Λ e^{2 a(y)} - w'(y)² - jy² / 4`,
the conformal horizon second-variation density `e^{k(y)} (F'(y)² + k_XX F(y)²)` equals the
action-angle MOTS/geodesic-index density in `ψ` and `P = V²` minus `d/dy (e^{k(y)} a'(y) F(y)²)`. -/
public theorem horizon_second_variation_action_angle_identity
    (Λ jy : ℝ) {a w F : ℝ → ℝ} {y : ℝ}
    (ha2 : ContDiffAt ℝ 2 a y) (hw2 : ContDiffAt ℝ 2 w y) (hF1 : DifferentiableAt ℝ F y) :
    let k : ℝ → ℝ := fun η => a η + w η
    let V : ℝ → ℝ := fun η => Real.exp (w η)
    let ψ : ℝ → ℝ := fun η => Real.exp (a η) * F η
    let dP_dt : ℝ → ℝ := fun η => Real.exp (-k η) * deriv (fun ζ => (V ζ) ^ 2) η
    let k_XX : ℝ := -deriv (deriv k) y - Λ * Real.exp (2 * a y) - (deriv w y) ^ 2 - jy ^ 2 / 4
    Real.exp (k y) * ((deriv F y) ^ 2 + k_XX * (F y) ^ 2) =
      Real.exp (k y) *
        ((V y) ^ 2 * (Real.exp (-k y) * deriv ψ y) ^ 2 +
          (-(1 / 2) * Real.exp (-k y) * deriv dP_dt y -
            Λ - jy ^ 2 / (4 * Real.exp (2 * a y))) * (ψ y) ^ 2) -
        deriv (fun η => Real.exp (k η) * deriv a η * (F η) ^ 2) y := by
  dsimp only
  have had : DifferentiableAt ℝ a y := ha2.differentiableAt (by decide)
  have hwd : DifferentiableAt ℝ w y := hw2.differentiableAt (by decide)
  have had' : DifferentiableAt ℝ (deriv a) y := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ a) y := ha2.fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp y h1).differentiableAt (by decide)
  have hwd' : DifferentiableAt ℝ (deriv w) y := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ w) y := hw2.fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp y h1).differentiableAt (by decide)
  -- Derivative of `k = a + w` and `deriv k = deriv a + deriv w` near `y`:
  have hk_ev : ∀ᶠ η in 𝓝 y, deriv (fun ζ => a ζ + w ζ) η = deriv a η + deriv w η := by
    filter_upwards [ha2.eventually (by norm_num), hw2.eventually (by norm_num)] with η haη hwη
    exact ((haη.differentiableAt (by decide)).hasDerivAt.add
      (hwη.differentiableAt (by decide)).hasDerivAt).deriv
  have hddk : deriv (deriv (fun ζ => a ζ + w ζ)) y = deriv (deriv a) y + deriv (deriv w) y := by
    rw [Filter.EventuallyEq.deriv_eq hk_ev]
    exact (had'.hasDerivAt.add hwd'.hasDerivAt).deriv
  -- Derivative of `ψ = exp a * F` at `y`:
  have hψ_deriv : deriv (fun η => Real.exp (a η) * F η) y =
      Real.exp (a y) * deriv a y * F y + Real.exp (a y) * deriv F y := by
    have h1 : HasDerivAt (fun η => Real.exp (a η)) (Real.exp (a y) * deriv a y) y :=
      had.hasDerivAt.exp
    exact (h1.fun_mul hF1.hasDerivAt).deriv
  -- Derivative of `dP_dt = exp(-(a + w)) * deriv(exp(w)^2)` near `y`:
  have hdP_ev : ∀ᶠ η in 𝓝 y,
      Real.exp (-(a η + w η)) * deriv (fun ζ => (Real.exp (w ζ)) ^ 2) η =
        2 * Real.exp (w η - a η) * deriv w η := by
    filter_upwards [hw2.eventually (by norm_num)] with η hwη
    have hwd_η : HasDerivAt w (deriv w η) η := (hwη.differentiableAt (by decide)).hasDerivAt
    have hew_η : HasDerivAt (fun ζ => Real.exp (w ζ)) (Real.exp (w η) * deriv w η) η := hwd_η.exp
    have hV2_η : HasDerivAt (fun ζ => (Real.exp (w ζ)) ^ 2)
        (Real.exp (w η) * deriv w η * Real.exp (w η) +
          Real.exp (w η) * (Real.exp (w η) * deriv w η)) η := by
      simpa only [sq] using hew_η.fun_mul hew_η
    rw [hV2_η.deriv]
    have hexp_eq : Real.exp (-(a η + w η)) *
        (Real.exp (w η) * deriv w η * Real.exp (w η) +
          Real.exp (w η) * (Real.exp (w η) * deriv w η)) =
        2 * (Real.exp (-(a η + w η)) * Real.exp (w η) * Real.exp (w η)) * deriv w η := by ring
    rw [hexp_eq, ← Real.exp_add, ← Real.exp_add]
    have hlin : -(a η + w η) + w η + w η = w η - a η := by ring
    rw [hlin]
  have hddP :
      deriv (fun η => Real.exp (-(a η + w η)) * deriv (fun ζ => (Real.exp (w ζ)) ^ 2) η) y =
        2 * Real.exp (w y - a y) * ((deriv w y - deriv a y) * deriv w y + deriv (deriv w) y) := by
    rw [Filter.EventuallyEq.deriv_eq hdP_ev]
    have hsub : HasDerivAt (fun η => w η - a η) (deriv w y - deriv a y) y :=
      hwd.hasDerivAt.sub had.hasDerivAt
    have hexp_sub : HasDerivAt (fun η => 2 * Real.exp (w η - a η))
        (2 * (Real.exp (w y - a y) * (deriv w y - deriv a y))) y :=
      hsub.exp.const_mul 2
    have hprod := hexp_sub.fun_mul hwd'.hasDerivAt
    rw [hprod.deriv]
    ring
  -- Boundary term `deriv (fun η => exp(a + w) * deriv a * F^2) y`:
  have hbdy :
      deriv (fun η => Real.exp (a η + w η) * deriv a η * (F η) ^ 2) y =
        Real.exp (a y + w y) *
          (((deriv a y + deriv w y) * deriv a y + deriv (deriv a) y) * (F y) ^ 2 +
            2 * deriv a y * F y * deriv F y) := by
    have hexp_k : HasDerivAt (fun η => Real.exp (a η + w η))
        (Real.exp (a y + w y) * (deriv a y + deriv w y)) y :=
      (had.hasDerivAt.add hwd.hasDerivAt).exp
    have hF2 : HasDerivAt (fun η => (F η) ^ 2) (deriv F y * F y + F y * deriv F y) y := by
      simpa only [sq] using hF1.hasDerivAt.fun_mul hF1.hasDerivAt
    have htot := (hexp_k.fun_mul had'.hasDerivAt).fun_mul hF2
    rw [htot.deriv]
    ring
  rw [hddk, hψ_deriv, hddP, hbdy]
  have hea_pos : (Real.exp (a y)) ≠ 0 := (Real.exp_pos _).ne'
  have he2a_pos : (Real.exp (2 * a y)) ≠ 0 := (Real.exp_pos _).ne'
  have hek_eq : Real.exp (-(a y + w y)) = (Real.exp (a y) * Real.exp (w y))⁻¹ := by
    rw [← Real.exp_add, Real.exp_neg]
  have hewa_eq : Real.exp (w y - a y) = Real.exp (w y) / Real.exp (a y) := Real.exp_sub (w y) (a y)
  have hek_pos : Real.exp (a y + w y) = Real.exp (a y) * Real.exp (w y) := Real.exp_add (a y) (w y)
  have he2a_sq : Real.exp (2 * a y) = (Real.exp (a y)) ^ 2 := by
    rw [two_mul, Real.exp_add]; ring
  rw [hek_eq, hewa_eq, hek_pos, he2a_sq]
  have hew_pos : (Real.exp (w y)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hea_pos, hew_pos]
  ring

end TruthMines.Results.KerrDeSitterUniqueness

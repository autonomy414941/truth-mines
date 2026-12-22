/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The principal unitary logarithm and its second-order norm estimate

The logarithm here is Mathlib's complex continuous functional calculus.
No choice of eigenvectors or new branch of the scalar logarithm is used.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Complex NormedSpace Unitary selfAdjoint

/-- On the cut-free unitary ball, the principal logarithm is
`I` times the canonical self-adjoint argument. -/
theorem cfc_log_eq_arg_smul {A : Type*} [CStarAlgebra A] (u : unitary A)
    (hu : ‖(u : A) - 1‖ < 2) :
    cfc Complex.log (u : A) = Complex.I • (Unitary.argSelfAdjoint u : A) := by
  have harg : ContinuousOn (fun z : ℂ => (z.arg : ℂ)) (spectrum ℂ (u : A)) :=
    continuous_ofReal.comp_continuousOn <|
      continuousOn_arg.mono ((Unitary.spectrum_subset_slitPlane_iff_norm_lt_two u.2).2 hu)
  rw [Unitary.argSelfAdjoint_coe, ← cfc_smul Complex.I _ _ harg]
  apply cfc_congr
  intro z hz
  have hnorm := spectrum.norm_eq_one_of_unitary u.2 hz
  symm
  change Complex.I * (z.arg : ℂ) = Complex.log z
  exact Complex.ext (by simp [log_re, hnorm]) (by simp [log_im])

/-- The canonical principal logarithm exponentiates to the original
unitary on the ball omitting the negative spectral cut. -/
theorem exp_cfc_log_of_unitary {A : Type*} [CStarAlgebra A] (u : unitary A)
    (hu : ‖(u : A) - 1‖ < 2) :
    NormedSpace.exp (cfc Complex.log (u : A)) = (u : A) := by
  rw [cfc_log_eq_arg_smul u hu]
  have he := congrArg (fun v : unitary A => (v : A)) (expUnitary_argSelfAdjoint hu)
  simpa only [selfAdjoint.expUnitary_coe] using he

/-- The principal logarithm is skew-adjoint on the cut-free
unitary ball. -/
theorem star_cfc_log_of_unitary {A : Type*} [CStarAlgebra A] (u : unitary A)
    (hu : ‖(u : A) - 1‖ < 2) :
    star (cfc Complex.log (u : A)) = -cfc Complex.log (u : A) := by
  have h : star ((Unitary.argSelfAdjoint u : selfAdjoint A) : A) = (Unitary.argSelfAdjoint u : A) :=
    (Unitary.argSelfAdjoint u).2
  rw [cfc_log_eq_arg_smul u hu, star_smul, h]
  simp

private theorem scalar_log_quadratic_bound {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z + (1 / 2 : ℂ) • z ^ 2‖ ≤ (2 / 3 : ℝ) * r ^ 3 := by
  have hn : ‖z‖ < 1 := by linarith
  have hr₀ : 0 ≤ r := (norm_nonneg z).trans hz
  have hT : Complex.logTaylor 3 z = z - (1 / 2 : ℂ) • z ^ 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero, smul_eq_mul]
    ring
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  calc
    ‖Complex.log (1 + z) - z + (1 / 2 : ℂ) • z ^ 2‖ =
        ‖Complex.log (1 + z) - Complex.logTaylor 3 z‖ := by
      rw [hT]
      congr 1
      ring
    _ ≤ ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ / 3 := by
      have h := Complex.norm_log_sub_logTaylor_le 2 hn
      norm_num at h ⊢
      exact h
    _ ≤ r ^ 3 * 2 / 3 := by gcongr
    _ = (2 / 3 : ℝ) * r ^ 3 := by ring

/-- The quadratic expansion of the principal logarithm on the half
unit ball, with a dimension-free cubic C-star norm remainder. -/
theorem norm_cfc_log_sub_quadratic_of_unitary {A : Type*} [CStarAlgebra A]
    (u : unitary A) {r : ℝ} (hr : r ≤ 1 / 2) (hu : ‖(u : A) - 1‖ ≤ r) :
    ‖cfc Complex.log (u : A) - ((u : A) - 1) +
      (1 / 2 : ℂ) • ((u : A) - 1) ^ 2‖ ≤ (2 / 3 : ℝ) * r ^ 3 := by
  let a := (u : A)
  let g : ℂ → ℂ := fun z => z - 1
  have hn : ‖a - 1‖ < 2 := by linarith
  have hs : spectrum ℂ a ⊆ Complex.slitPlane :=
    (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two u.2).2 hn
  have hc : ContinuousOn Complex.log (spectrum ℂ a) :=
    fun z hz => (continuousAt_clog (hs hz)).continuousWithinAt
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgpow : Continuous (fun z => g z ^ 2) := hg.pow 2
  have hgs : Continuous (fun z => (1 / 2 : ℂ) • g z ^ 2) := by fun_prop
  have hCg : cfc g a = a - 1 := by
    dsimp [g]
    rw [cfc_sub (fun z : ℂ => z) (fun _ : ℂ => 1) a, cfc_id' ℂ a]
    change a - cfc (1 : ℂ → ℂ) a = a - 1
    rw [cfc_one ℂ a]
  change ‖cfc Complex.log a - (a - 1) + (1 / 2 : ℂ) • (a - 1) ^ 2‖ ≤ _
  rw [← hCg, ← cfc_pow g 2 a hg.continuousOn,
    ← cfc_smul (1 / 2 : ℂ) _ a hgpow.continuousOn,
    ← cfc_sub Complex.log g a hc hg.continuousOn,
    ← cfc_add (a := a) (f := fun z => Complex.log z - g z)
      (g := fun z => (1 / 2 : ℂ) • g z ^ 2) (hf := hc.sub hg.continuousOn) (hg := hgs.continuousOn)]
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans hu
  refine norm_cfc_le (by positivity) fun z hz => ?_
  have hz' : ‖z - 1‖ ≤ r := by
    have h := norm_apply_le_norm_cfc g a hz hg.continuousOn
    exact (le_trans (by simpa only [hCg] using h) hu)
  have e : 1 + (z - 1) = z := by ring
  simpa [g, e] using scalar_log_quadratic_bound hz' hr

end TruthMines.Core.MeasureTheory.GaugeTheory

module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
public import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Multiplicity in the primitive functional equation

Multiplying by the archimedean factor or removing the principal pole does not change a zero
multiplicity inside the open strip. Reflection sends a primitive character to its inverse and
the ordinate to its negative; conjugate symmetry of a single character is not assumed.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter Set Topology

private theorem completed_analyticAt_strip {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : AnalyticAt ℂ (completedLFunction χ) s := by
  let U : Set ℂ := {w | 0 < w.re ∧ w.re < 1}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  apply DifferentiableOn.analyticAt (s := U) _ (hu.mem_nhds ⟨h0,h1⟩)
  intro w hw
  exact (differentiableAt_completedLFunction χ w
    (.inl (by rintro rfl; simp [U] at hw)) (.inl (by rintro rfl; simp [U] at hw))).differentiableWithinAt

private theorem invGammaFactor_analytic (N : ℕ) (χ : DirichletCharacter ℂ N)
    (s : ℂ) : AnalyticAt ℂ (fun z => (gammaFactor χ z)⁻¹) s := by
  classical
  by_cases h : χ.Even
  · simpa [gammaFactor, h] using differentiable_Gammaℝ_inv.analyticAt s
  · simpa [gammaFactor, h, Function.comp_def] using
      (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (1 : ℂ))).analyticAt s

/-- The native archimedean gamma factor has no zeros on the positive half-plane. -/
theorem gammaFactor_ne_of_re_pos {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : 0 < s.re) : gammaFactor χ s ≠ 0 := by
  classical
  unfold gammaFactor
  split
  · exact Gammaℝ_ne_zero_of_re_pos h
  · apply Gammaℝ_ne_zero_of_re_pos; simp only [add_re,one_re]; linarith

private theorem poleFree_order_eq_completed {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt (poleFreeLFunction χ) s = analyticOrderAt (completedLFunction χ) s := by
  classical
  let u : ℂ → ℂ := if χ = 1 then (fun z => z - 1) else (fun _ => 1)
  have ua : AnalyticAt ℂ u s := by dsimp [u]; split <;> fun_prop
  have un : u s ≠ 0 := by
    dsimp [u]; split
    · exact sub_ne_zero.mpr (by rintro rfl; simp at h1)
    · exact one_ne_zero
  let g : ℂ → ℂ := fun z => (gammaFactor χ z)⁻¹
  have ga : AnalyticAt ℂ g s := invGammaFactor_analytic N χ s
  have gn : g s ≠ 0 := inv_ne_zero (gammaFactor_ne_of_re_pos χ h0)
  have ca := completed_analyticAt_strip χ h0 h1
  have eq : poleFreeLFunction χ =ᶠ[𝓝 s] u * (completedLFunction χ * g) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h0,
      (isOpen_lt continuous_re continuous_const).mem_nhds h1] with z hz0 hz1
    have hzne : z ≠ 1 := by rintro rfl; simp at hz1
    have hz0' : z ≠ 0 := by rintro rfl; simp at hz0
    have hL := LFunction_eq_completed_div_gammaFactor χ z (.inl hz0')
    simp only [Pi.mul_apply, g, u, poleFreeLFunction]
    split_ifs with hχ
    · subst χ
      simpa [LFunctionTrivChar₁, Function.update_of_ne hzne, LFunctionTrivChar,
        ← div_eq_mul_inv] using congrArg (fun w : ℂ => (z-1)*w) hL
    · simpa [div_eq_mul_inv] using hL
  rw [analyticOrderAt_congr eq, analyticOrderAt_mul ua (ca.mul ga), analyticOrderAt_mul ca ga,
    ua.analyticOrderAt_eq_zero.mpr un, ga.analyticOrderAt_eq_zero.mpr gn, zero_add, add_zero]

private theorem primitive_rootNumber_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) : rootNumber χ ≠ 0 := by
  intro hr
  have h := hχ.completedLFunction_one_sub (-1)
  rw [show (1 : ℂ) - (-1) = 2 by norm_num, hr, mul_zero, zero_mul] at h
  have hL := LFunction_eq_completed_div_gammaFactor χ 2 (.inl (by norm_num))
  rw [h, zero_div] at hL
  exact LFunction_ne_zero_of_one_le_re χ (.inr (by norm_num)) (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) hL

/-- Reflection preserves the true analytic order, including for the primitive character
of conductor one. -/
theorem dirichlet_zeroOrder_reflection {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt (poleFreeLFunction χ) (1 - s) =
      analyticOrderAt (poleFreeLFunction χ⁻¹) s := by
  have h0' : 0 < (1-s).re := by simp only [sub_re,one_re]; linarith
  have h1' : (1-s).re < 1 := by simp only [sub_re,one_re]; linarith
  rw [poleFree_order_eq_completed χ h0' h1', poleFree_order_eq_completed χ⁻¹ h0 h1]
  let u : ℂ → ℂ := fun z => (N : ℂ) ^ (z - 1/2) * rootNumber χ
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hu : AnalyticAt ℂ u s := by
    apply Differentiable.analyticAt
    exact ((differentiable_id.sub_const (1/2 : ℂ)).const_cpow (.inl hN)).mul_const _
  have hun : u s ≠ 0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hN))
    (primitive_rootNumber_ne_zero hχ)
  have he : completedLFunction χ ∘ (fun w : ℂ => 1 - w) = u * completedLFunction χ⁻¹ :=
    funext hχ.completedLFunction_one_sub
  have hder : deriv (fun w : ℂ => 1 - w) s ≠ 0 := by simp
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (f := completedLFunction χ)
    (g := fun w : ℂ => 1 - w) (by fun_prop) hder, he, analyticOrderAt_mul hu
      (completed_analyticAt_strip χ⁻¹ h0 h1), hu.analyticOrderAt_eq_zero.mpr hun, zero_add]

end TruthMines.Core.NumberTheory.Analytic

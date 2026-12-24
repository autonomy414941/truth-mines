module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroBoxes

/-!
# A uniform pole-removing factor in zero detection

For nonprincipal primitive characters the correction is zero. For the
principal primitive character (necessarily of conductor one), the
linear factor removes the simple pole while preserving the L-value at
the center of the contour. The correction coefficient is uniformly
bounded at all nontrivial zeros.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open DirichletCharacter Complex Filter Set Metric
open scoped Classical

/-- The coefficient of the linear factor used to remove the pole. -/
noncomputable def mollifierPoleCorrection {q:ℕ} (χ:DirichletCharacter ℂ q) (ρ:ℂ) : ℂ :=
  if χ=1 then (ρ-1)⁻¹ else 0

/-- Entire shifted L-function with the original value at the origin
preserved when the center is not the pole. -/
noncomputable def poleCorrectedShift {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (ρ w:ℂ) : ℂ :=
  if χ=1 then poleFreeLFunction χ (ρ+w)/(ρ-1) else poleFreeLFunction χ (ρ+w)

theorem differentiable_poleCorrectedShift {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (ρ:ℂ) :
    Differentiable ℂ (poleCorrectedShift χ ρ) := by
  unfold poleCorrectedShift
  have ht : Differentiable ℂ (fun w:ℂ=>ρ+w) := (differentiable_const ρ).add differentiable_id
  have h := (differentiable_poleFreeLFunction χ).comp ht
  by_cases hχ:χ=1
  · simp only [ite_eq_left hχ]
    exact h.div_const _
  · simpa only [ite_eq_right hχ,Function.comp_apply] using! h

theorem poleCorrectedShift_eq {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {ρ w:ℂ} (hρ:ρ≠1) (hw:ρ+w≠1) :
    poleCorrectedShift χ ρ w=(1+mollifierPoleCorrection χ ρ*w)*LFunction χ (ρ+w) := by
  by_cases hχ:χ=1
  · subst χ
    simp only [poleCorrectedShift,mollifierPoleCorrection,poleFreeLFunction,ite_true,
      LFunctionTrivChar₁,Function.update_of_ne hw,LFunctionTrivChar]
    field_simp [sub_ne_zero.mpr hρ]
    ring
  · simp [poleCorrectedShift,mollifierPoleCorrection,poleFreeLFunction,hχ]

/-- At nontrivial zeros the principal correction is bounded uniformly
in the conductor and height, using the nonzero residue at one. -/
theorem exists_mollifierPoleCorrection_bound :
    ∃ D:ℝ,1≤D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
      (_hχ:χ.IsPrimitive) (ρ:ℂ), poleFreeLFunction χ ρ=0→
        ‖mollifierPoleCorrection χ ρ‖≤D := by
  let F := poleFreeLFunction (1:DirichletCharacter ℂ 1)
  have hF : Continuous F := (differentiable_poleFreeLFunction _).continuous
  have hF1 : F 1≠0 := poleFreeLFunction_ne_zero_of_one_le_re _ (by norm_num)
  have ho : IsOpen {z:ℂ|F z≠0} := isOpen_ne_fun hF continuous_const
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hF1)
  refine ⟨max 1 ε⁻¹,le_max_left _ _,?_⟩
  intro q hq χ hχ ρ hz
  by_cases hc:χ=1
  · subst χ
    have he : q=1 := by
      change conductor (1:DirichletCharacter ℂ q)=q at hχ
      rw [conductor_one] at hχ
      exact hχ.symm
    subst q
    have hnorm : ε≤‖ρ-1‖ := by
      by_contra! h
      have hb : ρ∈Metric.ball (1:ℂ) ε := by rw [mem_ball,dist_eq_norm]; exact h
      exact hball hb hz
    simp only [mollifierPoleCorrection,ite_true,norm_inv]
    exact (inv_anti₀ hε hnorm).trans (le_max_right _ _)
  · simp only [mollifierPoleCorrection,ite_eq_right hc,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- Right half-plane growth with the principal pole removed. -/
theorem norm_poleCorrectedShift_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {D:ℝ} (hD:1≤D) {ρ w:ℂ} (hd:‖mollifierPoleCorrection χ ρ‖≤D)
    (hw:1/4≤(ρ+w).re) :
    ‖poleCorrectedShift χ ρ w‖≤D*(4*(2*(q:ℝ)+1))*(‖ρ+w‖+1)^2 := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have h := norm_poleFreeLFunction_le_of_re χ (s:=ρ+w) (A:=4*(2*(q:ℝ)+1))
    (by linarith) (by linarith) (by nlinarith)
  by_cases hc:χ=1
  · simp only [mollifierPoleCorrection,ite_eq_left hc] at hd
    rw [poleCorrectedShift,ite_eq_left hc,div_eq_mul_inv,norm_mul]
    calc
      _ ≤ (4*(2*(q:ℝ)+1))*(‖ρ+w‖+1)^2*D :=
        mul_le_mul h hd (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [poleCorrectedShift,ite_eq_right hc]
    refine h.trans ?_
    calc
      _ = 1*(4*(2*(q:ℝ)+1))*(‖ρ+w‖+1)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) (by positivity)

end TruthMines.Core.NumberTheory.Analytic

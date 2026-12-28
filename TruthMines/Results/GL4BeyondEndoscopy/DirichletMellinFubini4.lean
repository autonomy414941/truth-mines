-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.GaussianResidueSequence4
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Absolute Mellin/Dirichlet exchange for the actual ideal series -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Complex
open scoped Classical Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

def quarticDirichletTerm4 (A : ℕ→ℂ) (s : ℂ) (m : ℕ) : ℂ :=
  A m/((m+1:ℕ):ℂ)^s

theorem norm_quarticDirichletTerm_vertical4 (A : ℕ→ℂ) (x : ℝ) (t : ℝ) (m : ℕ) :
    ‖quarticDirichletTerm4 A (vertical4 x t) m‖=‖quarticDirichletTerm4 A (x:ℂ) m‖ := by
  simp only [quarticDirichletTerm4,norm_div]
  have hM : 0<((m+1:ℕ):ℝ) := by positivity
  simp only [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hM]
  simp [vertical4]

theorem continuous_quarticDirichletTerm_vertical4 (A : ℕ→ℂ) (x : ℝ) (m : ℕ) :
    Continuous (fun t : ℝ=>quarticDirichletTerm4 A (vertical4 x t) m) := by
  unfold quarticDirichletTerm4
  have hM : (((m+1:ℕ):ℂ))≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have hC : Continuous (fun t : ℝ=>(((m+1:ℕ):ℂ))^(vertical4 x t)) := by
    apply Continuous.const_cpow
    · fun_prop
    · exact Or.inl hM
  exact continuous_const.div hC (fun t=>Complex.cpow_ne_zero_iff.mpr (Or.inl hM))

/-- An integrable vertical test can be exchanged with the actual
absolutely convergent ordinary Dirichlet series. -/
theorem dirichletMellin_exchange4 (A : ℕ→ℂ) (L : ℂ→ℂ) (x : ℝ)
    (hL : Continuous (fun t : ℝ=>L (vertical4 x t)))
    (hS : ∀ t : ℝ,HasSum (quarticDirichletTerm4 A (vertical4 x t)) (L (vertical4 x t)))
    (H : ℝ→ℂ) (hH : Integrable H) :
    Integrable (fun t : ℝ=>H t*L (vertical4 x t)) ∧
      HasSum (fun m : ℕ=>∫ t : ℝ,H t*quarticDirichletTerm4 A (vertical4 x t) m)
        (∫ t : ℝ,H t*L (vertical4 x t)) := by
  let F (m : ℕ) (t : ℝ) := H t*quarticDirichletTerm4 A (vertical4 x t) m
  have hnorm (m : ℕ) (t : ℝ) : ‖F m t‖=‖quarticDirichletTerm4 A (x:ℂ) m‖*‖H t‖ := by
    rw [show F m t=H t*quarticDirichletTerm4 A (vertical4 x t) m from rfl,norm_mul,
      norm_quarticDirichletTerm_vertical4,mul_comm]
  have hN : Summable (fun m=>‖quarticDirichletTerm4 A (x:ℂ) m‖) := by
    simpa [vertical4] using (hS 0).summable.norm
  have hI (m : ℕ) : Integrable (F m) := by
    refine (hH.norm.const_mul ‖quarticDirichletTerm4 A (x:ℂ) m‖).mono'
      (hH.aestronglyMeasurable.mul (continuous_quarticDirichletTerm_vertical4 A x m).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t=>(hnorm m t).le)
  have hNI : Summable (fun m=>∫ t : ℝ,‖F m t‖) := by
    simp_rw [hnorm,integral_const_mul]
    exact hN.mul_right _
  have hEq (t : ℝ) : (∑' m,F m t)=H t*L (vertical4 x t) := by
    unfold F
    rw [tsum_mul_left,(hS t).tsum_eq]
  refine ⟨?_,?_⟩
  · have hcont : Continuous (fun t : ℝ=>L (vertical4 x t)) := hL
    refine (hH.norm.const_mul (∑' m,‖quarticDirichletTerm4 A (x:ℂ) m‖)).mono'
      (hH.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (Filter.Eventually.of_forall fun t=>?_ )
    rw [←hEq]
    have hn := hN.mul_right ‖H t‖
    apply (norm_tsum_le_tsum_norm (by simpa only [hnorm] using hn)).trans_eq
    simp_rw [hnorm,tsum_mul_right]
  · simpa only [F,hEq] using hasSum_integral_of_summable_integral_norm hI hNI

end TruthMines.Results.GL4BeyondEndoscopy

module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.LowHeight

/-!
# Davenport's local partial fractions for Dirichlet L-functions

The sum uses exactly the nontrivial zeros with `|Im ρ - Im s| < 1`, with their multiplicities.
The error is uniform on the entire strip `-1 ≤ Re s ≤ 2` outside the low-height region of the
trivial gamma zeros and the principal pole. At a zero no logarithmic derivative is asserted.

Reference: H. Davenport, *Multiplicative Number Theory*, second edition, §16, (3)–(4).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter Set Topology

/-- **Davenport's local partial fraction expansion**, uniform in both parameters, for every
primitive Dirichlet character, including conductor one. This is a bound on the full complex
logarithmic derivative on `-1 ≤ Re s ≤ 2`, not just a real-part inequality. Only the point of
evaluation must not be a zero; its ordinate may coincide with the ordinate of other zeros. -/
theorem local_logDeriv_dirichletL :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, IsPrimitive χ →
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| → LFunction χ s ≠ 0 →
      ‖logDeriv (LFunction χ) s - dirichletLocalPoleSum χ s‖ ≤
        C * Real.log ((N : ℝ) * (|s.im|+2)) := by
  obtain ⟨A,hA,ha⟩ := davenport_local_fraction_all_nonzero_heights
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + 1 / Real.log 2,by positivity,?_⟩
  intro N _ χ hχ s hσ hσ' ht hz
  have ht' : s.im ≠ 0 := by intro h; norm_num [h] at ht
  have h := ha hχ s hσ hσ' ht' hz
  have hinv (w : ℂ) (hw : w.im = s.im) : ‖w⁻¹‖ ≤ 1 := by
    have hn := Complex.abs_im_le_norm w
    rw [hw] at hn
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith : 0 < ‖w‖)).2 (by linarith)
  have hc : ‖dirichletPoleCorrection χ s‖ ≤ 1 := by
    classical
    unfold dirichletPoleCorrection
    split
    · exact hinv _ (by simp)
    · rw [norm_neg]; unfold gammaPole; split
      · exact hinv _ rfl
      · exact hinv _ (by simp)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  let L := Real.log ((N : ℝ) * (|s.im|+2))
  have hlog : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    ((show (2:ℝ) ≤ |s.im|+2 by linarith).trans (le_mul_of_one_le_left (by positivity) hN))
  have h1 : 1 ≤ L/Real.log 2 := (one_le_div hlog2).mpr hlog
  calc _ = ‖(logDeriv (LFunction χ) s + dirichletPoleCorrection χ s - dirichletLocalPoleSum χ s)
              - dirichletPoleCorrection χ s‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add h hc).trans
      (by change A*L+1 ≤ (A+1/Real.log 2)*L; linarith only [h1,
          show (A+1/Real.log 2)*L = A*L + L/Real.log 2 by ring]))

end TruthMines.Core.NumberTheory.Analytic

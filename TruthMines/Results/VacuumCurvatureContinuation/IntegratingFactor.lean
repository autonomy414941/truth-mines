module

public import TruthMines.Results.VacuumCurvatureContinuation.Expense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Grönwall estimate with a common primitive bound -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Time

variable {R b : ℝ} {a g q : ℝ → ℝ}

theorem integrate (ha : Budget R a) (hg : ContinuousOn g (span R))
    (hn : ∀ t ∈ span R, 0 ≤ g t) (hb : b ∈ span R)
    (hq : ContinuousOn q (Icc (-R) b))
    (hd : ∀ t ∈ Ioo (-R) b, ∃ d, HasDerivAt q d t ∧ d ≤ a t * q t + g t) :
    q b ≤ Real.exp (total R a b) * (q (-R) + total R g b) := by
  let f := fun t => total R g t - Real.exp (-total R a t) * q t
  have hf : ContinuousOn f (Icc (-R) b) :=
    ((total_cont hg).mono (earlier hb)).sub
      (((Real.continuous_exp.comp_continuousOn (total_cont ha.smooth).neg).mono (earlier hb)).mul hq)
  have hm : MonotoneOn f (Icc (-R) b) := by
    apply interval_increase hf
    intro t ht
    obtain ⟨d,hd',he⟩ := hd t ht
    have h1 : HasDerivAt (total R a) (a t) t :=
      primitive_deriv (ha.smooth.mono (earlier hb)) ht
    have h2 : HasDerivAt (total R g) (g t) t :=
      primitive_deriv (hg.mono (earlier hb)) ht
    refine ⟨_,h2.sub (h1.neg.exp.mul hd'),?_⟩
    have ht' := earlier hb (Ioo_subset_Icc_self ht)
    have hl : Real.exp (-total R a t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (total_nn ha.sign ht'))
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (-total R a t)).le
    have hh' := mul_le_of_le_one_left (hn t ht') hl
    simp only [Pi.neg_apply]
    linarith
  have he := hm (left_mem_Icc.mpr hb.1) (right_mem_Icc.mpr hb.1) hb.1
  have hz (v : ℝ → ℝ) : total R v (-R) = 0 := by simp [total]
  simp only [f,hz,neg_zero,Real.exp_zero,one_mul] at he
  rw [← inv_mul_le_iff₀ (Real.exp_pos _),← Real.exp_neg]
  linarith

theorem gronwall (ha : Budget R a) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : ℝ → ℝ, ContinuousOn g (span R) → (∀ t ∈ span R, 0 ≤ g t) →
      ∀ b ∈ span R, ∀ q : ℝ → ℝ, 0 ≤ q (-R) → ContinuousOn q (Icc (-R) b) →
      (∀ t ∈ Ioo (-R) b, ∃ d, HasDerivAt q d t ∧ d ≤ a t * q t + g t) →
      q b ≤ B * (q (-R) + total R g b) := by
  obtain ⟨A,hA⟩ := ha.finite
  refine ⟨Real.exp A,Real.exp_pos _,?_⟩
  intro g hg hn b hb q h0 hq hd
  exact (integrate ha hg hn hb hq hd).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hA b hb))
      (add_nonneg h0 (total_nn hn hb)))

end Time

end TruthMines.Results.VacuumCurvatureContinuation

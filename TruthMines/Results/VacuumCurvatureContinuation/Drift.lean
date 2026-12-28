module

public import TruthMines.Results.VacuumCurvatureContinuation.Directions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A quantitative two-equation estimate on a radial interval -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem travel {f F : ℝ → X} {C : ℝ}
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (F s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖F s‖ ≤ C) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖f s - f 0‖ ≤ C := by
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => hb t (Ico_subset_Icc_self ht)) s hs
  rw [sub_zero] at hm
  exact hm.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hb s hs)) hs.2)

def magnitude (x y : ℝ → X) (s : ℝ) := max ‖x s‖ ‖y s‖

theorem drift {x y dx dy : ℝ → X} {b d I : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hs : 4*d ≤ 1) (h0 : ‖x 0‖ + ‖y 0‖ ≤ I)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt x (dx t) t)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt y (dy t) t)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, ‖dx t - y t‖ ≤ b + d * magnitude x y t)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖dy t‖ ≤ b + d * magnitude x y t)
    (s : ℝ) (ht : s ∈ Icc (0:ℝ) 1) :
    magnitude x y s ≤ 2*I+4*b ∧
      ‖x s - s • y 0 - x 0‖ ≤ 2*(b+d*(2*I+4*b)) := by
  have hc : ContinuousOn (magnitude x y) (Icc (0:ℝ) 1) :=
    fun t h => (hx t h).continuousAt.continuousWithinAt.norm.max
      (hy t h).continuousAt.continuousWithinAt.norm
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,ht⟩ hc
  let N := magnitude x y r
  let L := b + d * N
  have hn : 0 ≤ N := (norm_nonneg _).trans (le_max_left _ _)
  have hl : 0 ≤ L := add_nonneg hb (mul_nonneg hd hn)
  have hh (t) (h : t ∈ Icc (0:ℝ) 1) : b + d * magnitude x y t ≤ L :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm h) hd)
  have hY (t) (h : t ∈ Icc (0:ℝ) 1) : ‖y t - y 0‖ ≤ L :=
    travel hy (fun z hz => (h2 z hz).trans (hh z hz)) h
  have hX (t) (h : t ∈ Icc (0:ℝ) 1) : ‖x t - t • y 0 - x 0‖ ≤ 2*L := by
    have he (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun a => x a - a • y 0) (dx z - y 0) z := by
      simpa [Pi.sub_def] using (hx z hz).sub ((hasDerivAt_id' z).smul_const (y 0))
    have hh' (z) (hz : z ∈ Icc (0:ℝ) 1) : ‖dx z - y 0‖ ≤ 2*L :=
      (norm_sub_le_norm_sub_add_norm_sub (dx z) (y z) (y 0)).trans
        ((add_le_add ((h1 z hz).trans (hh z hz)) (hY z hz)).trans_eq (two_mul L).symm)
    simpa using travel he hh' h
  have hk : N ≤ I + 2*L := by
    apply max_le
    · have he := norm_sub_norm_le (x r - r • y 0) (x 0)
      have he' := norm_sub_norm_le (x r) (r • y 0)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1] at he'
      linarith [hX r hr,mul_le_of_le_one_left (norm_nonneg (y 0)) hr.2]
    linarith [norm_sub_norm_le (y r) (y 0),hY r hr,norm_nonneg (x 0)]
  have hN : N ≤ 2*I + 4*b := by
    unfold L at hk
    linarith [mul_le_mul_of_nonneg_right hs hn]
  exact ⟨(hm ht).trans hN,(hX s ht).trans (by
    unfold L
    linarith [mul_le_mul_of_nonneg_left hN hd])⟩

end Radial

end TruthMines.Results.VacuumCurvatureContinuation

module

public import TruthMines.Results.TwistPatterns.Growth.Envelope
public import TruthMines.Results.TwistPatterns.Polar.Move

/-! # Bounding the auxiliary completions across the critical line -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Growth

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar

variable {n L : ℕ} {B c M : ℝ} {hn : 8 ≤ n} {hL : Large L} {A : Step c}
variable {S : Local (parameters B)} (R : Realized hn hL A S)

lemma one_side (i : Twist) (hM : 0 ≤ M) {z : ℂ} (hz : 0 ≤ z.re)
    (hb : (1 / 2 + z).re ≤ 1 + M) :
    ‖R.F.Lam i (1 / 2 + z)‖ ≤ preFactor L i * Real.exp (cost n L i * scale M) := by
  let U := Real.exp (Cth (1 / 6) + 1 / 8 * ℓ L i z.im)
  let V := Real.exp (cost n L i * scale M)
  have hu : 0 < U := Real.exp_pos _
  have hv : 0 < V := Real.exp_pos _
  have h (w : ℂ) (hw : 0 < w.re) (hw' : w.re ≤ 1 + M) (hi : w.im = z.im) :
      U * ‖G n L i w‖ ≤ preFactor L i / 2 * V := by
    have hg := G_le hL.weight (by omega : 1 ≤ n) i hw hM hw'
    rw [hi, mul_comm] at hg
    refine (mul_le_mul_of_nonneg_left hg hu.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((shift_weight hL.weight i z.im).trans_eq
      (by unfold preFactor; ring)) hv.le
  have h₁ := h (1 / 2 + z) (by simp; linarith) hb (by simp)
  by_cases hz' : 1 / 6 / 2 ≤ z.re
  · refine (R.F.Lam_bound_right i (z := z) hz').trans ?_
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith [preFactor_pos L i] : preFactor L i / 2 ≤ preFactor L i) hv.le)
  · have h₂ := h (1 / 2 - conj z) (by simp; linarith) (by simp; linarith) (by simp)
    have hs : |z.re| ≤ 1 / 6 / 2 := by rw [abs_of_nonneg hz]; linarith
    refine (R.F.Lam_bound_strip i (z := z) hs).trans ?_
    change U * (‖G n L i (1 / 2 + z)‖ + ‖G n L i (1 / 2 - conj z)‖) ≤ preFactor L i * V
    rw [mul_add]
    linarith

lemma right (i : Twist) (hM : 0 ≤ M) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (hb : s.re ≤ 1 + M) :
    ‖R.F.Lam i s‖ ≤ preFactor L i * Real.exp (cost n L i * scale M) := by
  have h := one_side R i hM (z := s - 1 / 2) (by simp; linarith)
    (by rwa [add_sub_cancel])
  rwa [add_sub_cancel] at h

lemma auxiliary (i : Twist) (hM : 0 ≤ M) {s : ℂ} (hs : |s.re| ≤ M) :
    ‖R.F.Lam i s‖ ≤ preFactor L i * Real.exp (cost n L i * scale M) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  by_cases h : 1 / 2 ≤ s.re
  · exact right R i hM h (by linarith)
  · rw [R.F.Lam_fe i s, norm_mul, (data B hn hL).ω_norm, one_mul]
    exact right R (dual i) hM (by simp; linarith : 1 / 2 ≤ (1 - s).re) (by simp; linarith)

end TruthMines.Results.TwistPatterns.Growth

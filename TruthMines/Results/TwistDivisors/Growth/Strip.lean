module

public import TruthMines.Results.TwistDivisors.Growth.Envelope
public import TruthMines.Results.TwistDivisors.Polar.Move

/-! # Bounding the auxiliary completions across the critical line -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Growth

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar Boundary.System

variable {n L : ℕ} {c M : ℝ} {A : Step c} (R : Realized n L A)

def pre := preFactor (contourCost (1/6))

lemma pre_pos (L : ℕ) (i : Twist) : 0 < pre L i := preFactor_pos _ L i

lemma right (i : Twist) (hM : 0 ≤ M) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (hb : s.re ≤ 1 + M) :
    ‖R.Lam i s‖ ≤ pre L i * Real.exp (cost n L i * scale M) := by
  have hg := G_le R.weight (show 1 ≤ n by have := R.rank; omega) i
    (show 0 < s.re by linarith) hM hb
  have hu := shift_weight (contourCost (1/6)) R.weight i s.im
  refine (R.upper i s hs).trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu zero_le_two)
    (Real.exp_pos (cost n L i * scale M)).le |>.trans_eq (by unfold pre preFactor; ring))
  exact le_of_eq (by ring)

lemma auxiliary (i : Twist) (hM : 0 ≤ M) {s : ℂ} (hs : |s.re| ≤ M) :
    ‖R.Lam i s‖ ≤ pre L i * Real.exp (cost n L i * scale M) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  by_cases h : 1 / 2 ≤ s.re
  · exact right R i hM h (by linarith)
  · rw [R.Lam_fe i s, norm_mul, sign_norm, one_mul]
    exact right R (dual i) hM (by simp; linarith : 1 / 2 ≤ (1 - s).re) (by simp; linarith)

end TruthMines.Results.TwistDivisors.Growth

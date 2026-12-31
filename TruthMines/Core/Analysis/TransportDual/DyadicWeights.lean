/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic radii and telescoping layer weights
-/

@[expose] public noncomputable section

open Real

namespace TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

/-- The radius at dyadic index i. -/
def radius (i : ℕ) := (2:ℝ)^i

variable {q : ℝ} {i j N : ℕ}

def residue (q : ℝ) (i : ℕ) := radius i ^ (-q)
def share (q : ℝ) := 1 - (2:ℝ)^(-q)
def mass (q : ℝ) (i : ℕ) := share q * residue q i

lemma radius_pos' (i : ℕ) : 0 < radius i := by unfold radius; positivity

lemma radius_mono (h : i ≤ j) : radius i ≤ radius j :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

lemma radius_sep (h : i < j) : 2 * radius i ≤ radius j := by
  simpa only [radius,pow_succ'] using radius_mono (show i+1 ≤ j from h)

lemma residue_pos (q : ℝ) (i : ℕ) : 0 < residue q i :=
  Real.rpow_pos_of_pos (radius_pos' _) _

lemma share_pos_of_pos (hq : 0 < q) : 0 < share q := by
  unfold share
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

lemma mass_pos_of_pos (hq : 0 < q) (i : ℕ) : 0 < mass q i :=
  mul_pos (share_pos_of_pos hq) (residue_pos ..)

lemma share_pos (hq : 1 < q) : 0 < share q := share_pos_of_pos (zero_lt_one.trans hq)

lemma mass_pos (hq : 1 < q) (i : ℕ) : 0 < mass q i :=
  mass_pos_of_pos (zero_lt_one.trans hq) i

lemma mass_eq (q : ℝ) (i : ℕ) : mass q i = residue q i - residue q (i+1) := by
  rw [mass,share,residue,residue,radius,radius,pow_succ',Real.mul_rpow (by norm_num)
    (by positivity)]
  ring

lemma mass_sum (q : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, mass q i) + residue q N = 1 := by
  simp only [mass_eq,← neg_sub (residue q (_+1)),Finset.sum_neg_distrib,Finset.sum_range_sub]
  have h0 : residue q 0 = 1 := by simp [residue,radius]
  linarith

end TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

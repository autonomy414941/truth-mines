module

public import TruthMines.Results.FourierCritical.Balance
public import TruthMines.Core.Analysis.TransportDual.DyadicWeights

/-!
# How many separated radii can contribute?
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

namespace Examples

/-- Spectral error per layer, before reducing the mass of the mixture. -/
def shareError (D B : ℝ) := D * depth D / B

def length (q D : ℝ) := ⌊depth D/(2*q)⌋₊

variable {p q D B : ℝ}

lemma length_le (hq : 1 < q) (hD : 0 ≤ depth D) :
    (length q D : ℝ) ≤ depth D/(2*q) := by
  have : 0 < q := by linarith
  exact Nat.floor_le (by positivity)

lemma length_cap (hq : 1 < q) (hD : 0 ≤ depth D) : (length q D : ℝ) ≤ depth D :=
  (length_le hq hD).trans (div_le_self hD (by linarith))

lemma length_ge (hq : 1 < q) (hD : 4*q ≤ depth D) :
    depth D/(4*q) ≤ (length q D : ℝ) := by
  have hp : 0 < q := by linarith
  have he : depth D/(2*q) < (length q D : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at he
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma half_exp (x : ℝ) : x ≤ exp (x/2) := by
  have ha := Real.add_one_le_exp (x/4)
  have he : exp (x/2) = exp (x/4) ^ 2 := by
    rw [sq,← Real.exp_add,show x/4 + x/4 = x/2 by ring]
  rw [he]
  rcases le_total x 0 with h|h
  · exact h.trans (sq_nonneg _)
  nlinarith [sq_nonneg (x-4),sq_le_sq₀ (by linarith : 0 ≤ x/4+1) (exp_pos _).le |>.mpr ha]

lemma radius_budget (hp : 1 ≤ p) (hq : p < q) (hD : 0 ≤ depth D) :
    radius (length q D) ^ (q-p) ≤ exp (depth D/2) := by
  have hh := length_le (hp.trans_lt hq) hD
  have hq' := zero_lt_one.trans (hp.trans_lt hq)
  rw [le_div_iff₀ (by positivity)] at hh
  rw [Real.rpow_def_of_pos (radius_pos' _),radius,Real.log_pow,Real.exp_le_exp]
  have hc : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (length q D)) hc) (sub_nonneg.mpr hq.le)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (length q D)) (zero_le_one.trans hp)]

lemma shareError_pos (h : Regime D B) : 0 < shareError D B := div_pos (mul_pos h.pos h.hp) h.bp

lemma feasible (hp : 1 ≤ p) (hq : p < q) (h : Regime D B) :
    shareError D B * radius (length q D) ^ (q-p) ≤ 1 := by
  have hd := h.pos
  have hh := h.hp
  have he := radius_budget hp hq hh.le
  have hn := Real.rpow_nonneg (radius_pos' (length q D)).le (q-p)
  refine (mul_le_mul (div_le_self (mul_nonneg hd.le hh.le) h.one) he hn
    (mul_nonneg hd.le hh.le)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (half_exp (depth D)) hd.le)
    (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,add_halves,depth,Real.exp_log (by positivity),mul_one_div,
    div_self hd.ne']

end Examples

end TruthMines.FourierCritical

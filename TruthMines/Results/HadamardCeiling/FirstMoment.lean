module

public import TruthMines.Results.HadamardCeiling.Directions
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
An L¹ comparison with leading coefficient one. The number of mixing
steps can be selected at the point of use. The same estimate holds
on every quotient by a linear projection of the bottom rows.
-/

variable {I X : Type} [Fintype I] [MetricSpace X]

theorem spread_sq [Nonempty I] (f : I → X) : spread f ^ 2 ≤ pair f := by
  exact (sq_mean (fun i => 𝔼 j, dist (f i) (f j))).trans
    (mean_le fun i => sq_mean (fun j => dist (f i) (f j)))

private theorem absorb {b D E V H L : ℝ}
    (hb : 1 ≤ b) (hD : 0 ≤ D) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hL : 256 * (b^2)^2 ≤ L) (hv : V ≤ H + D * E)
    (hh : H^2 ≤ b^2 * (E^2 + (8*V)^2/L)) :
    V ≤ (b + 1 + 2*D)*E := by
  have hb' : 0 < b := by linarith
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have he : b^2*((8*V)^2/L) ≤ (V/(2*b))^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg V)]
  have hs : H ≤ b*E + V/(2*b) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith [mul_nonneg (show 0 ≤ b*E by positivity) (show 0 ≤ V/(2*b) by positivity)]
  have hx : V*(2*b-1) ≤ 2*b*(b+D)*E := by
    have h : (V - (b+D)*E) ≤ V/(2*b) := by linarith
    linarith [(le_div_iff₀ (by positivity : 0 < 2*b)).1 h]
  have hy : 2*b*(b+D) ≤ (b+1+2*D)*(2*b-1) := by nlinarith
  exact le_of_mul_le_mul_right
    (hx.trans (by linarith [mul_le_mul_of_nonneg_right hy hE])) (by linarith)


variable {m n : ℕ}

def rate (m t : ℕ) := Real.sqrt ((m:ℝ)+1) + 1 + 2*(456+4*(t:ℝ))

theorem rate_one (m t : ℕ) : 1 ≤ rate m t := by
  unfold rate
  linarith [Real.sqrt_nonneg ((m:ℝ)+1), Nat.cast_nonneg (α := ℝ) t]

/-- The affine rank-one comparison for first moments. -/
theorem first_moment [CompleteSpace X] (hX : CN X) (f : Board m n → X)
    {t : ℕ} (ht : 256*((m:ℝ)+1)^2 ≤ 2^t) :
    spread f ≤ rate m t * bill f := by
  by_cases hf : 0 < spread f
  · obtain ⟨g, hd, h⟩ := smooth hX f hf t
    have hh : spread g ^ 2 ≤ ((m:ℝ)+1) * (bill f^2 + (8*spread f)^2 / 2^t) := by
      refine (spread_sq g).trans ((rectangle hX.quad g).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Fintype.expect_const] using mean_le fun u => mean_le (h u)
    have hb : 1 ≤ Real.sqrt ((m:ℝ)+1) :=
      Real.one_le_sqrt.mpr (by simp)
    unfold rate
    apply absorb (H := spread g) (L := 2^t) hb (by positivity) (bill_nn f) (spread_nn f)
    · rw [Real.sq_sqrt (by positivity)]
      exact ht
    · linarith [spread_move f g]
    · rw [Real.sq_sqrt (by positivity)]
      exact hh
  exact (not_lt.mp hf).trans (mul_nonneg (by linarith [rate_one m t]) (bill_nn f))

end TruthMines.Results.HadamardCeiling

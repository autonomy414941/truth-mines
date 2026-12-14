-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Vojta/Geometry/ArithmeticLimit/Construction.
-- Modified for Truth Mines and Lean 4.35.0. Extract the nonarchimedean
-- inequality for limiting logarithms along a filter at one place.
module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The ultrametric inequality for rescaled local logarithms -/

public section
noncomputable section

open Filter Topology Real

namespace TruthMines.Core.NumberTheory.Arith.Place

variable {K : Type} [Field K] [NumberField K]

private lemma rpow_add (w : Place K) (x y : K) {p : ℝ} (hp : 0 ≤ p) :
    (w.abv (x + y)) ^ p ≤ max (1 ^ p : ℝ) (w.abv ((2 : ℕ) : K) ^ p) *
      max (w.abv x ^ p) (w.abv y ^ p) := by
  rw [← Real.rpow_max zero_le_one (w.abv.nonneg _) hp,
    ← Real.rpow_max (w.abv.nonneg _) (w.abv.nonneg _) hp]
  have hm : 0 ≤ max (w.abv x) (w.abv y) := le_max_of_le_left (w.abv.nonneg _)
  rw [← Real.mul_rpow (le_max_of_le_left zero_le_one) hm]
  refine Real.rpow_le_rpow (w.abv.nonneg _) ?_ hp
  cases w with
  | inf v =>
    rw [show (Place.inf v).abv ((2 : ℕ) : K) = 2 by exact (v.map_natCast _).trans (by norm_num),
      max_eq_right (by norm_num), two_mul]
    exact ((Place.inf v).abv.add_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | fin v => exact (v.isNonarchimedean _ _).trans (le_mul_of_one_le_left hm (le_max_left ..))

variable {ι : Type*} {l : Filter ι} [l.NeBot] {s : ι → ℝ} {w : Place K}
  {x y : ι → K} {a b c : ℝ}

omit [l.NeBot] in
private lemma tendsto_power (hx : ∀ᶠ i in l, x i ≠ 0)
    (h : Tendsto (fun i => log (w.abv (x i)) / s i) l (𝓝 a)) :
    Tendsto (fun i => w.abv (x i) ^ (s i)⁻¹) l (𝓝 (exp a)) := by
  refine h.rexp.congr' ?_
  filter_upwards [hx] with i hi
  rw [Real.rpow_def_of_pos (w.abv.pos hi), div_eq_mul_inv]

/-- At every place, the log of a sum divided by a scale tending to infinity
has limit at most the larger of the two corresponding limits. -/
theorem log_limit_add_le (hs : Tendsto s l atTop)
    (hx : ∀ᶠ i in l, x i ≠ 0) (hy : ∀ᶠ i in l, y i ≠ 0)
    (hz : ∀ᶠ i in l, x i + y i ≠ 0)
    (h : Tendsto (fun i => log (w.abv (x i)) / s i) l (𝓝 a))
    (h' : Tendsto (fun i => log (w.abv (y i)) / s i) l (𝓝 b))
    (h'' : Tendsto (fun i => log (w.abv (x i + y i)) / s i) l (𝓝 c)) :
    c ≤ max a b := by
  have h2 := tendsto_power (w := w) (x := fun _ => ((2 : ℕ) : K))
    (.of_forall fun _ => by norm_num) (hs.const_div_atTop _)
  rw [Real.exp_zero] at h2
  have hr := ((tendsto_const_nhds (x := (1 : ℝ))).max h2).mul
    ((tendsto_power hx h).max (tendsto_power hy h'))
  rw [max_self, one_mul] at hr
  rw [← exp_le_exp, exp_monotone.map_max]
  refine le_of_tendsto_of_tendsto (tendsto_power hz h'') hr ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with i hi
  simpa only [Real.one_rpow] using rpow_add w (x i) (y i) (inv_nonneg.mpr hi)

end TruthMines.Core.NumberTheory.Arith.Place

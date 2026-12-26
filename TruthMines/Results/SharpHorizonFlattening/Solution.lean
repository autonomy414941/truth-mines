/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpHorizonFlattening.Statement
import TruthMines.Results.SharpHorizonFlattening.Rotating
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Set Filter Topology
namespace TruthMines.Results.SharpHorizonFlattening

private theorem approach (a : ℝ) (ha : 1 < a) (ha3 : a ^ 3 = 4)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < Real.pi * a / 2) :
    ∃ r ∈ rotatingRatios, q < r := by
  let A := fun e : ℝ => a / (1 + 2 * e)
  have cA : ContinuousAt A 0 := continuousAt_const.div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), 3 * (1 + e) ^ 4 < A e * (4 + 2 * (1 + e) ^ 3) := by
    apply ContinuousAt.eventually_lt
    · fun_prop
    · fun_prop
    · simp [A]
      linarith
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ),
      q * (2 * ((a + e) ^ 3 - (1 + e) ^ 3)) <
        Real.pi * (A e * (4 - (1 + e) ^ 3) / (1 + e)) := by
    apply ContinuousAt.eventually_lt
    · fun_prop
    · apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · norm_num
    · simp [A, ha3]
      linarith
  obtain ⟨e, he, he1, hsmall, hq2⟩ := (Eventually.and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
    (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (show 0 < a - 1 by linarith) : ∀ᶠ t in 𝓝 (0 : ℝ), t < a - 1).and
        (h1.and h2)))).exists
  change 0 < e at he
  have ha0 : 0 < a := by linarith
  let p : Parameters := ⟨e, A e, he, by unfold A; positivity, hsmall⟩
  let b := Real.sqrt ((a - 1) ^ 2 - e ^ 2)
  have hrad : 0 < (a - 1) ^ 2 - e ^ 2 := by nlinarith
  have hb : 0 < b := Real.sqrt_pos.2 hrad
  have hb2 : b ^ 2 = (a - 1) ^ 2 - e ^ 2 := Real.sq_sqrt hrad.le
  have hba : 1 + b ≤ a := by nlinarith
  have hya : p.y b = a := by
    change 1 + Real.sqrt (b ^ 2 + e ^ 2) = a
    rw [hb2, sub_add_cancel, Real.sqrt_sq (by linarith : 0 ≤ a - 1)]
    ring
  have ht : 1 + e < p.target b := by
    unfold Parameters.target
    rw [hya, show a ^ 4 = a ^ 3 * a by ring, ha3]
    change 1 + e < 3 * (4 * a) / (a / (1 + 2 * e) * (4 + 2 * 4))
    field_simp
    linarith
  refine ⟨_, p.rotating hb (by rw [hya, ha3]) ht, ?_⟩
  obtain ⟨hl, hu⟩ := p.length_bounds hb
  apply (lt_div_iff₀ hl).mpr
  rw [Parameters.r, p.y_zero]
  apply lt_of_le_of_lt _ hq2
  apply mul_le_mul_of_nonneg_left _ hq
  apply le_trans hu
  change 2 * ((1 + b + e) ^ 3 - (1 + e) ^ 3) ≤ _
  gcongr

public theorem sharp_horizon_flattening : Claim.sharp_horizon_flattening := by
  refine ⟨upper, ?_⟩
  intro q hq
  let a := (4 : ℝ) ^ (1 / 3 : ℝ)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ha3 : a ^ 3 = 4 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have h0 : 0 < Real.pi * a / 2 := by positivity
  obtain ⟨r, hr, hg⟩ := approach a ha ha3 (max 0 q) (le_max_left _ _) (max_lt h0 hq)
  exact ⟨r, hr, lt_of_le_of_lt (le_max_right _ _) hg⟩

end TruthMines.Results.SharpHorizonFlattening

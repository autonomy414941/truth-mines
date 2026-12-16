import Mathlib.Analysis.Convex.Hull
import TruthMines.LonelyRunnerMixedThresholds.ShiftedZonotope
import TruthMines.LonelyRunnerMixedThresholds.NonConvexStaircase

set_option autoImplicit false

/-!
# Three-Dimensional Shifted Mixed Thresholds, Question 3 Reversal, and Strict Inclusion (`k ≥ 3`)

Establishes the complete three-dimensional boundary geometry of `SMLPS_3` and its separation from
`MLPS_k` for all `k ≥ 3` under Section 5, Open Question 5 of Alathea Jensen, *Mixed thresholds in
the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 2026), p. 21:

* **`classical_lrc_three_mem_smlps`**: Unconditional 4-runner Shifted Lonely Runner membership
  `c₃ = (1/4, 1/4, 1/4) ∈ SMLPS_3`, together with `IsShiftedCoordUpperBoundary c₃` and
  `c₃ ∈ frontier (shiftedMixedLonelinessParamSpace 3)`.
* **`smlps_three_sum_le_three_fourths` and `smlps_three_sum_eq_iff`**: Every `d ∈ SMLPS_3`
  satisfies `d 0 + d 1 + d 2 ≤ 3 / 4`, with equality if and only if `d = (1/4, 1/4, 1/4)`.
* **`classical_lrc_three_not_in_convexHull_other_smlps`**: `c₃ ∉ convexHull ℝ (SMLPS_3 \ {c₃})`,
  completely reversing the unshifted `MLPS_3` answer to Jensen's Question 3
  (`classical_lrc_three_in_convexHull_other_boundary`).
* **`smlps_ssubset_mlps`**: Strict inclusion `SMLPS_k ⊂ MLPS_k` for every dimension `k ≥ 3`
  (contrasting with `SMLPS_2 = MLPS_2` in `ShiftedZonotope.lean`).
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open scoped BigOperators
open Set TruthMines.LonelyRunnerSpectralGap

/-! ### Shifted single-interval avoidance and periodic-grid Bézout lifting -/

lemma single_interval_avoids_bad_shifted {u v d α : ℝ} {s : ℕ}
    (hs : 0 < s) (huv : u ≤ v) (_hd_hi : d ≤ 1 / 2) (hw : 2 * d ≤ (s : ℝ) * (v - u)) :
    ∃ t ∈ Set.Icc u v, d ≤ distInt ((s : ℝ) * t + α) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let m : ℤ := ⌊(s : ℝ) * u + α + d⌋
  have hm_le : (m : ℝ) ≤ (s : ℝ) * u + α + d := Int.floor_le _
  have hm_lt : (s : ℝ) * u + α + d < (m : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hleft : (m : ℝ) + d ≤ (s : ℝ) * u + α
  · exact ⟨u, ⟨le_rfl, huv⟩, distInt_ge_of_Icc m hleft (by linarith)⟩
  · push Not at hleft
    let t : ℝ := ((m : ℝ) + d - α) / (s : ℝ)
    have hst : (s : ℝ) * t + α = (m : ℝ) + d := by
      dsimp [t]
      field_simp [hs_pos.ne']
      ring
    have htu : u ≤ t := by
      dsimp [t]
      rw [le_div_iff₀ hs_pos]
      linarith
    have htv : t ≤ v := by
      dsimp [t]
      rw [div_le_iff₀ hs_pos]
      linarith
    refine ⟨t, ⟨htu, htv⟩, ?_⟩
    rw [hst]
    exact distInt_ge_of_Icc m le_rfl (by linarith)

private lemma periodic_grid_bezout_witness_shifted {a0 b0 g s3 : ℕ}
    {d1 d2 d3 α1 α2 α3 u0 : ℝ}
    (hg : 2 ≤ g) (hcop : Nat.Coprime s3 g) (hd3_le : d3 ≤ 1 / 4)
    (hu0_1 : d1 ≤ distInt ((a0 : ℝ) * u0 + α1))
    (hu0_2 : d2 ≤ distInt ((b0 : ℝ) * u0 + α2)) :
    ∃ t : ℝ,
      d1 ≤ distInt (((g * a0 : ℕ) : ℝ) * t + α1) ∧
      d2 ≤ distInt (((g * b0 : ℕ) : ℝ) * t + α2) ∧
      d3 ≤ distInt ((s3 : ℝ) * t + α3) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hg_ge2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  let base3 : ℝ := (s3 : ℝ) * u0 + (g : ℝ) * α3
  let r : ℤ := ⌈(g : ℝ) * d3 - base3⌉
  have hr_ge : (g : ℝ) * d3 - base3 ≤ (r : ℝ) := Int.le_ceil _
  have hr_lt : (r : ℝ) < (g : ℝ) * d3 - base3 + 1 := Int.ceil_lt_add_one _
  have hbez : (s3 : ℤ) * Nat.gcdA s3 g + (g : ℤ) * Nat.gcdB s3 g = 1 := by
    have h := Nat.gcd_eq_gcd_ab s3 g
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let k : ℤ := r * Nat.gcdA s3 g
  let m : ℤ := -r * Nat.gcdB s3 g
  have hrel : (s3 : ℤ) * k - (g : ℤ) * m = r := by
    dsimp [k, m]
    calc
      (s3 : ℤ) * (r * Nat.gcdA s3 g) - (g : ℤ) * (-r * Nat.gcdB s3 g)
          = r * ((s3 : ℤ) * Nat.gcdA s3 g + (g : ℤ) * Nat.gcdB s3 g) := by ring
      _ = r * 1 := by rw [hbez]
      _ = r := mul_one r
  have hrel_r : (s3 : ℝ) * (k : ℝ) - (g : ℝ) * (m : ℝ) = (r : ℝ) := by
    exact_mod_cast hrel
  let t : ℝ := (u0 + (k : ℝ)) / (g : ℝ)
  refine ⟨t, ?_, ?_, ?_⟩
  · have h1 : (((g * a0 : ℕ) : ℝ) * t + α1) =
        ((a0 : ℝ) * u0 + α1) + (((a0 : ℤ) * k : ℤ) : ℝ) := by
      dsimp [t]
      push_cast
      field_simp [hg_pos.ne']
      ring
    rw [h1, distInt_add_int]
    exact hu0_1
  · have h2 : (((g * b0 : ℕ) : ℝ) * t + α2) =
        ((b0 : ℝ) * u0 + α2) + (((b0 : ℤ) * k : ℤ) : ℝ) := by
      dsimp [t]
      push_cast
      field_simp [hg_pos.ne']
      ring
    rw [h2, distInt_add_int]
    exact hu0_2
  · have h3 : (s3 : ℝ) * t + α3 = (m : ℝ) + (base3 + (r : ℝ)) / (g : ℝ) := by
      dsimp [t, base3]
      field_simp [hg_pos.ne']
      linarith
    rw [h3]
    apply distInt_ge_of_Icc m
    · have hlo : d3 ≤ (base3 + (r : ℝ)) / (g : ℝ) := by
        rw [le_div_iff₀ hg_pos]
        linarith
      linarith
    · have hhi : (base3 + (r : ℝ)) / (g : ℝ) ≤ 1 - d3 := by
        rw [div_le_iff₀ hg_pos]
        have h2d3 : 2 * (g : ℝ) * d3 + 1 ≤ (g : ℝ) := by nlinarith
        linarith
      linarith

/-! ### Unconditional 4-runner Shifted LRC membership: `(1/4, 1/4, 1/4) ∈ SMLPS_3` -/

private lemma coprime_pair_quarter_safe_interval {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (α0 α1 : ℝ) :
    ∃ u v : ℝ,
      min (1 / (2 * (b : ℝ))) (((a : ℝ) + (b : ℝ) - 2) / (4 * (a : ℝ) * (b : ℝ))) ≤ v - u ∧
      u ≤ v ∧
      ∀ t ∈ Set.Icc u v,
        (1 / 4 : ℝ) ≤ distInt ((a : ℝ) * t + α0) ∧
        (1 / 4 : ℝ) ≤ distInt ((b : ℝ) * t + α1) := by
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
  have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha_r hb_r
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by
    have : a + 1 ≤ b := hab
    exact_mod_cast this
  let Δ : ℝ := (a : ℝ) * α1 - (b : ℝ) * α0
  let C : ℝ := ((b : ℝ) - (a : ℝ) - 1) / 2
  let k : ℤ := ⌈C + Δ⌉
  have hk_lo : C ≤ (k : ℝ) - Δ := by linarith [Int.le_ceil (C + Δ)]
  have hk_hi : (k : ℝ) - Δ ≤ C + 1 := by linarith [Int.ceil_lt_add_one (C + Δ)]
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let m0 : ℤ := -k * Nat.gcdB a b
  let m1 : ℤ := k * Nat.gcdA a b
  have hm_rel : (a : ℝ) * (m1 : ℝ) - (b : ℝ) * (m0 : ℝ) = (k : ℝ) := by
    have hz : (a : ℤ) * m1 - (b : ℤ) * m0 = k := by
      dsimp [m0, m1]
      calc
        (a : ℤ) * (k * Nat.gcdA a b) - (b : ℤ) * (-k * Nat.gcdB a b)
            = k * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
        _ = k * 1 := by rw [hbez]
        _ = k := mul_one k
    exact_mod_cast hz
  let u0 : ℝ := ((m0 : ℝ) + 1 / 4 - α0) / (a : ℝ)
  let v0 : ℝ := ((m0 : ℝ) + 3 / 4 - α0) / (a : ℝ)
  let u1 : ℝ := ((m1 : ℝ) + 1 / 4 - α1) / (b : ℝ)
  let v1 : ℝ := ((m1 : ℝ) + 3 / 4 - α1) / (b : ℝ)
  let u : ℝ := max u0 u1
  let v : ℝ := min v0 v1
  have hlen : min (1 / (2 * (b : ℝ))) (((a : ℝ) + (b : ℝ) - 2) / (4 * (a : ℝ) * (b : ℝ))) ≤
      v - u := by
    let target : ℝ := min ((a : ℝ) / 2) (((a : ℝ) + (b : ℝ) - 2) / 4)
    have htarget_div :
        min (1 / (2 * (b : ℝ))) (((a : ℝ) + (b : ℝ) - 2) / (4 * (a : ℝ) * (b : ℝ))) =
          target / ((a : ℝ) * (b : ℝ)) := by
      dsimp [target]
      have hL1 : 1 / (2 * (b : ℝ)) = ((a : ℝ) / 2) / ((a : ℝ) * (b : ℝ)) := by
        field_simp [ha_r.ne', hb_r.ne']
      have hL2 : ((a : ℝ) + (b : ℝ) - 2) / (4 * (a : ℝ) * (b : ℝ)) =
          (((a : ℝ) + (b : ℝ) - 2) / 4) / ((a : ℝ) * (b : ℝ)) := by
        field_simp [ha_r.ne', hb_r.ne']
      rw [hL1, hL2, min_div_div_right hab_pos.le]
    rw [htarget_div, div_le_iff₀ hab_pos]
    have h1 : target ≤ ((a : ℝ) * (b : ℝ)) * (v0 - u0) := by
      have heq : ((a : ℝ) * (b : ℝ)) * (v0 - u0) = (b : ℝ) / 2 := by
        dsimp [u0, v0]; field_simp [ha_r.ne']; ring
      rw [heq]
      exact le_trans (min_le_left _ _) (by linarith)
    have h2 : target ≤ ((a : ℝ) * (b : ℝ)) * (v1 - u1) := by
      have heq : ((a : ℝ) * (b : ℝ)) * (v1 - u1) = (a : ℝ) / 2 := by
        dsimp [u1, v1]; field_simp [hb_r.ne']; ring
      rw [heq]
      exact min_le_left _ _
    have h3 : target ≤ ((a : ℝ) * (b : ℝ)) * (v0 - u1) := by
      have heq : ((a : ℝ) * (b : ℝ)) * (v0 - u1) =
          3 * (b : ℝ) / 4 - (((k : ℝ) - Δ) + (a : ℝ) / 4) := by
        dsimp [v0, u1, Δ]
        field_simp [ha_r.ne', hb_r.ne']
        linarith
      rw [heq]
      refine le_trans (min_le_right _ _) ?_
      dsimp [C] at hk_hi
      linarith
    have h4 : target ≤ ((a : ℝ) * (b : ℝ)) * (v1 - u0) := by
      have heq : ((a : ℝ) * (b : ℝ)) * (v1 - u0) =
          (((k : ℝ) - Δ) + 3 * (a : ℝ) / 4) - (b : ℝ) / 4 := by
        dsimp [v1, u0, Δ]
        field_simp [ha_r.ne', hb_r.ne']
        linarith
      rw [heq]
      refine le_trans (min_le_right _ _) ?_
      dsimp [C] at hk_lo
      linarith
    dsimp [u, v]
    -- Direct 4-case split on `min v0 v1` and `max u0 u1`:
    by_cases hv01 : v0 ≤ v1 <;> by_cases hu01 : u0 ≤ u1
    · rw [min_eq_left hv01, max_eq_right hu01, mul_comm]; linarith
    · push Not at hu01; rw [min_eq_left hv01, max_eq_left hu01.le, mul_comm]; linarith
    · push Not at hv01; rw [min_eq_right hv01.le, max_eq_right hu01, mul_comm]; linarith
    · push Not at hv01 hu01; rw [min_eq_right hv01.le, max_eq_left hu01.le, mul_comm]; linarith
  have hpos_min : 0 ≤ min (1 / (2 * (b : ℝ))) (((a : ℝ) + (b : ℝ) - 2) / (4 * (a : ℝ) * (b : ℝ))) :=
    le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  refine ⟨u, v, hlen, by linarith, fun t ht => ?_⟩
  have htu0 : u0 ≤ t := le_trans (le_max_left u0 u1) ht.1
  have htu1 : u1 ≤ t := le_trans (le_max_right u0 u1) ht.1
  have htv0 : t ≤ v0 := le_trans ht.2 (min_le_left v0 v1)
  have htv1 : t ≤ v1 := le_trans ht.2 (min_le_right v0 v1)
  refine ⟨distInt_ge_of_Icc m0 ?_ ?_, distInt_ge_of_Icc m1 ?_ ?_⟩
  · have := (div_le_iff₀ ha_r).mp htu0; linarith
  · have := (le_div_iff₀ ha_r).mp htv0; linarith
  · have := (div_le_iff₀ hb_r).mp htu1; linarith
  · have := (le_div_iff₀ hb_r).mp htv1; linarith

private lemma shifted_quarter_on_1_2_3 (α0 α1 α2 : ℝ) :
    ∃ t : ℝ,
      (1 / 4 : ℝ) ≤ distInt (1 * t + α0) ∧
      (1 / 4 : ℝ) ≤ distInt (2 * t + α1) ∧
      (1 / 4 : ℝ) ≤ distInt (3 * t + α2) := by
  let tBase : ℝ := 1 / 4 - α0
  let β1 : ℝ := 2 * tBase + α1
  let β2 : ℝ := 3 * tBase + α2
  let m1 : ℤ := ⌊β1⌋
  let f1 : ℝ := Int.fract β1
  have hβ1 : β1 = (m1 : ℝ) + f1 := (Int.floor_add_fract β1).symm
  have hf1_0 : 0 ≤ f1 := Int.fract_nonneg β1
  have hf1_1 : f1 < 1 := Int.fract_lt_one β1
  suffices h_u : ∃ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      (1 / 4 : ℝ) ≤ distInt (2 * u + β1) ∧ (1 / 4 : ℝ) ≤ distInt (3 * u + β2) by
    rcases h_u with ⟨u, ⟨hu0, hu1⟩, h1, h2⟩
    refine ⟨tBase + u, ?_, ?_, ?_⟩
    · have h0 : 1 * (tBase + u) + α0 = (0 : ℤ) + (1 / 4 + u) := by dsimp [tBase]; push_cast; ring
      rw [h0]
      exact distInt_ge_of_Icc 0 (by linarith) (by linarith)
    · have heq : 2 * (tBase + u) + α1 = 2 * u + β1 := by dsimp [β1]; ring
      rwa [heq]
    · have heq : 3 * (tBase + u) + α2 = 3 * u + β2 := by dsimp [β2]; ring
      rwa [heq]
  by_cases h_low : f1 ≤ 1 / 4
  · let uL : ℝ := (1 / 4 - f1) / 2
    let uR : ℝ := (3 / 4 - f1) / 2
    rcases single_interval_avoids_bad_shifted (u := uL) (v := uR) (d := 1 / 4) (α := β2) (s := 3)
        (by decide) (by dsimp [uL, uR]; linarith) (by norm_num)
        (by dsimp [uL, uR]; linarith) with ⟨u, ⟨huL, huR⟩, hu3⟩
    refine ⟨u, ⟨by dsimp [uL] at huL; linarith, by dsimp [uR] at huR; linarith⟩, ?_, by simpa using hu3⟩
    rw [hβ1]
    exact distInt_ge_of_Icc m1 (by dsimp [uL] at huL; linarith) (by dsimp [uR] at huR; linarith)
  · push Not at h_low
    by_cases h_high : 3 / 4 ≤ f1
    · let uL : ℝ := (5 / 4 - f1) / 2
      let uR : ℝ := (7 / 4 - f1) / 2
      rcases single_interval_avoids_bad_shifted (u := uL) (v := uR) (d := 1 / 4) (α := β2) (s := 3)
          (by decide) (by dsimp [uL, uR]; linarith) (by norm_num)
          (by dsimp [uL, uR]; linarith) with ⟨u, ⟨huL, huR⟩, hu3⟩
      refine ⟨u, ⟨by dsimp [uL] at huL; linarith, by dsimp [uR] at huR; linarith⟩, ?_, by simpa using hu3⟩
      rw [hβ1]
      apply distInt_ge_of_Icc (m1 + 1)
      · push_cast; dsimp [uL] at huL; linarith
      · push_cast; dsimp [uR] at huR; linarith
    · push Not at h_high
      let w : ℝ := (3 / 4 - f1) / 2
      have hw_pos : 0 < w := by dsimp [w]; linarith
      have hw_lt : w < 1 / 4 := by dsimp [w]; linarith
      by_cases hw_ge : 1 / 6 ≤ w
      · rcases single_interval_avoids_bad_shifted (u := 0) (v := w) (d := 1 / 4) (α := β2) (s := 3)
            (by decide) hw_pos.le (by norm_num) (by push_cast; linarith) with ⟨u, ⟨hu0, huw⟩, hu3⟩
        refine ⟨u, ⟨hu0, by linarith⟩, ?_, by simpa using hu3⟩
        rw [hβ1]
        exact distInt_ge_of_Icc m1 (by linarith) (by dsimp [w] at huw; linarith)
      · push Not at hw_ge
        by_cases hw_le : w ≤ 1 / 12
        · rcases single_interval_avoids_bad_shifted (u := w + 1 / 4) (v := 1 / 2) (d := 1 / 4)
              (α := β2) (s := 3) (by decide) (by linarith) (by norm_num)
              (by push_cast; linarith) with ⟨u, ⟨huL, huR⟩, hu3⟩
          refine ⟨u, ⟨by linarith, huR⟩, ?_, by simpa using hu3⟩
          rw [hβ1]
          apply distInt_ge_of_Icc (m1 + 1)
          · push_cast; dsimp [w] at huL; linarith
          · push_cast; linarith
        · push Not at hw_le
          have hsafe1_0 : (1 / 4 : ℝ) ≤ distInt (2 * (0 : ℝ) + β1) := by
            rw [hβ1]; exact distInt_ge_of_Icc m1 (by linarith) (by linarith)
          have hsafe1_w : (1 / 4 : ℝ) ≤ distInt (2 * w + β1) := by
            rw [hβ1]; exact distInt_ge_of_Icc m1 (by linarith) (by dsimp [w]; linarith)
          have hsafe1_half : (1 / 4 : ℝ) ≤ distInt (2 * (1 / 2 : ℝ) + β1) := by
            rw [hβ1]; apply distInt_ge_of_Icc (m1 + 1) <;> (push_cast; linarith)
          by_cases h3_0 : (1 / 4 : ℝ) ≤ distInt (3 * (0 : ℝ) + β2)
          · exact ⟨0, ⟨le_rfl, by norm_num⟩, hsafe1_0, h3_0⟩
          · by_cases h3_w : (1 / 4 : ℝ) ≤ distInt (3 * w + β2)
            · exact ⟨w, ⟨hw_pos.le, by linarith⟩, hsafe1_w, h3_w⟩
            · push Not at h3_0 h3_w
              refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, hsafe1_half, ?_⟩
              rcases exists_abs_sub_int_eq_distInt (3 * (0 : ℝ) + β2) with ⟨za, hza⟩
              rcases exists_abs_sub_int_eq_distInt (3 * w + β2) with ⟨zb, hzb⟩
              have hza_lt : |β2 - (za : ℝ)| < 1 / 4 := by
                rw [mul_zero, zero_add] at hza h3_0; linarith
              have hzb_lt : |3 * w + β2 - (zb : ℝ)| < 1 / 4 := by linarith
              rcases abs_lt.mp hza_lt with ⟨hza_lo, hza_hi⟩
              rcases abs_lt.mp hzb_lt with ⟨hzb_lo, hzb_hi⟩
              have hdiff_lo : (-1 : ℝ) < (zb : ℝ) - (za : ℝ) := by linarith
              have hdiff_hi : (zb : ℝ) - (za : ℝ) < 1 := by linarith
              have hz_eq : zb = za := by
                have h1 : (-1 : ℤ) < zb - za := by exact_mod_cast hdiff_lo
                have h2 : zb - za < (1 : ℤ) := by exact_mod_cast hdiff_hi
                omega
              rw [hz_eq] at hzb_hi
              apply distInt_ge_of_Icc (za + 1)
              · push_cast; linarith
              · push_cast; linarith

private lemma holds_quarter_sorted {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hprim : Nat.gcd (Nat.gcd a b) c = 1) :
    HoldsShiftedMixedLRCOn (fun _ : Fin 3 => (1 / 4 : ℝ)) ![a, b, c] := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hc_pos : 0 < c := lt_trans hb_pos hbc
  have h2_quarter : ∀ {p q : ℕ}, 0 < p → 0 < q → p ≠ q →
      ∀ γ0 γ1 : ℝ, ∃ u0 : ℝ,
        (1 / 4 : ℝ) ≤ distInt ((p : ℝ) * u0 + γ0) ∧
        (1 / 4 : ℝ) ≤ distInt ((q : ℝ) * u0 + γ1) := by
    intro p q hp hq hpq γ0 γ1
    have hmem2 : (fun _ : Fin 2 => (1 / 4 : ℝ)) ∈ shiftedMixedLonelinessParamSpace 2 := by
      rw [smlps_two_eq]
      exact ⟨fun _ => ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    let s2 : Fin 2 → ℕ := ![p, q]
    have hs2 : IsDistinctPosSpeeds s2 := by
      refine ⟨fun i => by fin_cases i; exact hp; exact hq, fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact hpq (by simpa [s2] using hij)
      · exfalso; exact hpq (by simpa [s2] using hij.symm)
      · rfl
    rcases hmem2.2 s2 hs2 ![γ0, γ1] with ⟨u0, hu0⟩
    exact ⟨u0, by simpa [s2] using hu0 0, by simpa [s2] using hu0 1⟩
  by_cases hg_ab : 2 ≤ Nat.gcd a b
  · intro α
    let g : ℕ := Nat.gcd a b
    have hg_pos : 0 < g := by omega
    let a0 : ℕ := a / g
    let b0 : ℕ := b / g
    have ha_eq : g * a0 = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hb_eq : g * b0 = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have ha0_pos : 0 < a0 := by
      rcases Nat.eq_zero_or_pos a0 with h0 | hp; · rw [h0, mul_zero] at ha_eq; omega
      · exact hp
    have hb0_pos : 0 < b0 := by
      rcases Nat.eq_zero_or_pos b0 with h0 | hp; · rw [h0, mul_zero] at hb_eq; omega
      · exact hp
    have hab0_ne : a0 ≠ b0 := fun h => by rw [← ha_eq, ← hb_eq, h] at hab; omega
    have hcop_cg : Nat.Coprime c g := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact hprim
    rcases h2_quarter ha0_pos hb0_pos hab0_ne (α 0) (α 1) with ⟨u0, hu0, hu1⟩
    rcases periodic_grid_bezout_witness_shifted hg_ab hcop_cg (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) hu0 hu1
      (α3 := α 2) with ⟨t, ht0, ht1, ht2⟩
    rw [ha_eq] at ht0
    rw [hb_eq] at ht1
    refine ⟨t, fun i => ?_⟩
    fin_cases i
    · simpa using ht0
    · simpa using ht1
    · simpa using ht2
  · by_cases hg_ac : 2 ≤ Nat.gcd a c
    · intro α
      let g : ℕ := Nat.gcd a c
      let a0 : ℕ := a / g
      let c0 : ℕ := c / g
      have ha_eq : g * a0 = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
      have hc_eq : g * c0 = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
      have ha0_pos : 0 < a0 := by
        rcases Nat.eq_zero_or_pos a0 with h0 | hp; · rw [h0, mul_zero] at ha_eq; omega
        · exact hp
      have hc0_pos : 0 < c0 := by
        rcases Nat.eq_zero_or_pos c0 with h0 | hp; · rw [h0, mul_zero] at hc_eq; omega
        · exact hp
      have hac0_ne : a0 ≠ c0 := fun h => by
        have : a < c := lt_trans hab hbc
        rw [← ha_eq, ← hc_eq, h] at this; omega
      have hcop_bg : Nat.Coprime b g := by
        rw [Nat.Coprime]
        have hdvd : Nat.gcd b g ∣ Nat.gcd (Nat.gcd a b) c := by
          apply Nat.dvd_gcd
          · apply Nat.dvd_gcd
            · exact Nat.dvd_trans (Nat.gcd_dvd_right b g) (Nat.gcd_dvd_left a c)
            · exact Nat.gcd_dvd_left b g
          · exact Nat.dvd_trans (Nat.gcd_dvd_right b g) (Nat.gcd_dvd_right a c)
        rw [hprim] at hdvd
        exact Nat.eq_one_of_dvd_one hdvd
      rcases h2_quarter ha0_pos hc0_pos hac0_ne (α 0) (α 2) with ⟨u0, hu0, hu2⟩
      rcases periodic_grid_bezout_witness_shifted hg_ac hcop_bg (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) hu0 hu2
        (α3 := α 1) with ⟨t, ht0, ht2, ht1⟩
      rw [ha_eq] at ht0
      rw [hc_eq] at ht2
      refine ⟨t, fun i => ?_⟩
      fin_cases i
      · simpa using ht0
      · simpa using ht1
      · simpa using ht2
    · by_cases hg_bc : 2 ≤ Nat.gcd b c
      · intro α
        let g : ℕ := Nat.gcd b c
        let b0 : ℕ := b / g
        let c0 : ℕ := c / g
        have hb_eq : g * b0 = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
        have hc_eq : g * c0 = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)
        have hb0_pos : 0 < b0 := by
          rcases Nat.eq_zero_or_pos b0 with h0 | hp; · rw [h0, mul_zero] at hb_eq; omega
          · exact hp
        have hc0_pos : 0 < c0 := by
          rcases Nat.eq_zero_or_pos c0 with h0 | hp; · rw [h0, mul_zero] at hc_eq; omega
          · exact hp
        have hbc0_ne : b0 ≠ c0 := fun h => by rw [← hb_eq, ← hc_eq, h] at hbc; omega
        have hcop_ag : Nat.Coprime a g := by
          rw [Nat.Coprime]
          have hdvd : Nat.gcd a g ∣ Nat.gcd (Nat.gcd a b) c := by
            apply Nat.dvd_gcd
            · apply Nat.dvd_gcd
              · exact Nat.gcd_dvd_left a g
              · exact Nat.dvd_trans (Nat.gcd_dvd_right a g) (Nat.gcd_dvd_left b c)
            · exact Nat.dvd_trans (Nat.gcd_dvd_right a g) (Nat.gcd_dvd_right b c)
          rw [hprim] at hdvd
          exact Nat.eq_one_of_dvd_one hdvd
        rcases h2_quarter hb0_pos hc0_pos hbc0_ne (α 1) (α 2) with ⟨u0, hu1, hu2⟩
        rcases periodic_grid_bezout_witness_shifted hg_bc hcop_ag (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) hu1 hu2
          (α3 := α 0) with ⟨t, ht1, ht2, ht0⟩
        rw [hb_eq] at ht1
        rw [hc_eq] at ht2
        refine ⟨t, fun i => ?_⟩
        fin_cases i
        · simpa using ht0
        · simpa using ht1
        · simpa using ht2
      · -- All three pairwise gcds equal 1!
        have hcop_ab : Nat.Coprime a b := by
          have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
          rw [Nat.Coprime]; omega
        have hcop_ac : Nat.Coprime a c := by
          have hpos : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left c ha
          rw [Nat.Coprime]; omega
        have hcop_bc : Nat.Coprime b c := by
          have hpos : 0 < Nat.gcd b c := Nat.gcd_pos_of_pos_left c hb_pos
          rw [Nat.Coprime]; omega
        by_cases h123 : a = 1 ∧ b = 2 ∧ c = 3
        · rcases h123 with ⟨rfl, rfl, rfl⟩
          intro α
          rcases shifted_quarter_on_1_2_3 (α 0) (α 1) (α 2) with ⟨t, ht0, ht1, ht2⟩
          refine ⟨t, fun i => ?_⟩
          fin_cases i
          · simpa using ht0
          · simpa using ht1
          · simpa using ht2
        · intro α
          rcases coprime_pair_quarter_safe_interval ha hab hcop_ab (α 0) (α 1)
            with ⟨u, v, hlen, huv, hsafe01⟩
          have hc_width : 2 * (1 / 4 : ℝ) ≤ (c : ℝ) * (v - u) := by
            have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
            have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
            have hc_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
            have hbc_r : (b : ℝ) + 1 ≤ (c : ℝ) := by
              have : b + 1 ≤ c := hbc
              exact_mod_cast this
            have hmin1 : 1 / (2 * (c : ℝ)) ≤ 1 / (2 * (b : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            have hpoly : 2 * a * b ≤ c * (a + b - 2) := by
              by_cases ha1 : a = 1
              · subst ha1
                by_cases hb2 : b = 2
                · subst hb2
                  have hc_ne3 : c ≠ 3 := fun hc3 => h123 ⟨rfl, rfl, hc3⟩
                  have hc_ne4 : c ≠ 4 := fun hc4 => by
                    rw [hc4] at hcop_bc; exact absurd hcop_bc (by decide)
                  have hc5 : 5 ≤ c := by omega
                  omega
                · have hb3 : 3 ≤ b := by omega
                  have h1 : (b + 1) * (1 + b - 2) ≤ c * (1 + b - 2) :=
                    Nat.mul_le_mul_right _ (by omega)
                  have h2 : 2 * 1 * b ≤ (b + 1) * (1 + b - 2) := by
                    have : 1 + b - 2 = b - 1 := by omega
                    rw [this]
                    rcases Nat.exists_eq_add_of_le hb3 with ⟨k, rfl⟩
                    have : 3 + k - 1 = k + 2 := by omega
                    rw [this]
                    nlinarith
                  exact le_trans h2 h1
              · by_cases ha2 : a = 2
                · subst ha2
                  have hb3 : 3 ≤ b := by omega
                  have hc_ne4 : c ≠ 4 := fun hc4 => by
                    rw [hc4] at hcop_ac; exact absurd hcop_ac (by decide)
                  have hc5 : 5 ≤ c := by omega
                  have : 2 + b - 2 = b := by omega
                  rw [this]
                  nlinarith
                · have ha3 : 3 ≤ a := by omega
                  rcases Nat.exists_eq_add_of_le ha3 with ⟨ka, rfl⟩
                  have hba1 : 3 + ka + 1 ≤ b := hab
                  rcases Nat.exists_eq_add_of_le hba1 with ⟨kb, rfl⟩
                  have hcb1 : 3 + ka + 1 + kb + 1 ≤ c := hbc
                  rcases Nat.exists_eq_add_of_le hcb1 with ⟨kc, rfl⟩
                  have hsub : 3 + ka + (3 + ka + 1 + kb) - 2 = 2 * ka + kb + 5 := by omega
                  rw [hsub]
                  nlinarith
            have hmin2 : 1 / (2 * (c : ℝ)) ≤
                ((a : ℝ) + (b : ℝ) - 2) / (4 * (a : ℝ) * (b : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hp_r : 2 * (a : ℝ) * (b : ℝ) ≤ (c : ℝ) * ((a : ℝ) + (b : ℝ) - 2) := by
                have hab2 : 2 ≤ a + b := by omega
                have hcast : (((a + b - 2 : ℕ) : ℝ)) = (a : ℝ) + (b : ℝ) - 2 := by
                  rw [Nat.cast_sub hab2, Nat.cast_add]; push_cast; rfl
                rw [← hcast]
                exact_mod_cast hpoly
              nlinarith
            have huv_ge : 1 / (2 * (c : ℝ)) ≤ v - u :=
              le_trans (le_min hmin1 hmin2) hlen
            have := mul_le_mul_of_nonneg_left huv_ge hc_r.le
            have hcancel : (c : ℝ) * (1 / (2 * (c : ℝ))) = 1 / 2 := by
              field_simp [hc_r.ne']
            linarith
          rcases single_interval_avoids_bad_shifted hc_pos huv (by norm_num) hc_width (α := α 2)
            with ⟨t, htIcc, ht2⟩
          rcases hsafe01 t htIcc with ⟨ht0, ht1⟩
          refine ⟨t, fun i => ?_⟩
          fin_cases i
          · simpa using ht0
          · simpa using ht1
          · simpa using ht2

/-- **Unconditional 4-Runner Shifted Lonely Runner Theorem (`c₃ ∈ SMLPS_3`)**:
`c₃ = (1/4, 1/4, 1/4)` belongs to `shiftedMixedLonelinessParamSpace 3`. -/
theorem classical_lrc_three_mem_smlps :
    (fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ shiftedMixedLonelinessParamSpace 3 := by
  refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun s hs => ?_⟩
  let G : ℕ := Nat.gcd (Nat.gcd (s 0) (s 1)) (s 2)
  have hG_pos : 0 < G :=
    Nat.gcd_pos_of_pos_left (s 2) (Nat.gcd_pos_of_pos_left (s 1) (hs.1 0))
  let s' : Fin 3 → ℕ := fun i => s i / G
  have hs'_mul : ∀ i : Fin 3, G * s' i = s i := by
    intro i
    fin_cases i
    · exact Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    · exact Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hs_eq : s = fun i => G * s' i := by ext i; exact (hs'_mul i).symm
  rw [hs_eq, holdsShiftedMixedLRCOn_mul_left_iff hG_pos]
  have hs'_dist : IsDistinctPosSpeeds s' := by
    refine ⟨fun i => ?_, fun i j hij => hs.2 ?_⟩
    · rcases Nat.eq_zero_or_pos (s' i) with h0 | hp
      · exfalso; have := hs.1 i; rw [← hs'_mul i, h0, mul_zero] at this; omega
      · exact hp
    · rw [← hs'_mul i, ← hs'_mul j, hij]
  have hs'_prim : Nat.gcd (Nat.gcd (s' 0) (s' 1)) (s' 2) = 1 := by
    let d' : ℕ := Nat.gcd (Nat.gcd (s' 0) (s' 1)) (s' 2)
    have hdvd : G * d' ∣ G := by
      apply Nat.dvd_gcd
      · apply Nat.dvd_gcd
        · rcases Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left (s' 0) (s' 1)) with ⟨q, hq⟩
          exact ⟨q, by rw [← hs'_mul 0, hq]; ring⟩
        · rcases Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right (s' 0) (s' 1)) with ⟨q, hq⟩
          exact ⟨q, by rw [← hs'_mul 1, hq]; ring⟩
      · rcases (Nat.gcd_dvd_right (Nat.gcd (s' 0) (s' 1)) (s' 2)) with ⟨q, hq⟩
        exact ⟨q, by rw [← hs'_mul 2, hq]; ring⟩
    rcases hdvd with ⟨q, hq⟩
    have h1 : d' * q = 1 :=
      Nat.eq_of_mul_eq_mul_left hG_pos (by linarith)
    exact Nat.eq_one_of_mul_eq_one_right h1
  -- Sort `(s' 0, s' 1, s' 2)` by a permutation `σ : Equiv.Perm (Fin 3)`:
  have hex_perm : ∃ σ : Equiv.Perm (Fin 3),
      s' (σ 0) < s' (σ 1) ∧ s' (σ 1) < s' (σ 2) := by
    have h01 : s' 0 ≠ s' 1 := fun h => absurd (hs'_dist.2 h) (by decide)
    have h02 : s' 0 ≠ s' 2 := fun h => absurd (hs'_dist.2 h) (by decide)
    have h12 : s' 1 ≠ s' 2 := fun h => absurd (hs'_dist.2 h) (by decide)
    have hsw12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hsw01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hsw02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rcases lt_or_gt_of_ne h01 with h01_lt | h10_lt
    · rcases lt_or_gt_of_ne h12 with h12_lt | h21_lt
      · exact ⟨Equiv.refl _, h01_lt, h12_lt⟩
      · rcases lt_or_gt_of_ne h02 with h02_lt | h20_lt
        · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
          · simpa [hsw12_0] using h02_lt
          · simpa using h21_lt
        · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), ?_, ?_⟩
          · simpa [hsw12_0] using h20_lt
          · simpa [hsw02_1] using h01_lt
    · rcases lt_or_gt_of_ne h02 with h02_lt | h20_lt
      · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
        · simpa using h10_lt
        · simpa [hsw01_2] using h02_lt
      · rcases lt_or_gt_of_ne h12 with h12_lt | h21_lt
        · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 2), ?_, ?_⟩
          · simpa [hsw02_1] using h12_lt
          · simpa [hsw02_1, hsw12_0] using h20_lt
        · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
          · simpa [hsw02_1] using h21_lt
          · simpa [hsw02_1] using h10_lt
  rcases hex_perm with ⟨σ, hlt01, hlt12⟩
  have hprim_σ : Nat.gcd (Nat.gcd (s' (σ 0)) (s' (σ 1))) (s' (σ 2)) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hs'_prim]
    have hd_all : ∀ j : Fin 3,
        Nat.gcd (Nat.gcd (s' (σ 0)) (s' (σ 1))) (s' (σ 2)) ∣ s' (σ j) := by
      intro j
      fin_cases j
      · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact Nat.gcd_dvd_right _ _
    have hall : ∀ i : Fin 3,
        Nat.gcd (Nat.gcd (s' (σ 0)) (s' (σ 1))) (s' (σ 2)) ∣ s' i := by
      intro i
      simpa using hd_all (σ.symm i)
    exact Nat.dvd_gcd (Nat.dvd_gcd (hall 0) (hall 1)) (hall 2)
  have hsorted := holds_quarter_sorted (hs'_dist.1 (σ 0)) hlt01 hlt12 hprim_σ
  have heq_vec : (![s' (σ 0), s' (σ 1), s' (σ 2)] : Fin 3 → ℕ) = s' ∘ σ := by
    ext i; fin_cases i <;> rfl
  rw [heq_vec] at hsorted
  exact (holdsShiftedMixedLRCOn_perm (d := fun _ : Fin 3 => (1 / 4 : ℝ)) (s := s') σ).mp hsorted

/-! ### Explicit-shift `(1, 2, 3)` necessary inequalities in all dimensions `k ≥ 3` -/

private lemma exists_speeds_1_2_3 {k : ℕ} {i0 i1 i2 : Fin k}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    ∃ s : Fin k → ℕ, IsDistinctPosSpeeds s ∧ s i0 = 1 ∧ s i1 = 2 ∧ s i2 = 3 := by
  let s : Fin k → ℕ := fun r =>
    if r = i0 then 1
    else if r = i1 then 2
    else if r = i2 then 3
    else 4 + r.1
  have hs0 : s i0 = 1 := by simp [s]
  have hs1 : s i1 = 2 := by simp [s, h01.symm]
  have hs2 : s i2 = 3 := by simp [s, h02.symm, h12.symm]
  have hs_other : ∀ r : Fin k, r ≠ i0 → r ≠ i1 → r ≠ i2 → s r = 4 + r.1 := by
    intro r hr0 hr1 hr2; simp [s, hr0, hr1, hr2]
  refine ⟨s, ⟨fun r => ?_, fun r1 r2 hr => ?_⟩, hs0, hs1, hs2⟩
  · dsimp [s]; split_ifs <;> omega
  · by_cases h10 : r1 = i0
    · rw [h10, hs0] at hr
      by_cases h20 : r2 = i0; · rw [h10, h20]
      · by_cases h21 : r2 = i1; · rw [h21, hs1] at hr; omega
        · by_cases h22 : r2 = i2; · rw [h22, hs2] at hr; omega
          · rw [hs_other r2 h20 h21 h22] at hr; omega
    · by_cases h20 : r2 = i0
      · rw [h20, hs0] at hr
        by_cases h11 : r1 = i1; · rw [h11, hs1] at hr; omega
        · by_cases h12' : r1 = i2; · rw [h12', hs2] at hr; omega
          · rw [hs_other r1 h10 h11 h12'] at hr; omega
      · by_cases h11 : r1 = i1
        · rw [h11, hs1] at hr
          by_cases h21 : r2 = i1; · rw [h11, h21]
          · by_cases h22 : r2 = i2; · rw [h22, hs2] at hr; omega
            · rw [hs_other r2 h20 h21 h22] at hr; omega
        · by_cases h21 : r2 = i1
          · rw [h21, hs1] at hr
            by_cases h12' : r1 = i2; · rw [h12', hs2] at hr; omega
            · rw [hs_other r1 h10 h11 h12'] at hr; omega
          · by_cases h12' : r1 = i2
            · rw [h12', hs2] at hr
              by_cases h22 : r2 = i2; · rw [h12', h22]
              · rw [hs_other r2 h20 h21 h22] at hr; omega
            · by_cases h22 : r2 = i2
              · rw [h22, hs2, hs_other r1 h10 h11 h12'] at hr; omega
              · rw [hs_other r1 h10 h11 h12', hs_other r2 h20 h21 h22] at hr
                exact Fin.ext (by omega)

/-- **Adjacent Bad-Arc Inequality on `(1, 2, 3)`**:
For every `d ∈ SMLPS_k` and pairwise distinct indices `i0, i1, i2`,
`6 * d i0 + 3 * d i1 + 2 * d i2 ≤ 3`. -/
lemma smlps_adj_bound {k : ℕ} {d : Fin k → ℝ}
    (hd : d ∈ shiftedMixedLonelinessParamSpace k)
    {i0 i1 i2 : Fin k} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    6 * d i0 + 3 * d i1 + 2 * d i2 ≤ 3 := by
  by_contra hgt
  push Not at hgt
  rcases exists_speeds_1_2_3 h01 h02 h12 with ⟨s, hs, hs0, hs1, hs2⟩
  have hd1_pos : 0 < d i1 := (hd.1 i1).1
  let gap : ℝ := d i1 + (2 / 3) * d i2 - (1 - 2 * d i0)
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  let δ : ℝ := min (d i1) (gap / 2)
  have hδ_pos : 0 < δ := lt_min hd1_pos (by linarith)
  have hδ_le_d1 : δ ≤ d i1 := min_le_left _ _
  have hδ_le_gap : 2 * δ ≤ gap := by
    have := min_le_right (d i1) (gap / 2); linarith
  let α : Fin k → ℝ := fun r =>
    if r = i0 then d i0
    else if r = i1 then -d i1 + δ
    else if r = i2 then -3 * (d i1 - δ) - d i2 + δ
    else 0
  rcases hd.2 s hs α with ⟨t, ht⟩
  let n : ℤ := ⌊t + d i0⌋
  let f : ℝ := Int.fract (t + d i0)
  have htf : t + d i0 = (n : ℝ) + f := (Int.floor_add_fract (t + d i0)).symm
  have ht0 : d i0 ≤ distInt (t + d i0) := by
    have h := ht i0
    rw [hs0] at h
    simpa [α] using h
  have hf_lo : d i0 ≤ f := le_trans ht0 (min_le_left _ _)
  have hf_hi : f ≤ 1 - d i0 := by
    have := le_trans ht0 (min_le_right _ _)
    linarith
  let u : ℝ := f - d i0
  have hu_lo : 0 ≤ u := by dsimp [u]; linarith
  have hu_hi : u ≤ 1 - 2 * d i0 := by dsimp [u]; linarith
  have htu : t = (n : ℝ) + u := by dsimp [u]; linarith
  have ht1 : d i1 ≤ |(2 : ℝ) * t + α i1 - ((2 * n : ℤ) : ℝ)| :=
    le_trans (by have h := ht i1; rw [hs1] at h; simpa using h) (distInt_le_abs_sub_int _ (2 * n))
  have hα1 : α i1 = -d i1 + δ := by simp [α, h01.symm]
  have hrew1 : (2 : ℝ) * t + α i1 - ((2 * n : ℤ) : ℝ) = 2 * u - d i1 + δ := by
    rw [htu, hα1]; push_cast; ring
  rw [hrew1] at ht1
  have hu_ge : d i1 - δ / 2 ≤ u := by
    rcases le_or_gt (2 * u - d i1 + δ) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at ht1; linarith
    · rw [abs_of_pos hpos] at ht1; linarith
  have ht2 : d i2 ≤ |(3 : ℝ) * t + α i2 - ((3 * n : ℤ) : ℝ)| :=
    le_trans (by have h := ht i2; rw [hs2] at h; simpa using h) (distInt_le_abs_sub_int _ (3 * n))
  have hα2 : α i2 = -3 * (d i1 - δ) - d i2 + δ := by simp [α, h02.symm, h12.symm]
  have hrew2 : (3 : ℝ) * t + α i2 - ((3 * n : ℤ) : ℝ) =
      3 * (u - (d i1 - δ)) - d i2 + δ := by
    rw [htu, hα2]; push_cast; ring
  rw [hrew2] at ht2
  have hlt2_lo : -d i2 < 3 * (u - (d i1 - δ)) - d i2 + δ := by linarith
  have hlt2_hi : 3 * (u - (d i1 - δ)) - d i2 + δ < d i2 := by
    dsimp [gap] at hδ_le_gap
    linarith
  have habs_lt : |3 * (u - (d i1 - δ)) - d i2 + δ| < d i2 :=
    abs_lt.mpr ⟨hlt2_lo, hlt2_hi⟩
  linarith

/-- **One-Gap Bridge Inequality on `(1, 2, 3)`**:
For every `d ∈ SMLPS_k` and pairwise distinct indices `i0, i1, i2`,
if `1 < 3 * d i1 + 2 * d i2`, then `3 * d i0 + d i2 ≤ 1`. -/
lemma smlps_bridge_bound {k : ℕ} {d : Fin k → ℝ}
    (hd : d ∈ shiftedMixedLonelinessParamSpace k)
    {i0 i1 i2 : Fin k} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hbridge : 1 < 3 * d i1 + 2 * d i2) :
    3 * d i0 + d i2 ≤ 1 := by
  by_contra hgt
  push Not at hgt
  rcases exists_speeds_1_2_3 h01 h02 h12 with ⟨s, hs, hs0, hs1, hs2⟩
  have hd2_pos : 0 < d i2 := (hd.1 i2).1
  let gapA : ℝ := 3 * d i1 + 2 * d i2 - 1
  let gapB : ℝ := 2 * (3 * d i0 + d i2 - 1)
  have hgapA : 0 < gapA := by dsimp [gapA]; linarith
  have hgapB : 0 < gapB := by dsimp [gapB]; linarith
  let δ : ℝ := min (d i2) (min (gapA / 4) (gapB / 4))
  have hδ_pos : 0 < δ := lt_min hd2_pos (lt_min (by linarith) (by linarith))
  have hδ_A : 4 * δ ≤ gapA := by
    have := le_trans (min_le_right (d i2) _) (min_le_left (gapA / 4) (gapB / 4)); linarith
  have hδ_B : 4 * δ ≤ gapB := by
    have := le_trans (min_le_right (d i2) _) (min_le_right (gapA / 4) (gapB / 4)); linarith
  let α : Fin k → ℝ := fun r =>
    if r = i0 then d i0
    else if r = i1 then -(4 * d i2 - 2 * δ) / 3 - d i1 + δ
    else if r = i2 then -d i2 + δ
    else 0
  rcases hd.2 s hs α with ⟨t, ht⟩
  let n : ℤ := ⌊t + d i0⌋
  let f : ℝ := Int.fract (t + d i0)
  have htf : t + d i0 = (n : ℝ) + f := (Int.floor_add_fract (t + d i0)).symm
  have ht0 : d i0 ≤ distInt (t + d i0) := by
    have h := ht i0; rw [hs0] at h; simpa [α] using h
  have hf_lo : d i0 ≤ f := le_trans ht0 (min_le_left _ _)
  have hf_hi : f ≤ 1 - d i0 := by
    have := le_trans ht0 (min_le_right _ _); linarith
  let u : ℝ := f - d i0
  have hu_lo : 0 ≤ u := by dsimp [u]; linarith
  have hu_hi : u ≤ 1 - 2 * d i0 := by dsimp [u]; linarith
  have htu : t = (n : ℝ) + u := by dsimp [u]; linarith
  have hα2 : α i2 = -d i2 + δ := by simp [α, h02.symm, h12.symm]
  -- Speed 3 near `3 * n` forces `(2 * d i2 - δ) / 3 ≤ u`:
  have ht2_left : d i2 ≤ |(3 : ℝ) * t + α i2 - ((3 * n : ℤ) : ℝ)| :=
    le_trans (by have h := ht i2; rw [hs2] at h; simpa using h) (distInt_le_abs_sub_int _ (3 * n))
  have hrew2L : (3 : ℝ) * t + α i2 - ((3 * n : ℤ) : ℝ) = 3 * u - d i2 + δ := by
    rw [htu, hα2]; push_cast; ring
  rw [hrew2L] at ht2_left
  have hu_left : (2 * d i2 - δ) / 3 ≤ u := by
    rcases le_or_gt (3 * u - d i2 + δ) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at ht2_left; linarith
    · rw [abs_of_pos hpos] at ht2_left; linarith
  -- Speed 3 near `3 * n + 1` forces `u ≤ (1 - δ) / 3`:
  have ht2_right : d i2 ≤ |(3 : ℝ) * t + α i2 - ((3 * n + 1 : ℤ) : ℝ)| :=
    le_trans (by have h := ht i2; rw [hs2] at h; simpa using h)
      (distInt_le_abs_sub_int _ (3 * n + 1))
  have hrew2R : (3 : ℝ) * t + α i2 - ((3 * n + 1 : ℤ) : ℝ) = 3 * u - d i2 + δ - 1 := by
    rw [htu, hα2]; push_cast; ring
  rw [hrew2R] at ht2_right
  have hu_right : u ≤ (1 - δ) / 3 := by
    have hhi_lt : 3 * u - d i2 + δ - 1 < d i2 := by
      dsimp [gapB] at hδ_B; linarith
    rcases le_or_gt (3 * u - d i2 + δ - 1) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at ht2_right; linarith
    · rw [abs_of_pos hpos] at ht2_right; linarith
  -- Speed 2 near `2 * n` contradicts `(2 * d i2 - δ) / 3 ≤ u ≤ (1 - δ) / 3`:
  have ht1 : d i1 ≤ |(2 : ℝ) * t + α i1 - ((2 * n : ℤ) : ℝ)| :=
    le_trans (by have h := ht i1; rw [hs1] at h; simpa using h) (distInt_le_abs_sub_int _ (2 * n))
  have hα1 : α i1 = -(4 * d i2 - 2 * δ) / 3 - d i1 + δ := by simp [α, h01.symm]
  have hrew1 : (2 : ℝ) * t + α i1 - ((2 * n : ℤ) : ℝ) =
      2 * (u - (2 * d i2 - δ) / 3) - d i1 + δ := by
    rw [htu, hα1]; push_cast; ring
  rw [hrew1] at ht1
  have hlt1_lo : -d i1 < 2 * (u - (2 * d i2 - δ) / 3) - d i1 + δ := by linarith
  have hlt1_hi : 2 * (u - (2 * d i2 - δ) / 3) - d i1 + δ < d i1 := by
    dsimp [gapA] at hδ_A; linarith
  have habs_lt1 : |2 * (u - (2 * d i2 - δ) / 3) - d i1 + δ| < d i1 :=
    abs_lt.mpr ⟨hlt1_lo, hlt1_hi⟩
  linarith

/-! ### Sharp coordinate-sum bound, unique maximizer, and Question 3 reversal at `k = 3` -/

private lemma sorted_three_sum_le {x0 x1 x2 : ℝ}
    (h10 : x1 ≤ x0) (h21 : x2 ≤ x1)
    (hadj : 6 * x0 + 3 * x1 + 2 * x2 ≤ 3)
    (hbr : 1 < 3 * x1 + 2 * x2 → 3 * x0 + x2 ≤ 1) :
    x0 + x1 + x2 ≤ 3 / 4 ∧ (x0 + x1 + x2 = 3 / 4 → x0 = 1 / 4 ∧ x1 = 1 / 4 ∧ x2 = 1 / 4) := by
  by_cases hcase : 1 < 3 * x1 + 2 * x2
  · have h302 : 3 * x0 + x2 ≤ 1 := hbr hcase
    have hx2_le : x2 ≤ 1 / 4 := by linarith
    have hsum : x0 + x1 + x2 ≤ 3 / 4 := by linarith
    refine ⟨hsum, fun heq => ⟨by linarith, by linarith, by linarith⟩⟩
  · push Not at hcase
    have h11_15 : x0 + x1 + x2 ≤ 11 / 15 := by
      have hid : x0 + x1 + x2 =
          (1 / 6) * (6 * x0 + 3 * x1 + 2 * x2) +
            (7 / 30) * (3 * x1 + 2 * x2) - (1 / 5) * (x1 - x2) := by ring
      linarith
    exact ⟨by linarith, fun heq => by linarith⟩

/-- **Sharp Coordinate-Sum Bound on `SMLPS_3`**:
Every `d ∈ shiftedMixedLonelinessParamSpace 3` satisfies `d 0 + d 1 + d 2 ≤ 3 / 4`. -/
theorem smlps_three_sum_le_three_fourths {d : Fin 3 → ℝ}
    (hd : d ∈ shiftedMixedLonelinessParamSpace 3) :
    d 0 + d 1 + d 2 ≤ 3 / 4 := by
  have h_perm : ∀ i0 i1 i2 : Fin 3,
      i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 → d i1 ≤ d i0 → d i2 ≤ d i1 →
      d i0 + d i1 + d i2 ≤ 3 / 4 := fun i0 i1 i2 h01 h02 h12 h10 h21 =>
    (sorted_three_sum_le h10 h21
      (smlps_adj_bound hd h01 h02 h12)
      (smlps_bridge_bound hd h01 h02 h12)).1
  rcases le_total (d 1) (d 0) with h10 | h01
  · rcases le_total (d 2) (d 1) with h21 | h12
    · exact h_perm 0 1 2 (by decide) (by decide) (by decide) h10 h21
    · rcases le_total (d 2) (d 0) with h20 | h02
      · have := h_perm 0 2 1 (by decide) (by decide) (by decide) h20 h12; linarith
      · have := h_perm 2 0 1 (by decide) (by decide) (by decide) h02 h10; linarith
  · rcases le_total (d 2) (d 0) with h20 | h02
    · have := h_perm 1 0 2 (by decide) (by decide) (by decide) h01 h20; linarith
    · rcases le_total (d 2) (d 1) with h21 | h12
      · have := h_perm 1 2 0 (by decide) (by decide) (by decide) h21 h02; linarith
      · have := h_perm 2 1 0 (by decide) (by decide) (by decide) h12 h01; linarith

/-- **Unique Coordinate-Sum Maximizer on `SMLPS_3`**:
For `d ∈ SMLPS_3`, `d 0 + d 1 + d 2 = 3 / 4` holds if and only if `d = (1/4, 1/4, 1/4)`. -/
theorem smlps_three_sum_eq_iff {d : Fin 3 → ℝ}
    (hd : d ∈ shiftedMixedLonelinessParamSpace 3) :
    d 0 + d 1 + d 2 = 3 / 4 ↔ d = (fun _ : Fin 3 => (1 / 4 : ℝ)) := by
  constructor
  · intro hsum
    have h_perm : ∀ i0 i1 i2 : Fin 3,
        i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 → d i1 ≤ d i0 → d i2 ≤ d i1 →
        d i0 + d i1 + d i2 = 3 / 4 →
        d i0 = 1 / 4 ∧ d i1 = 1 / 4 ∧ d i2 = 1 / 4 := fun i0 i1 i2 h01 h02 h12 h10 h21 heq =>
      (sorted_three_sum_le h10 h21
        (smlps_adj_bound hd h01 h02 h12)
        (smlps_bridge_bound hd h01 h02 h12)).2 heq
    have hall : d 0 = 1 / 4 ∧ d 1 = 1 / 4 ∧ d 2 = 1 / 4 := by
      rcases le_total (d 1) (d 0) with h10 | h01
      · rcases le_total (d 2) (d 1) with h21 | h12
        · exact h_perm 0 1 2 (by decide) (by decide) (by decide) h10 h21 hsum
        · rcases le_total (d 2) (d 0) with h20 | h02
          · rcases h_perm 0 2 1 (by decide) (by decide) (by decide) h20 h12 (by linarith) with ⟨a, b, c⟩
            exact ⟨a, c, b⟩
          · rcases h_perm 2 0 1 (by decide) (by decide) (by decide) h02 h10 (by linarith) with ⟨a, b, c⟩
            exact ⟨b, c, a⟩
      · rcases le_total (d 2) (d 0) with h20 | h02
        · rcases h_perm 1 0 2 (by decide) (by decide) (by decide) h01 h20 (by linarith) with ⟨a, b, c⟩
          exact ⟨b, a, c⟩
        · rcases le_total (d 2) (d 1) with h21 | h12
          · rcases h_perm 1 2 0 (by decide) (by decide) (by decide) h21 h02 (by linarith) with ⟨a, b, c⟩
            exact ⟨c, a, b⟩
          · rcases h_perm 2 1 0 (by decide) (by decide) (by decide) h12 h01 (by linarith) with ⟨a, b, c⟩
            exact ⟨c, b, a⟩
    ext i; fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  · rintro rfl
    norm_num

/-- `c₃ = (1/4, 1/4, 1/4)` lies on the coordinatewise upper boundary of `SMLPS_3`. -/
theorem classical_lrc_three_isShiftedCoordUpperBoundary :
    IsShiftedCoordUpperBoundary (fun _ : Fin 3 => (1 / 4 : ℝ)) := by
  refine ⟨classical_lrc_three_mem_smlps, fun i ε hε hmem => ?_⟩
  have hsum := smlps_three_sum_le_three_fourths hmem
  fin_cases i
  · simp [Function.update] at hsum; linarith
  · simp [Function.update] at hsum; linarith
  · simp [Function.update] at hsum; linarith

/-- `c₃ = (1/4, 1/4, 1/4)` lies on the topological boundary `frontier (SMLPS_3)`. -/
theorem classical_lrc_three_mem_frontier_smlps :
    (fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ frontier (shiftedMixedLonelinessParamSpace 3) :=
  mem_frontier_of_isShiftedCoordUpperBoundary (by decide)
    classical_lrc_three_isShiftedCoordUpperBoundary

/-- **Reversal of Jensen Question 3 Under Arbitrary Initial Shifts (`k = 3`)**:
In contrast to unshifted `MLPS_3` (`classical_lrc_three_in_convexHull_other_boundary`), the
classical 4-runner Lonely Runner threshold point `c₃ = (1/4, 1/4, 1/4)` does **not** lie in the
convex hull of `SMLPS_3 \ {c₃}` (and a fortiori does not lie in the convex hull of other shifted
boundary points). -/
theorem classical_lrc_three_not_in_convexHull_other_smlps :
    let c3 : Fin 3 → ℝ := fun _ => 1 / 4
    c3 ∉ convexHull ℝ (shiftedMixedLonelinessParamSpace 3 \ {c3}) := by
  intro c3 hmem
  let H : Set (Fin 3 → ℝ) := {x | x 0 + x 1 + x 2 < 3 / 4}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change x 0 + x 1 + x 2 < 3 / 4 at hx
    change y 0 + y 1 + y 2 < 3 / 4 at hy
    change (a * x 0 + b * y 0) + (a * x 1 + b * y 1) + (a * x 2 + b * y 2) < 3 / 4
    have hcomb : (a * x 0 + b * y 0) + (a * x 1 + b * y 1) + (a * x 2 + b * y 2) =
        a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
    rw [hcomb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy
    · have hax : a * (x 0 + x 1 + x 2) < a * (3 / 4) := mul_lt_mul_of_pos_left hx ha_pos
      have hby : b * (y 0 + y 1 + y 2) ≤ b * (3 / 4) := mul_le_mul_of_nonneg_left hy.le hb
      have : a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) < (a + b) * (3 / 4) := by linarith
      rwa [hab, one_mul] at this
  have hsub : shiftedMixedLonelinessParamSpace 3 \ {c3} ⊆ H := by
    intro x ⟨hx_smlps, hx_ne⟩
    simp only [Set.mem_singleton_iff] at hx_ne
    have hle := smlps_three_sum_le_three_fourths hx_smlps
    have hne_sum : x 0 + x 1 + x 2 ≠ 3 / 4 := fun heq =>
      hx_ne ((smlps_three_sum_eq_iff hx_smlps).mp heq)
    exact lt_of_le_of_ne hle hne_sum
  have hc3_H : c3 ∈ H := convexHull_min hsub hH_conv hmem
  change (1 / 4 : ℝ) + 1 / 4 + 1 / 4 < 3 / 4 at hc3_H
  norm_num at hc3_H

/-! ### Strict Inclusion `SMLPS_k ⊂ MLPS_k` for All Dimensions `k ≥ 3` -/

/-- **Strict Separation of Shifted and Unshifted Mixed Parameter Spaces (`k ≥ 3`)**:
For every dimension `k ≥ 3`, `shiftedMixedLonelinessParamSpace k` is a strict subset of
`mixedLonelinessParamSpace k` (whereas `SMLPS_2 = MLPS_2`). -/
theorem smlps_ssubset_mlps {k : ℕ} (hk : 3 ≤ k) :
    shiftedMixedLonelinessParamSpace k ⊂ mixedLonelinessParamSpace k := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨smlps_subset_mlps k, ?_⟩
  intro heq
  let w : Fin k → ℝ := staircaseVec k 4
  have hw_mlps : w ∈ mixedLonelinessParamSpace k := staircaseVec_mem_mlps hk (by decide)
  rw [← heq] at hw_mlps
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨2, by omega⟩
  let i2 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  have hadj := smlps_adj_bound hw_mlps h01 h02 h12
  have hw0 : w i0 = 1 / 2 - (1 / (4 * (4 : ℝ)) + 1 / (256 * (4 : ℝ) ^ 3)) := by
    simp [w, staircaseVec, i0, d1M, deltaM, etaM]
  have hw1 : w i1 = (16 * (4 : ℝ) - 5) / (16 * (4 : ℝ) * (2 * (4 : ℝ) + 1)) := by
    simp [w, staircaseVec, i1, d3M]
  have hw2 : w i2 = 1 / (4 * (4 : ℝ)) := by
    simp [w, staircaseVec, i2, d2M]
  rw [hw0, hw1, hw2] at hadj
  norm_num at hadj

end TruthMines.LonelyRunnerMixedThresholds

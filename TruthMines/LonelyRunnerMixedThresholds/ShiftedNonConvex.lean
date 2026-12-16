import TruthMines.LonelyRunnerMixedThresholds.ShiftedThreeDim

set_option autoImplicit false

/-!
# Non-Convexity of Shifted Mixed Loneliness Parameter Spaces (`SMLPS_k`, `k ≥ 3`)

Proves that `shiftedMixedLonelinessParamSpace k` is non-convex for every dimension `k ≥ 3`
(contrasting with `SMLPS_2 = MLPS_2`, which is a convex polygon), completing the structural answer
to Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1`
(May 2026), Section 5, Open Question 5 (p. 21) in comparison with Question 2:

* **`smlps_not_convex`**: For every `k ≥ 3`, `¬ Convex ℝ (shiftedMixedLonelinessParamSpace k)`.
  Constructed by lifting two 3-runner shifted threshold vectors with uniform positive safe Lebesgue
  measure on `[0, 1)` — `P₁' = (1/3, 1/30, 1/6)` (safe measure `≥ 1 / 15`) and
  `P₂' = (249/1000, 249/1000, 249/1000)` (safe measure `≥ 1 / (2 · 10^11)`) — to `ℝ^k` via tiny
  tail padding `ε_k`, while their convex combination `(1 / 4) • P₁' + (3 / 4) • P₂'` violates the
  `(1, 2, 3)` one-gap bridge obstruction `smlps_bridge_bound`.
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open scoped BigOperators
open MeasureTheory Set TruthMines.LonelyRunnerSpectralGap

/-! ### Shifted periodic safe sets on `[0, 1]` and exact Lebesgue measure -/

private def shiftedSeg (s : ℕ) (i : ℤ) (φ u v : ℝ) : Set ℝ :=
  Set.Icc (max 0 (((i : ℝ) + u - φ) / (s : ℝ))) (min 1 (((i : ℝ) + v - φ) / (s : ℝ)))

private def shiftedPeriodicUnion (s : ℕ) (φ u v : ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.Icc (0 : ℤ) (s : ℤ), shiftedSeg s i φ u v

private lemma measurableSet_shiftedPeriodicUnion (s : ℕ) (φ u v : ℝ) :
    MeasurableSet (shiftedPeriodicUnion s φ u v) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

private lemma shiftedPeriodicUnion_subset_Icc (s : ℕ) (φ u v : ℝ) :
    shiftedPeriodicUnion s φ u v ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  simp only [shiftedPeriodicUnion, shiftedSeg, Set.mem_iUnion, Finset.mem_Icc] at ht
  rcases ht with ⟨i, _, hlo, hhi⟩
  exact ⟨le_trans (le_max_left 0 _) hlo, le_trans hhi (min_le_left 1 _)⟩

private lemma mem_shiftedPeriodicUnion_safe {s : ℕ} {α d t : ℝ}
    (hs : 0 < s) (ht : t ∈ shiftedPeriodicUnion s (Int.fract α) d (1 - d)) :
    d ≤ distInt ((s : ℝ) * t + α) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  simp only [shiftedPeriodicUnion, shiftedSeg, Set.mem_iUnion, Finset.mem_Icc] at ht
  rcases ht with ⟨i, _, hlo, hhi⟩
  have h1 : (((i : ℝ) + d - Int.fract α) / (s : ℝ)) ≤ t := le_trans (le_max_right 0 _) hlo
  have h2 : t ≤ (((i : ℝ) + (1 - d) - Int.fract α) / (s : ℝ)) := le_trans hhi (min_le_right 1 _)
  have h1' : (i : ℝ) + d - Int.fract α ≤ (s : ℝ) * t := by
    have := (div_le_iff₀ hs_pos).mp h1; linarith
  have h2' : (s : ℝ) * t ≤ (i : ℝ) + (1 - d) - Int.fract α := by
    have := (le_div_iff₀ hs_pos).mp h2; linarith
  have hα : α = (⌊α⌋ : ℝ) + Int.fract α := (Int.floor_add_fract α).symm
  apply distInt_ge_of_Icc (i + ⌊α⌋)
  · push_cast; linarith
  · push_cast; linarith

private lemma shiftedSeg_disjoint {s : ℕ} {φ u v : ℝ}
    (hs : 0 < s) (huv_lt : v - u < 1) :
    Set.PairwiseDisjoint (↑(Finset.Icc (0 : ℤ) (s : ℤ)) : Set ℤ)
      (fun i => shiftedSeg s i φ u v) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_iff]
  intro t ⟨hti, htj⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by
      have : i + 1 ≤ j := hlt; exact_mod_cast this
    have h1 : t ≤ (((i : ℝ) + v - φ) / (s : ℝ)) := le_trans hti.2 (min_le_right 1 _)
    have h2 : (((j : ℝ) + u - φ) / (s : ℝ)) ≤ t := le_trans (le_max_right 0 _) htj.1
    have h3 : (((i : ℝ) + v - φ) / (s : ℝ)) < (((j : ℝ) + u - φ) / (s : ℝ)) :=
      div_lt_div_of_pos_right (by linarith) hs_pos
    linarith
  · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by
      have : j + 1 ≤ i := hgt; exact_mod_cast this
    have h1 : t ≤ (((j : ℝ) + v - φ) / (s : ℝ)) := le_trans htj.2 (min_le_right 1 _)
    have h2 : (((i : ℝ) + u - φ) / (s : ℝ)) ≤ t := le_trans (le_max_right 0 _) hti.1
    have h3 : (((j : ℝ) + v - φ) / (s : ℝ)) < (((i : ℝ) + u - φ) / (s : ℝ)) :=
      div_lt_div_of_pos_right (by linarith) hs_pos
    linarith

private lemma volume_shiftedPeriodicUnion {s : ℕ} {φ u v : ℝ}
    (hs : 0 < s) (hu_pos : 0 < u) (huv : u ≤ v) (hv_lt : v < 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) :
    volume (shiftedPeriodicUnion s φ u v) = ENNReal.ofReal (v - u) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [shiftedPeriodicUnion, measure_biUnion_finset (shiftedSeg_disjoint hs (by linarith))
    (fun _ _ => measurableSet_Icc)]
  have hpart : Finset.Icc (0 : ℤ) (s : ℤ) =
      insert (0 : ℤ) (insert (s : ℤ) (Finset.Ico (1 : ℤ) (s : ℤ))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_notin : (0 : ℤ) ∉ insert (s : ℤ) (Finset.Ico (1 : ℤ) (s : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hs_notin : (s : ℤ) ∉ Finset.Ico (1 : ℤ) (s : ℤ) := by simp
  rw [hpart, Finset.sum_insert h0_notin, Finset.sum_insert hs_notin]
  have hinterior : ∀ i ∈ Finset.Ico (1 : ℤ) (s : ℤ),
      volume (shiftedSeg s i φ u v) = ENNReal.ofReal ((v - u) / (s : ℝ)) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hi_lo : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    have hi_hi : (i : ℝ) ≤ (s : ℝ) - 1 := by
      have : i + 1 ≤ (s : ℤ) := hi.2
      have hr : (i : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    dsimp [shiftedSeg]
    have hmax : max 0 (((i : ℝ) + u - φ) / (s : ℝ)) = (((i : ℝ) + u - φ) / (s : ℝ)) :=
      max_eq_right (div_nonneg (by linarith) hs_pos.le)
    have hmin : min 1 (((i : ℝ) + v - φ) / (s : ℝ)) = (((i : ℝ) + v - φ) / (s : ℝ)) :=
      min_eq_right ((div_le_one hs_pos).mpr (by linarith))
    rw [hmax, hmin, Real.volume_Icc]
    congr 1
    field_simp [hs_pos.ne']
    ring
  rw [Finset.sum_congr rfl hinterior, Finset.sum_const]
  have hcard : (Finset.Ico (1 : ℤ) (s : ℤ)).card = s - 1 := by
    rw [Int.card_Ico]; omega
  rw [hcard]
  have hv0 : volume (shiftedSeg s 0 φ u v) =
      ENNReal.ofReal (max 0 ((v - max φ u) / (s : ℝ))) := by
    dsimp [shiftedSeg]
    rw [Real.volume_Icc]
    push_cast
    have hmin0 : min 1 (((0 : ℝ) + v - φ) / (s : ℝ)) = (v - φ) / (s : ℝ) := by
      rw [zero_add]
      exact min_eq_right ((div_le_one hs_pos).mpr (by linarith))
    have hmax0 : max 0 (((0 : ℝ) + u - φ) / (s : ℝ)) = (max φ u - φ) / (s : ℝ) := by
      rw [zero_add]
      by_cases hφu : φ ≤ u
      · rw [max_eq_right hφu, max_eq_right (div_nonneg (by linarith) hs_pos.le)]
      · push Not at hφu
        rw [max_eq_left hφu.le, sub_self, zero_div,
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le)]
    rw [hmin0, hmax0]
    have hsub : (v - φ) / (s : ℝ) - (max φ u - φ) / (s : ℝ) = (v - max φ u) / (s : ℝ) := by
      field_simp [hs_pos.ne']; ring
    rw [hsub]
    rcases le_or_gt (v - max φ u) 0 with hnp | hp
    · have hdiv_np : (v - max φ u) / (s : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnp hs_pos.le
      rw [max_eq_left hdiv_np, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr hdiv_np]
    · have hdiv_p : 0 ≤ (v - max φ u) / (s : ℝ) := div_nonneg hp.le hs_pos.le
      rw [max_eq_right hdiv_p]
  have hvs : volume (shiftedSeg s (s : ℤ) φ u v) =
      ENNReal.ofReal (max 0 ((min φ v - u) / (s : ℝ))) := by
    dsimp [shiftedSeg]
    rw [Real.volume_Icc]
    push_cast
    have hmaxs : max 0 (((s : ℝ) + u - φ) / (s : ℝ)) = ((s : ℝ) + u - φ) / (s : ℝ) :=
      max_eq_right (div_nonneg (by linarith) hs_pos.le)
    have hmins : min 1 (((s : ℝ) + v - φ) / (s : ℝ)) = ((s : ℝ) + min φ v - φ) / (s : ℝ) := by
      by_cases hφv : φ ≤ v
      · rw [min_eq_left hφv, add_sub_cancel_right, div_self hs_pos.ne']
        exact min_eq_left ((one_le_div hs_pos).mpr (by linarith))
      · push Not at hφv
        rw [min_eq_right hφv.le]
        exact min_eq_right ((div_le_one hs_pos).mpr (by linarith))
    rw [hmaxs, hmins]
    have hsub : ((s : ℝ) + min φ v - φ) / (s : ℝ) - ((s : ℝ) + u - φ) / (s : ℝ) =
        (min φ v - u) / (s : ℝ) := by
      field_simp [hs_pos.ne']; ring
    rw [hsub]
    rcases le_or_gt (min φ v - u) 0 with hnp | hp
    · have hdiv_np : (min φ v - u) / (s : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnp hs_pos.le
      rw [max_eq_left hdiv_np, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr hdiv_np]
    · have hdiv_p : 0 ≤ (min φ v - u) / (s : ℝ) := div_nonneg hp.le hs_pos.le
      rw [max_eq_right hdiv_p]
  rw [hv0, hvs, ← ENNReal.ofReal_nsmul, nsmul_eq_mul,
    ← ENNReal.ofReal_add (le_max_left 0 _)
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hs_pos.le)),
    ← ENNReal.ofReal_add (le_max_left 0 _)
      (add_nonneg (le_max_left 0 _)
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hs_pos.le)))]
  congr 1
  have hcast_sm1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub hs]; push_cast; rfl
  rw [hcast_sm1]
  have hends : max 0 ((v - max φ u) / (s : ℝ)) + max 0 ((min φ v - u) / (s : ℝ)) =
      (v - u) / (s : ℝ) := by
    by_cases h1 : φ ≤ u
    · have h2 : φ ≤ v := le_trans h1 huv
      rw [max_eq_right h1, min_eq_left h2,
        max_eq_right (div_nonneg (by linarith) hs_pos.le),
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le)]
      ring
    · push Not at h1
      by_cases h2 : φ ≤ v
      · rw [max_eq_left h1.le, min_eq_left h2,
          max_eq_right (div_nonneg (by linarith) hs_pos.le),
          max_eq_right (div_nonneg (by linarith) hs_pos.le)]
        field_simp [hs_pos.ne']; ring
      · push Not at h2
        rw [max_eq_left h1.le, min_eq_right h2.le,
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le),
          max_eq_right (div_nonneg (by linarith) hs_pos.le)]
        ring
  have hcombine : max 0 ((v - max φ u) / (s : ℝ)) +
      (max 0 ((min φ v - u) / (s : ℝ)) + ((s : ℝ) - 1) * ((v - u) / (s : ℝ))) =
      (max 0 ((v - max φ u) / (s : ℝ)) + max 0 ((min φ v - u) / (s : ℝ))) +
        ((s : ℝ) - 1) * ((v - u) / (s : ℝ)) := by ring
  rw [hcombine, hends]
  field_simp [hs_pos.ne']
  ring

private lemma volume_bad_shifted_le {s : ℕ} {α d : ℝ}
    (hs : 0 < s) (hd_pos : 0 < d) (hd_lt : d < 1 / 2) :
    volume (Set.Ico (0 : ℝ) 1 \ shiftedPeriodicUnion s (Int.fract α) d (1 - d)) ≤
      ENNReal.ofReal (2 * d) := by
  let U : Set ℝ := shiftedPeriodicUnion s (Int.fract α) d (1 - d)
  have hU_sub : U ⊆ Set.Icc (0 : ℝ) 1 := shiftedPeriodicUnion_subset_Icc _ _ _ _
  have hdiff_sub : Set.Ico (0 : ℝ) 1 \ U ⊆ Set.Icc (0 : ℝ) 1 \ U :=
    fun _ ht => ⟨Set.Ico_subset_Icc_self ht.1, ht.2⟩
  have hmU : MeasurableSet U := measurableSet_shiftedPeriodicUnion _ _ _ _
  have hvolU : volume U = ENNReal.ofReal ((1 - d) - d) :=
    volume_shiftedPeriodicUnion hs hd_pos (by linarith) (by linarith)
      (Int.fract_nonneg α) (Int.fract_lt_one α)
  calc
    volume (Set.Ico (0 : ℝ) 1 \ U)
        ≤ volume (Set.Icc (0 : ℝ) 1 \ U) := measure_mono hdiff_sub
    _ = volume (Set.Icc (0 : ℝ) 1) - volume U :=
          measure_sdiff hU_sub hmU.nullMeasurableSet (by rw [hvolU]; exact ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal 1 - ENNReal.ofReal ((1 - d) - d) := by
          rw [Real.volume_Icc, sub_zero, hvolU]
    _ = ENNReal.ofReal (2 * d) := by
          rw [← ENNReal.ofReal_sub _ (by linarith)]
          congr 1; ring

/-! ### Shifted 2D coprime periodic intersection lower bound and multi-unit corollaries -/

private lemma ovLen_symm_shift' (A B C D : ℝ) (k : ℤ) :
    ovLen A B ((k : ℝ) + C) ((k : ℝ) + D) =
      ovLen C D (((-k : ℤ) : ℝ) + A) (((-k : ℤ) : ℝ) + B) := by
  dsimp [ovLen]
  congr 1
  have h1 : min B ((k : ℝ) + D) = (k : ℝ) + min (-(k : ℝ) + B) D := by
    by_cases h : B ≤ (k : ℝ) + D
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · push Not at h; rw [min_eq_right h.le, min_eq_right (by linarith)]
  have h2 : max A ((k : ℝ) + C) = (k : ℝ) + max (-(k : ℝ) + A) C := by
    by_cases h : A ≤ (k : ℝ) + C
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · push Not at h; rw [max_eq_left h.le, max_eq_left (by linarith)]; ring
  push_cast
  rw [h1, h2, min_comm (-(k : ℝ) + B) D, max_comm (-(k : ℝ) + A) C]
  ring

private lemma volume_subSeg_inter_shiftedSeg {g a b i : ℕ} {j : ℤ} {u v φ d : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hu_pos : 0 < u) (hv_lt : v < 1) (hi_lt : i < g * a) :
    volume (subSeg (g * a) i u v ∩ shiftedSeg (g * b) j φ d (1 - d)) =
      ENNReal.ofReal ((1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
        ovLen ((b : ℝ) * u) ((b : ℝ) * v)
          ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (d - φ))
          ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d - φ))) := by
  have hga : 0 < g * a := Nat.mul_pos hg ha
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hinv_nn : (0 : ℝ) ≤ 1 / ((g : ℝ) * (a : ℝ) * (b : ℝ)) := by positivity
  have hsub01 : subSeg (g * a) i u v ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have hga_r : (0 : ℝ) < ((g * a : ℕ) : ℝ) := by exact_mod_cast hga
    have hi_hi : (i : ℝ) + 1 ≤ ((g * a : ℕ) : ℝ) := by
      have : i + 1 ≤ g * a := hi_lt; exact_mod_cast this
    exact ⟨le_trans (div_nonneg (by positivity) hga_r.le) ht.1,
      le_trans ht.2 ((div_le_one hga_r).mpr (by linarith))⟩
  have hseg_eq : subSeg (g * a) i u v ∩ shiftedSeg (g * b) j φ d (1 - d) =
      Set.Icc (((i : ℝ) + u) / ((g * a : ℕ) : ℝ)) (((i : ℝ) + v) / ((g * a : ℕ) : ℝ)) ∩
        Set.Icc (((j : ℝ) + d - φ) / ((g * b : ℕ) : ℝ))
          (((j : ℝ) + (1 - d) - φ) / ((g * b : ℕ) : ℝ)) := by
    ext t
    simp only [subSeg, shiftedSeg, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h1, h2⟩, ⟨le_trans (le_max_right 0 _) h3, le_trans h4 (min_le_right 1 _)⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have ht01 := hsub01 ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨max_le ht01.1 h3, le_min ht01.2 h4⟩⟩
  rw [hseg_eq, Set.Icc_inter_Icc, Real.volume_Icc]
  dsimp [ovLen]
  have hdiff :
      min (((i : ℝ) + v) / ((g * a : ℕ) : ℝ)) (((j : ℝ) + (1 - d) - φ) / ((g * b : ℕ) : ℝ)) -
        max (((i : ℝ) + u) / ((g * a : ℕ) : ℝ)) (((j : ℝ) + d - φ) / ((g * b : ℕ) : ℝ)) =
      (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
        (min ((b : ℝ) * v)
            ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d - φ)) -
          max ((b : ℝ) * u)
            ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (d - φ))) := by
    push_cast
    have hmin_s : min (((i : ℝ) + v) / ((g : ℝ) * (a : ℝ)))
        (((j : ℝ) + (1 - d) - φ) / ((g : ℝ) * (b : ℝ))) =
        (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
          ((b : ℝ) * (i : ℝ) +
            min ((b : ℝ) * v)
              (((a : ℝ) * (j : ℝ) - (b : ℝ) * (i : ℝ)) + (a : ℝ) * (1 - d - φ))) := by
      have hL : ((i : ℝ) + v) / ((g : ℝ) * (a : ℝ)) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) * ((b : ℝ) * (i : ℝ) + (b : ℝ) * v) := by
        field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
      have hR : ((j : ℝ) + (1 - d) - φ) / ((g : ℝ) * (b : ℝ)) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
            ((b : ℝ) * (i : ℝ) +
              (((a : ℝ) * (j : ℝ) - (b : ℝ) * (i : ℝ)) + (a : ℝ) * (1 - d - φ))) := by
        field_simp [hg_r.ne', ha_r.ne', hb_r.ne']; ring
      rw [hL, hR, ← mul_min_of_nonneg _ _ hinv_nn, add_min]
    have hmax_s : max (((i : ℝ) + u) / ((g : ℝ) * (a : ℝ)))
        (((j : ℝ) + d - φ) / ((g : ℝ) * (b : ℝ))) =
        (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
          ((b : ℝ) * (i : ℝ) +
            max ((b : ℝ) * u)
              (((a : ℝ) * (j : ℝ) - (b : ℝ) * (i : ℝ)) + (a : ℝ) * (d - φ))) := by
      have hL : ((i : ℝ) + u) / ((g : ℝ) * (a : ℝ)) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) * ((b : ℝ) * (i : ℝ) + (b : ℝ) * u) := by
        field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
      have hR : ((j : ℝ) + d - φ) / ((g : ℝ) * (b : ℝ)) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
            ((b : ℝ) * (i : ℝ) +
              (((a : ℝ) * (j : ℝ) - (b : ℝ) * (i : ℝ)) + (a : ℝ) * (d - φ))) := by
        field_simp [hg_r.ne', ha_r.ne', hb_r.ne']; ring
      rw [hL, hR, ← mul_max_of_nonneg _ _ hinv_nn, add_max]
    rw [hmin_s, hmax_s]; ring
  rw [hdiff]
  set X := min ((b : ℝ) * v)
      ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d - φ)) -
    max ((b : ℝ) * u)
      ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (d - φ))
  rcases le_or_gt X 0 with hX0 | hXpos
  · rw [max_eq_left hX0, mul_zero, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hinv_nn hX0)
  · rw [max_eq_right hXpos.le]

private def bezoutBlockMap (a b : ℕ) (rk : ℕ × ℤ) : ℕ × ℤ :=
  let q1 : ℕ := ((-rk.2 * Nat.gcdB a b) % (a : ℤ)).toNat
  let p : ℕ := rk.1 * a + q1
  let q : ℤ := (rk.2 + (b : ℤ) * (p : ℤ)) / (a : ℤ)
  (p, q)

private lemma bezoutBlockMap_rel {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (rk : ℕ × ℤ) :
    (a : ℤ) * (bezoutBlockMap a b rk).2 - (b : ℤ) * ((bezoutBlockMap a b rk).1 : ℤ) = rk.2 ∧
      (bezoutBlockMap a b rk).1 / a = rk.1 ∧
      (bezoutBlockMap a b rk).1 < (rk.1 + 1) * a := by
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have ha_z : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  let rem_z : ℤ := (-rk.2 * Nat.gcdB a b) % (a : ℤ)
  have hrem_nn : 0 ≤ rem_z := Int.emod_nonneg _ ha_z.ne'
  have hrem_lt : rem_z < (a : ℤ) := Int.emod_lt_of_pos _ ha_z
  let q1 : ℕ := rem_z.toNat
  have hq1_z : (q1 : ℤ) = rem_z := Int.toNat_of_nonneg hrem_nn
  have hq1_lt : q1 < a := by
    have : (q1 : ℤ) < (a : ℤ) := by rwa [hq1_z]
    exact_mod_cast this
  let p : ℕ := rk.1 * a + q1
  have hdvd : (a : ℤ) ∣ (rk.2 + (b : ℤ) * (p : ℤ)) := by
    have hdiv_mod : (a : ℤ) * ((-rk.2 * Nat.gcdB a b) / (a : ℤ)) + rem_z =
        -rk.2 * Nat.gcdB a b := Int.mul_ediv_add_emod _ _
    have hrem_eq : rem_z = -rk.2 * Nat.gcdB a b -
        (a : ℤ) * ((-rk.2 * Nat.gcdB a b) / (a : ℤ)) := by linarith [hdiv_mod]
    refine ⟨(b : ℤ) * (rk.1 : ℤ) + rk.2 * Nat.gcdA a b -
        (b : ℤ) * ((-rk.2 * Nat.gcdB a b) / (a : ℤ)), ?_⟩
    have hp_z : (p : ℤ) = (rk.1 : ℤ) * (a : ℤ) + rem_z := by simp [p, hq1_z]
    rw [hp_z]
    calc
      rk.2 + (b : ℤ) * ((rk.1 : ℤ) * (a : ℤ) + rem_z)
          = rk.2 * 1 + (b : ℤ) * ((rk.1 : ℤ) * (a : ℤ) + rem_z) := by ring
      _ = rk.2 * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) +
            (b : ℤ) * ((rk.1 : ℤ) * (a : ℤ) +
              (-rk.2 * Nat.gcdB a b - (a : ℤ) * ((-rk.2 * Nat.gcdB a b) / (a : ℤ)))) := by
            rw [hbez, hrem_eq]
      _ = (a : ℤ) * ((b : ℤ) * (rk.1 : ℤ) + rk.2 * Nat.gcdA a b -
            (b : ℤ) * ((-rk.2 * Nat.gcdB a b) / (a : ℤ))) := by ring
  have hq_mul : (a : ℤ) * ((rk.2 + (b : ℤ) * (p : ℤ)) / (a : ℤ)) =
      rk.2 + (b : ℤ) * (p : ℤ) := Int.mul_ediv_cancel' hdvd
  have hdiv_p : p / a = rk.1 := by
    dsimp [p]
    rw [Nat.mul_comm rk.1 a, Nat.mul_add_div ha, Nat.div_eq_zero_iff.mpr (Or.inr hq1_lt), add_zero]
  have hΦ1 : (bezoutBlockMap a b rk).1 = p := rfl
  have hΦ2 : (bezoutBlockMap a b rk).2 = (rk.2 + (b : ℤ) * (p : ℤ)) / (a : ℤ) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hΦ1, hΦ2]; linarith [hq_mul]
  · rw [hΦ1]; exact hdiv_p
  · rw [hΦ1, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hq1_lt _

private lemma bezoutBlockMap_injective {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    Function.Injective (bezoutBlockMap a b) := by
  intro rk1 rk2 heq
  rcases bezoutBlockMap_rel ha hcop rk1 with ⟨hrel1, hdiv1, _⟩
  rcases bezoutBlockMap_rel ha hcop rk2 with ⟨hrel2, hdiv2, _⟩
  have hp_eq : (bezoutBlockMap a b rk1).1 = (bezoutBlockMap a b rk2).1 := congrArg Prod.fst heq
  have hq_eq : (bezoutBlockMap a b rk1).2 = (bezoutBlockMap a b rk2).2 := congrArg Prod.snd heq
  apply Prod.ext
  · rw [← hdiv1, ← hdiv2, hp_eq]
  · rw [← hrel1, ← hrel2, hp_eq, hq_eq]

private lemma sum_le_sum_of_injective {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (e : α → β) (f : β → ℝ)
    (he_mem : ∀ x ∈ s, e x ∈ t) (he_inj : Function.Injective e)
    (hf_nn : ∀ y ∈ t, 0 ≤ f y) :
    ∑ x ∈ s, f (e x) ≤ ∑ y ∈ t, f y := by
  rw [← Finset.sum_image (f := f) (fun x1 _ x2 _ h => he_inj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact he_mem x hx)
    (fun y hy _ => hf_nn y hy)

private lemma volume_subPeriodicUnion_inter_shifted_ge {g a b : ℕ} {u v φ d : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hu_pos : 0 < u) (_huv : u ≤ v) (hv_lt : v < 1)
    (hd_pos : 0 < d) (_hd_lt : d < 1 / 2)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) :
    ENNReal.ofReal ((1 / ((a : ℝ) * (b : ℝ))) *
      ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((a : ℤ) + (b : ℤ) - 1),
        ovLen ((b : ℝ) * u) ((b : ℝ) * v)
          ((k : ℝ) + (a : ℝ) * (d - φ)) ((k : ℝ) + (a : ℝ) * (1 - d - φ))) ≤
      volume (subPeriodicUnion (g * a) u v ∩ shiftedPeriodicUnion (g * b) φ d (1 - d)) := by
  have hga : 0 < g * a := Nat.mul_pos hg ha
  have hgb : 0 < g * b := Nat.mul_pos hg hb
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let P : Finset (ℕ × ℤ) := Finset.range (g * a) ×ˢ Finset.Icc (0 : ℤ) ((g * b : ℕ) : ℤ)
  have hinter_eq : subPeriodicUnion (g * a) u v ∩ shiftedPeriodicUnion (g * b) φ d (1 - d) =
      ⋃ p ∈ P, (subSeg (g * a) p.1 u v ∩ shiftedSeg (g * b) p.2 φ d (1 - d)) := by
    ext t
    simp only [subPeriodicUnion, shiftedPeriodicUnion, P, Set.mem_inter_iff, Set.mem_iUnion,
      Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi, hti⟩, ⟨j, hj, htj⟩⟩
      exact ⟨i, j, ⟨hi, hj⟩, hti, htj⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hti, htj⟩
      exact ⟨⟨i, hi, hti⟩, ⟨j, hj, htj⟩⟩
  have hpdisj : Set.PairwiseDisjoint (↑P : Set (ℕ × ℤ))
      (fun p => subSeg (g * a) p.1 u v ∩ shiftedSeg (g * b) p.2 φ d (1 - d)) := by
    intro p1 hp1 p2 hp2 hne
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp1) with ⟨hp1a, hp1b⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp2) with ⟨hp2a, hp2b⟩
    rw [Function.onFun]
    by_cases h1 : p1.1 ≠ p2.1
    · exact ((subSeg_disjoint hga hu_pos hv_lt hp1a hp2a h1).mono_left
        Set.inter_subset_left).mono_right Set.inter_subset_left
    · push Not at h1
      have h2 : p1.2 ≠ p2.2 := fun h => hne (Prod.ext h1 h)
      exact ((shiftedSeg_disjoint hgb (by linarith) hp1b hp2b h2).mono_left
        Set.inter_subset_right).mono_right Set.inter_subset_right
  rw [hinter_eq, measure_biUnion_finset hpdisj (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)]
  have hinv_nn : (0 : ℝ) ≤ 1 / ((g : ℝ) * (a : ℝ) * (b : ℝ)) := by positivity
  let cell (i : ℕ) (j : ℤ) : ℝ :=
    (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
      ovLen ((b : ℝ) * u) ((b : ℝ) * v)
        ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (d - φ))
        ((((a : ℤ) * j - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d - φ))
  have hcell_nn : ∀ i j, 0 ≤ cell i j := fun _ _ => mul_nonneg hinv_nn (ovLen_nonneg _ _ _ _)
  have hcell : ∀ p ∈ P,
      volume (subSeg (g * a) p.1 u v ∩ shiftedSeg (g * b) p.2 φ d (1 - d)) =
        ENNReal.ofReal (cell p.1 p.2) := by
    intro p hp
    exact volume_subSeg_inter_shiftedSeg hg ha hb hu_pos hv_lt
      (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
  rw [Finset.sum_congr rfl hcell, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => hcell_nn p.1 p.2)]
  apply ENNReal.ofReal_le_ofReal
  let K : Finset ℤ := Finset.Icc (-(a : ℤ) + 1) ((a : ℤ) + (b : ℤ) - 1)
  let term (k : ℤ) : ℝ :=
    ovLen ((b : ℝ) * u) ((b : ℝ) * v)
      ((k : ℝ) + (a : ℝ) * (d - φ)) ((k : ℝ) + (a : ℝ) * (1 - d - φ))
  let Kpos : Finset ℤ := K.filter (fun k => 0 < term k)
  have hK_eq : ∑ k ∈ K, term k = ∑ k ∈ Kpos, term k := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun k => 0 < term k)]
    suffices h0 : ∑ k ∈ K.filter (fun k => ¬ 0 < term k), term k = 0 by
      dsimp [Kpos]; linarith
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter] at hk
    exact le_antisymm (not_lt.mp hk.2) (ovLen_nonneg _ _ _ _)
  rw [show ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((a : ℤ) + (b : ℤ) - 1), term k = ∑ k ∈ Kpos, term k
    from hK_eq]
  let S : Finset (ℕ × ℤ) := Finset.range g ×ˢ Kpos
  have hΦ_mem : ∀ rk ∈ S, bezoutBlockMap a b rk ∈ P := by
    intro rk hrk
    rcases Finset.mem_product.mp hrk with ⟨hr1, hk⟩
    have hr1_lt : rk.1 < g := Finset.mem_range.mp hr1
    have hpos_k : 0 < term rk.2 := (Finset.mem_filter.mp hk).2
    rcases bezoutBlockMap_rel ha hcop rk with ⟨hrel, _, hp_lt_blk⟩
    have hp_lt : (bezoutBlockMap a b rk).1 < g * a := by
      have : rk.1 + 1 ≤ g := hr1_lt
      nlinarith
    rcases ovLen_pos_imp hpos_k with ⟨hA_lt_D, hC_lt_B⟩
    have hrel_r : (a : ℝ) * ((bezoutBlockMap a b rk).2 : ℝ) -
        (b : ℝ) * ((bezoutBlockMap a b rk).1 : ℝ) = (rk.2 : ℝ) := by
      exact_mod_cast hrel
    have hq_lo : (0 : ℤ) ≤ (bezoutBlockMap a b rk).2 := by
      have hp_nn : (0 : ℝ) ≤ ((bezoutBlockMap a b rk).1 : ℝ) := Nat.cast_nonneg _
      have h1 : (0 : ℝ) < (a : ℝ) * (((bezoutBlockMap a b rk).2 : ℝ) + 1) := by nlinarith
      have h2 : (0 : ℝ) < ((bezoutBlockMap a b rk).2 : ℝ) + 1 :=
        (mul_pos_iff_of_pos_left ha_r).mp h1
      have h3 : (-1 : ℤ) < (bezoutBlockMap a b rk).2 := by
        have : (-1 : ℝ) < ((bezoutBlockMap a b rk).2 : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hq_hi : (bezoutBlockMap a b rk).2 ≤ ((g * b : ℕ) : ℤ) := by
      have hp_hi : ((bezoutBlockMap a b rk).1 : ℝ) + 1 ≤ (g : ℝ) * (a : ℝ) := by
        have : (bezoutBlockMap a b rk).1 + 1 ≤ g * a := hp_lt
        exact_mod_cast this
      have h1 : (a : ℝ) * ((bezoutBlockMap a b rk).2 : ℝ) <
          (a : ℝ) * ((g : ℝ) * (b : ℝ) + 1) := by nlinarith
      have h2 : ((bezoutBlockMap a b rk).2 : ℝ) < (g : ℝ) * (b : ℝ) + 1 :=
        lt_of_mul_lt_mul_left h1 ha_r.le
      have h3 : (bezoutBlockMap a b rk).2 < ((g * b : ℕ) : ℤ) + 1 := by
        push_cast; exact_mod_cast h2
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_lt, Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩⟩
  calc
    (1 / ((a : ℝ) * (b : ℝ))) * ∑ k ∈ Kpos, term k
        = ∑ rk ∈ S, (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) * term rk.2 := by
          dsimp [S]
          rw [Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
    _ = ∑ rk ∈ S, cell (bezoutBlockMap a b rk).1 (bezoutBlockMap a b rk).2 := by
          apply Finset.sum_congr rfl
          intro rk _
          dsimp [cell, term]
          rw [(bezoutBlockMap_rel ha hcop rk).1]
    _ ≤ ∑ p ∈ P, cell p.1 p.2 :=
          sum_le_sum_of_injective S P (bezoutBlockMap a b) (fun p => cell p.1 p.2)
            hΦ_mem (bezoutBlockMap_injective ha hcop) (fun p _ => hcell_nn p.1 p.2)

private lemma volume_inter_shifted_flipped_multi_unit_ge {g a b : ℕ} {u v φ d : ℝ} (q : ℕ)
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hu_pos : 0 < u) (huv : u ≤ v) (hv_lt : v < 1)
    (hd_pos : 0 < d) (hd_lt : d < 1 / 2)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hq_le : (q : ℝ) ≤ (b : ℝ) * (v - u)) :
    ENNReal.ofReal (((q : ℝ) / (b : ℝ)) * (1 - 2 * d)) ≤
      volume (subPeriodicUnion (g * a) u v ∩ shiftedPeriodicUnion (g * b) φ d (1 - d)) := by
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine le_trans ?_
    (volume_subPeriodicUnion_inter_shifted_ge hg ha hb hcop hu_pos huv hv_lt hd_pos hd_lt hφ0 hφ1)
  apply ENNReal.ofReal_le_ofReal
  let A' : ℝ := (a : ℝ) * (d - φ)
  let B' : ℝ := (a : ℝ) * (1 - d - φ)
  have hbij : ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((a : ℤ) + (b : ℤ) - 1),
      ovLen ((b : ℝ) * u) ((b : ℝ) * v)
        ((k : ℝ) + A') ((k : ℝ) + B') =
      ∑ m ∈ Finset.Icc (-((a : ℤ) + (b : ℤ) - 1)) ((a : ℤ) - 1),
        ovLen A' B' ((m : ℝ) + (b : ℝ) * u) ((m : ℝ) + (b : ℝ) * v) := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; exact ⟨-m, ⟨by omega, by omega⟩, by omega⟩
    · intro k _; exact ovLen_symm_shift' ((b : ℝ) * u) ((b : ℝ) * v) A' B' k
  rw [hbij]
  have hmulti := sum_ovLen_multi_unit_ge (A := A') (B := B') (C := (b : ℝ) * u) (D := (b : ℝ) * v)
    (klo := -((a : ℤ) + (b : ℤ) - 1)) (khi := (a : ℤ) - 1) q
    (by dsimp [A', B']; nlinarith)
    (by linarith)
    (by dsimp [A']; push_cast; nlinarith)
    (by dsimp [B']; push_cast; nlinarith)
  have hwidth : B' - A' = (a : ℝ) * (1 - 2 * d) := by dsimp [A', B']; ring
  rw [hwidth] at hmulti
  have hinv_nn : (0 : ℝ) ≤ 1 / ((a : ℝ) * (b : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmulti hinv_nn
  have hrew : (1 / ((a : ℝ) * (b : ℝ))) * ((q : ℝ) * ((a : ℝ) * (1 - 2 * d))) =
      ((q : ℝ) / (b : ℝ)) * (1 - 2 * d) := by
    field_simp [ha_r.ne', hb_r.ne']
  linarith

/-! ### Endpoint 1: `p1ShiftedVec k = (1/3, 1/30, 1/6, ε₁, …, ε₁) ∈ SMLPS_k` (`k ≥ 3`) -/

private noncomputable def p1ShiftedVec (k : ℕ) : Fin k → ℝ := fun i =>
  if i.1 = 0 then 1 / 3
  else if i.1 = 1 then 1 / 30
  else if i.1 = 2 then 1 / 6
  else 1 / (60 * (k : ℝ))

private lemma p1_pair_safe_volume_ge {s0 s2 : ℕ} (hs0 : 0 < s0) (hs2 : 0 < s2) (hne : s0 ≠ s2)
    (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) :
    ENNReal.ofReal (2 / 15 : ℝ) ≤
      volume (subPeriodicUnion s0 (1 / 3) (2 / 3) ∩
        shiftedPeriodicUnion s2 φ (1 / 6) (1 - 1 / 6)) := by
  let g : ℕ := Nat.gcd s0 s2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s2 hs0
  let a : ℕ := s0 / g
  let b : ℕ := s2 / g
  have hsa : g * a = s0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s0 s2)
  have hsb : g * b = s2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s0 s2)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hp; · rw [h0, mul_zero] at hsa; omega
    · exact hp
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | hp; · rw [h0, mul_zero] at hsb; omega
    · exact hp
  have hab_ne : a ≠ b := fun h => hne (by rw [← hsa, ← hsb, h])
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  rw [← hsa, ← hsb]
  by_cases ha2 : 2 ≤ a
  · have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    let q : ℕ := (2 * a) / 3
    have hq_le : (q : ℝ) ≤ (a : ℝ) * (2 / 3) := by
      have h1 : 3 * q ≤ 2 * a := Nat.mul_div_le (2 * a) 3
      have h1_r : 3 * (q : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast h1
      linarith
    have hq_ge : (a : ℝ) / 2 ≤ (q : ℝ) := by
      have hmod : (2 * a) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hdiv : 3 * q + (2 * a) % 3 = 2 * a := Nat.div_add_mod (2 * a) 3
      have h2q : a ≤ 2 * q := by omega
      have h2q_r : (a : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast h2q
      linarith
    refine le_trans ?_
      (volume_subPeriodicUnion_inter_shifted_ge hg ha hb hcop
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ0 hφ1)
    apply ENNReal.ofReal_le_ofReal
    have hmulti := sum_ovLen_multi_unit_ge
      (A := (b : ℝ) * (1 / 3)) (B := (b : ℝ) * (2 / 3))
      (C := (a : ℝ) * (1 / 6 - φ)) (D := (a : ℝ) * (1 - 1 / 6 - φ))
      (klo := -(a : ℤ) + 1) (khi := (a : ℤ) + (b : ℤ) - 1) q
      (by linarith) (by linarith)
      (by push_cast; nlinarith)
      (by push_cast; nlinarith)
    have h16 : (2 / 15 : ℝ) ≤
        (1 / ((a : ℝ) * (b : ℝ))) * ((q : ℝ) * ((b : ℝ) * (2 / 3) - (b : ℝ) * (1 / 3))) := by
      have hrew : (1 / ((a : ℝ) * (b : ℝ))) *
          ((q : ℝ) * ((b : ℝ) * (2 / 3) - (b : ℝ) * (1 / 3))) =
          ((q : ℝ) / (a : ℝ)) * (1 / 3) := by
        field_simp [ha_r.ne', hb_r.ne']; ring
      rw [hrew]
      have hqa : (1 / 2 : ℝ) ≤ (q : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_r]; linarith
      linarith
    have hinv_nn : (0 : ℝ) ≤ 1 / ((a : ℝ) * (b : ℝ)) := by positivity
    linarith [mul_le_mul_of_nonneg_left hmulti hinv_nn]
  · have ha1 : a = 1 := by omega
    rw [ha1] at hcop hab_ne ⊢
    by_cases hb3 : 3 ≤ b
    · let q : ℕ := b / 3
      have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      have hq_le : (q : ℝ) ≤ (b : ℝ) * ((2 / 3 : ℝ) - 1 / 3) := by
        have h1 : 3 * q ≤ b := Nat.mul_div_le b 3
        have h1_r : 3 * (q : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
        linarith
      have hq_ge : (b : ℝ) / 5 ≤ (q : ℝ) := by
        have hmod : b % 3 < 3 := Nat.mod_lt b (by decide)
        have hdiv : 3 * q + b % 3 = b := Nat.div_add_mod b 3
        have h5q : b ≤ 5 * q := by omega
        have h5q_r : (b : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast h5q
        linarith
      refine le_trans ?_
        (volume_inter_shifted_flipped_multi_unit_ge q hg (by decide) hb hcop
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ0 hφ1 hq_le)
      apply ENNReal.ofReal_le_ofReal
      have hqb : (1 / 5 : ℝ) ≤ (q : ℝ) / (b : ℝ) := by rw [le_div_iff₀ hb_r]; linarith
      linarith
    · have hb2 : b = 2 := by omega
      rw [hb2] at hcop ⊢
      refine le_trans ?_
        (volume_subPeriodicUnion_inter_shifted_ge hg (by decide) (by decide) hcop
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ0 hφ1)
      apply ENNReal.ofReal_le_ofReal
      push_cast
      have htel := sum_ovLen_unit_telescopes (A := (2 : ℝ) / 3) (B := (4 : ℝ) / 3)
        (C := (1 : ℝ) / 6 - φ) (n0 := -1) (n1 := 3)
        (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
      have hsplit : ∀ k ∈ Finset.Ico (-1 : ℤ) 3,
          ovLen (2 / 3) (4 / 3) ((k : ℝ) + (1 / 6 - φ)) (((k + 1 : ℤ) : ℝ) + (1 / 6 - φ)) =
            ovLen (2 / 3) (4 / 3) ((k : ℝ) + 1 * (1 / 6 - φ)) ((k : ℝ) + 1 * (1 - 1 / 6 - φ)) +
            ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)) := by
        intro k _
        have h1 : (k : ℝ) + 1 * (1 / 6 - φ) = (k : ℝ) + (1 / 6 - φ) := by ring
        have h2 : (k : ℝ) + 1 * (1 - 1 / 6 - φ) = (k : ℝ) + (5 / 6 - φ) := by ring
        have h3 : (((k + 1 : ℤ) : ℝ) + (1 / 6 - φ)) = (k : ℝ) + (7 / 6 - φ) := by push_cast; ring
        rw [h1, h2, h3]
        exact ovLen_add_split (by norm_num) (by linarith) (by linarith)
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at htel
      have hIco_eq : Finset.Ico (-1 : ℤ) 3 = insert (-1 : ℤ) (Finset.Icc (0 : ℤ) 2) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      have hneg1_zero : ovLen (2 / 3) (4 / 3)
          (((-1 : ℤ) : ℝ) + 1 * (1 / 6 - φ)) (((-1 : ℤ) : ℝ) + 1 * (1 - 1 / 6 - φ)) = 0 := by
        dsimp [ovLen]; apply max_eq_left
        have h1 : min ((4 : ℝ) / 3) (((-1 : ℤ) : ℝ) + 1 * (1 - 1 / 6 - φ)) ≤
            ((-1 : ℤ) : ℝ) + 1 * (1 - 1 / 6 - φ) := min_le_right _ _
        have h2 : ((2 : ℝ) / 3) ≤ max (2 / 3) (((-1 : ℤ) : ℝ) + 1 * (1 / 6 - φ)) := le_max_left _ _
        push_cast at h1 h2 ⊢; linarith
      have hfirst : ∑ k ∈ Finset.Ico (-1 : ℤ) 3,
          ovLen (2 / 3) (4 / 3) ((k : ℝ) + 1 * (1 / 6 - φ)) ((k : ℝ) + 1 * (1 - 1 / 6 - φ)) =
          ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((1 : ℤ) + (2 : ℤ) - 1),
            ovLen ((2 : ℝ) * (1 / 3)) ((2 : ℝ) * (2 / 3))
              ((k : ℝ) + 1 * (1 / 6 - φ)) ((k : ℝ) + 1 * (1 - 1 / 6 - φ)) := by
        rw [hIco_eq, Finset.sum_insert (by simp), hneg1_zero, zero_add]
        norm_num
      let badPos : Finset ℤ := (Finset.Ico (-1 : ℤ) 3).filter
        (fun k : ℤ => 0 < ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)))
      have hbad_eq : ∑ k ∈ Finset.Ico (-1 : ℤ) 3,
          ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)) =
          ∑ k ∈ badPos,
            ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (-1 : ℤ) 3)
          (fun k : ℤ => 0 < ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)))]
        suffices h0 : ∑ k ∈ (Finset.Ico (-1 : ℤ) 3).filter
            (fun k : ℤ => ¬ 0 < ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ))),
            ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)) = 0 by
          dsimp [badPos]; linarith
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_filter] at hk
        exact le_antisymm (not_lt.mp hk.2) (ovLen_nonneg _ _ _ _)
      have hcard1 : badPos.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k1 hk1 k2 hk2
        simp only [badPos, Finset.mem_filter] at hk1 hk2
        rcases ovLen_pos_imp hk1.2 with ⟨hA1, hB1⟩
        rcases ovLen_pos_imp hk2.2 with ⟨hA2, hB2⟩
        have hlt_lo : (-1 : ℝ) < (k2 : ℝ) - (k1 : ℝ) := by linarith
        have hlt_hi : (k2 : ℝ) - (k1 : ℝ) < 1 := by linarith
        have hz_lo : (-1 : ℤ) < k2 - k1 := by exact_mod_cast hlt_lo
        have hz_hi : k2 - k1 < (1 : ℤ) := by exact_mod_cast hlt_hi
        omega
      have hbad_le : ∑ k ∈ badPos,
          ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)) ≤ 1 / 3 := by
        calc
          ∑ k ∈ badPos, ovLen (2 / 3) (4 / 3) ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ))
              ≤ ∑ _k ∈ badPos, (1 / 3 : ℝ) := by
                apply Finset.sum_le_sum
                intro k _
                have hw := ovLen_le_right_width (2 / 3) (4 / 3)
                  ((k : ℝ) + (5 / 6 - φ)) ((k : ℝ) + (7 / 6 - φ)) (by linarith)
                linarith
          _ = (badPos.card : ℝ) * (1 / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (1 / 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by norm_num)
          _ = 1 / 3 := one_mul _
      rw [hfirst, hbad_eq] at htel
      linarith

private lemma p1ShiftedVec_mem_smlps {k : ℕ} (hk : 3 ≤ k) :
    p1ShiftedVec k ∈ shiftedMixedLonelinessParamSpace k := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let eps : ℝ := 1 / (60 * (k : ℝ))
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have heps_lt : eps < 1 / 2 := by
    dsimp [eps]
    have : 1 / (60 * (k : ℝ)) ≤ 1 / 180 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · intro i
    dsimp [p1ShiftedVec]
    split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨heps_pos, heps_lt.le⟩
  · intro s hs α
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    have hs0_pos : (0 : ℝ) < (s i0 : ℝ) := by exact_mod_cast hs.1 i0
    -- Shift time by `-α i0 / s i0` so runner `i0` has zero phase shift:
    let α' (j : Fin k) : ℝ := α j - ((s j : ℝ) / (s i0 : ℝ)) * α i0
    have h02 : s i0 ≠ s i2 := fun h => by have := congrArg Fin.val (hs.2 h); simp [i0, i2] at this
    let S02 : Set ℝ :=
      subPeriodicUnion (s i0) (1 / 3) (1 - 1 / 3) ∩
        shiftedPeriodicUnion (s i2) (Int.fract (α' i2)) (1 / 6) (1 - 1 / 6)
    have hS02_sub : S02 ⊆ Set.Ico (0 : ℝ) 1 :=
      Set.inter_subset_left.trans (subPeriodicUnion_subset_Ico (hs.1 i0) (by norm_num) (by norm_num))
    have hS02_vol : ENNReal.ofReal (2 / 15 : ℝ) ≤ volume S02 := by
      dsimp [S02]
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
      exact p1_pair_safe_volume_ge (hs.1 i0) (hs.1 i2) h02 _
        (Int.fract_nonneg _) (Int.fract_lt_one _)
    let bad1 : Set ℝ :=
      Set.Ico (0 : ℝ) 1 \ shiftedPeriodicUnion (s i1) (Int.fract (α' i1)) (1 / 30) (1 - 1 / 30)
    have hbad1_vol : volume bad1 ≤ ENNReal.ofReal (2 * (1 / 30 : ℝ)) :=
      volume_bad_shifted_le (hs.1 i1) (by norm_num) (by norm_num)
    let tailIdx : Finset (Fin k) := Finset.univ.filter fun j : Fin k => 3 ≤ j.1
    let badTail (j : Fin k) : Set ℝ :=
      Set.Ico (0 : ℝ) 1 \ shiftedPeriodicUnion (s j) (Int.fract (α' j)) eps (1 - eps)
    have hbadTail_vol : volume (⋃ j ∈ tailIdx, badTail j) ≤ ENNReal.ofReal (1 / 30 : ℝ) := by
      calc
        volume (⋃ j ∈ tailIdx, badTail j)
            ≤ ∑ j ∈ tailIdx, volume (badTail j) := measure_biUnion_finset_le tailIdx badTail
        _ ≤ ∑ _j ∈ tailIdx, ENNReal.ofReal (2 * eps) :=
              Finset.sum_le_sum fun j _ => volume_bad_shifted_le (hs.1 j) heps_pos heps_lt
        _ = tailIdx.card • ENNReal.ofReal (2 * eps) := Finset.sum_const _
        _ ≤ k • ENNReal.ofReal (2 * eps) :=
              nsmul_le_nsmul_left zero_le (le_trans (Finset.card_le_univ _) (by simp))
        _ = ENNReal.ofReal ((k : ℝ) * (2 * eps)) := by rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        _ = ENNReal.ofReal (1 / 30 : ℝ) := by
              congr 1; dsimp [eps]; field_simp [(show (0 : ℝ) < (k : ℝ) by linarith).ne']; ring
    let allBad : Set ℝ := bad1 ∪ ⋃ j ∈ tailIdx, badTail j
    have hallBad_lt : volume allBad < ENNReal.ofReal (2 / 15 : ℝ) := by
      calc
        volume allBad
            ≤ volume bad1 + volume (⋃ j ∈ tailIdx, badTail j) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * (1 / 30 : ℝ)) + ENNReal.ofReal (1 / 30 : ℝ) :=
              add_le_add hbad1_vol hbadTail_vol
        _ = ENNReal.ofReal (1 / 10 : ℝ) := by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
        _ < ENNReal.ofReal (2 / 15 : ℝ) :=
              (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    have hne_set : (S02 \ allBad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub := Set.sdiff_eq_empty.mp hempty
      exact (not_le_of_gt hallBad_lt) (le_trans hS02_vol (measure_mono hsub))
    rcases hne_set with ⟨t', ⟨ht0, ht2⟩, hnot_bad⟩
    have ht'_Ico : t' ∈ Set.Ico (0 : ℝ) 1 := hS02_sub ⟨ht0, ht2⟩
    refine ⟨t' - α i0 / (s i0 : ℝ), fun j => ?_⟩
    have hphase : (s j : ℝ) * (t' - α i0 / (s i0 : ℝ)) + α j = (s j : ℝ) * t' + α' j := by
      dsimp [α']; field_simp [hs0_pos.ne']; ring
    rw [hphase]
    dsimp [p1ShiftedVec]
    split_ifs with h_0 h_1 h_2
    · have hj : j = i0 := Fin.ext h_0
      subst hj
      have hα0 : α' i0 = 0 := by dsimp [α']; field_simp [hs0_pos.ne']; ring
      rw [hα0, add_zero]
      exact (mem_subPeriodicUnion_safe (hs.1 i0) (by norm_num) ht0).2
    · have hj : j = i1 := Fin.ext h_1
      subst hj
      have hgood1 : t' ∈ shiftedPeriodicUnion (s i1) (Int.fract (α' i1)) (1 / 30) (1 - 1 / 30) := by
        by_contra hng
        exact hnot_bad (Or.inl ⟨ht'_Ico, hng⟩)
      exact mem_shiftedPeriodicUnion_safe (hs.1 i1) hgood1
    · have hj : j = i2 := Fin.ext h_2
      subst hj
      exact mem_shiftedPeriodicUnion_safe (hs.1 i2) ht2
    · have hj_tail : j ∈ tailIdx := by
        simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hgood : t' ∈ shiftedPeriodicUnion (s j) (Int.fract (α' j)) eps (1 - eps) := by
        by_contra hng
        exact hnot_bad (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_tail, ⟨ht'_Ico, hng⟩⟩))
      exact mem_shiftedPeriodicUnion_safe (hs.1 j) hgood

/-! ### Endpoint 2: `p2ShiftedVec k = (249/1000, 249/1000, 249/1000, ε₂, …, ε₂) ∈ SMLPS_k` -/

private noncomputable def p2ShiftedVec (k : ℕ) : Fin k → ℝ := fun i =>
  if i.1 < 3 then 249 / 1000
  else 1 / (800000000000 * (k : ℝ))

private lemma lipschitz_subinterval_around_fract (t0 L : ℝ) (hL_pos : 0 < L) (hL_hi : L ≤ 1 / 4) :
    ∃ u v : ℝ,
      0 < u ∧ u ≤ v ∧ v < 1 ∧ v - u = L / 2 ∧
      ∀ y ∈ Set.Icc u v, |y - Int.fract t0| ≤ L := by
  let f0 : ℝ := Int.fract t0
  have hf0_0 : 0 ≤ f0 := Int.fract_nonneg t0
  have hf0_1 : f0 < 1 := Int.fract_lt_one t0
  by_cases hf : f0 ≤ 1 / 2
  · refine ⟨f0 + L / 2, f0 + L, by linarith, by linarith, by linarith, by ring, ?_⟩
    intro y ⟨hy1, hy2⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · push Not at hf
    refine ⟨f0 - L, f0 - L / 2, by linarith, by linarith, by linarith, by ring, ?_⟩
    intro y ⟨hy1, hy2⟩
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma p2_sorted_safe_set_measure {s0 s1 s2 : ℕ}
    (hs0 : 0 < s0) (h01 : s0 < s1) (h12 : s1 < s2)
    (α1 α2 : ℝ) :
    ∃ S3 : Set ℝ, MeasurableSet S3 ∧ S3 ⊆ Set.Ico (0 : ℝ) 1 ∧
      ENNReal.ofReal (1 / 200000000000 : ℝ) ≤ volume S3 ∧
      ∀ t ∈ S3,
        (249 / 1000 : ℝ) ≤ distInt ((s0 : ℝ) * t) ∧
        (249 / 1000 : ℝ) ≤ distInt ((s1 : ℝ) * t + α1) ∧
        (249 / 1000 : ℝ) ≤ distInt ((s2 : ℝ) * t + α2) := by
  have hs1 : 0 < s1 := lt_trans hs0 h01
  have hs2 : 0 < s2 := lt_trans hs1 h12
  let G : ℕ := Nat.gcd (Nat.gcd s0 s1) s2
  have hG : 0 < G := Nat.gcd_pos_of_pos_left s2 (Nat.gcd_pos_of_pos_left s1 hs0)
  let c0 : ℕ := s0 / G
  let c1 : ℕ := s1 / G
  let c2 : ℕ := s2 / G
  have hc0_mul : G * c0 = s0 := Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hc1_mul : G * c1 = s1 := Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hc2_mul : G * c2 = s2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc0_pos : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h0 | hp; · rw [h0, mul_zero] at hc0_mul; omega
    · exact hp
  have hc01 : c0 < c1 := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left G hle; omega
  have hc12 : c1 < c2 := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left G hle; omega
  have hc1_pos : 0 < c1 := lt_trans hc0_pos hc01
  have hc2_pos : 0 < c2 := lt_trans hc1_pos hc12
  have hc_prim : Nat.gcd (Nat.gcd c0 c1) c2 = 1 := by
    let d' : ℕ := Nat.gcd (Nat.gcd c0 c1) c2
    have hdvd : G * d' ∣ G := by
      apply Nat.dvd_gcd
      · apply Nat.dvd_gcd
        · rcases Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left c0 c1) with ⟨q, hq⟩
          exact ⟨q, by rw [← hc0_mul, hq]; ring⟩
        · rcases Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right c0 c1) with ⟨q, hq⟩
          exact ⟨q, by rw [← hc1_mul, hq]; ring⟩
      · rcases Nat.gcd_dvd_right (Nat.gcd c0 c1) c2 with ⟨q, hq⟩
        exact ⟨q, by rw [← hc2_mul, hq]; ring⟩
    rcases hdvd with ⟨q, hq⟩
    exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left hG (by linarith))
  -- Case 1: `c2 < 10^8` via `classical_lrc_three_mem_smlps` + Lipschitz pullback along `G`:
  by_cases hc2_lt : c2 < 100000000
  · let cVec : Fin 3 → ℕ := ![c0, c1, c2]
    have hcVec : IsDistinctPosSpeeds cVec := by
      refine ⟨fun i => by fin_cases i; exact hc0_pos; exact hc1_pos; exact hc2_pos, fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [cVec] at hij ⊢ <;> omega
    rcases classical_lrc_three_mem_smlps.2 cVec hcVec ![0, α1, α2] with ⟨t0, ht0⟩
    rcases lipschitz_subinterval_around_fract t0 (1 / 100000000000) (by norm_num) (by norm_num)
      with ⟨u, v, hu_pos, huv, hv_lt, huv_len, hdist_f⟩
    let S3 : Set ℝ := subPeriodicUnion G u v
    refine ⟨S3, measurableSet_subPeriodicUnion G u v,
      subPeriodicUnion_subset_Ico hG hu_pos hv_lt, ?_, ?_⟩
    · dsimp [S3]
      rw [volume_subPeriodicUnion hG hu_pos huv hv_lt, huv_len]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · intro t ht
      rcases mem_subPeriodicUnion_bounds hG hu_pos hv_lt ht with ⟨_, m, _, hlo_m, hhi_m⟩
      let y : ℝ := (G : ℝ) * t - (m : ℝ)
      have hy_Icc : y ∈ Set.Icc u v := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      have hy_dist : |y - Int.fract t0| ≤ 1 / 100000000000 := hdist_f y hy_Icc
      have hlip_c : ∀ (c : ℕ) (γ : ℝ), c < 100000000 →
          (1 / 4 : ℝ) ≤ distInt ((c : ℝ) * t0 + γ) →
          (249 / 1000 : ℝ) ≤ distInt (((G * c : ℕ) : ℝ) * t + γ) := by
        intro c γ hc_lt hq
        have hc_le : (c : ℝ) ≤ 100000000 := by exact_mod_cast hc_lt.le
        have hrew_Gc : (((G * c : ℕ) : ℝ) * t + γ) =
            ((c : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ) + (((c : ℤ) * ((m : ℤ) - ⌊t0⌋) : ℤ) : ℝ) := by
          dsimp [y]; push_cast; ring
        rw [hrew_Gc, distInt_add_int]
        have habs := abs_distInt_sub_distInt_le
          ((c : ℝ) * t0 + γ) ((c : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ)
        have harg : |((c : ℝ) * t0 + γ) - ((c : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ)| =
            (c : ℝ) * |y - Int.fract t0| := by
          have hfr : t0 - (⌊t0⌋ : ℝ) = Int.fract t0 := by linarith [Int.floor_add_fract t0]
          have : ((c : ℝ) * t0 + γ) - ((c : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ) =
              -((c : ℝ) * (y - Int.fract t0)) := by
            calc
              ((c : ℝ) * t0 + γ) - ((c : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ)
                  = (c : ℝ) * ((t0 - (⌊t0⌋ : ℝ)) - y) := by ring
              _ = -((c : ℝ) * (y - Int.fract t0)) := by rw [hfr]; ring
          rw [this, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
        rw [harg] at habs
        have hmul_le : (c : ℝ) * |y - Int.fract t0| ≤ 100000000 * (1 / 100000000000) :=
          mul_le_mul hc_le hy_dist (abs_nonneg _) (by norm_num)
        have hsub := (abs_le.mp habs).2
        linarith
      have ht0_0 : (1 / 4 : ℝ) ≤ distInt ((c0 : ℝ) * t0 + 0) := by simpa [cVec] using ht0 0
      have ht0_1 : (1 / 4 : ℝ) ≤ distInt ((c1 : ℝ) * t0 + α1) := by simpa [cVec] using ht0 1
      have ht0_2 : (1 / 4 : ℝ) ≤ distInt ((c2 : ℝ) * t0 + α2) := by simpa [cVec] using ht0 2
      have h0_res := hlip_c c0 0 (lt_trans (lt_trans hc01 hc12) hc2_lt) ht0_0
      have h1_res := hlip_c c1 α1 (lt_trans hc12 hc2_lt) ht0_1
      have h2_res := hlip_c c2 α2 hc2_lt ht0_2
      rw [hc0_mul, add_zero] at h0_res
      rw [hc1_mul] at h1_res
      rw [hc2_mul] at h2_res
      exact ⟨h0_res, h1_res, h2_res⟩
  · push Not at hc2_lt
    -- Helper for Cases 2 & 3 (`b < 1000` on one pair while the third speed `c_other > 100000`):
    have hpair_branch : ∀ (c_mid c_oth : ℕ) (γ_mid γ_oth : ℝ),
        c0 < c_mid → 100000 ≤ c_oth →
        Nat.gcd (Nat.gcd c0 c_mid) c_oth = 1 →
        c_mid / Nat.gcd c0 c_mid < 1000 →
        ∃ S3 : Set ℝ, MeasurableSet S3 ∧ S3 ⊆ Set.Ico (0 : ℝ) 1 ∧
          ENNReal.ofReal (1 / 200000000000 : ℝ) ≤ volume S3 ∧
          ∀ t ∈ S3,
            (249 / 1000 : ℝ) ≤ distInt (((G * c0 : ℕ) : ℝ) * t) ∧
            (249 / 1000 : ℝ) ≤ distInt (((G * c_mid : ℕ) : ℝ) * t + γ_mid) ∧
            (249 / 1000 : ℝ) ≤ distInt (((G * c_oth : ℕ) : ℝ) * t + γ_oth) := by
      intro c_mid c_oth γ_mid γ_oth h0_mid hc_oth_big hprim3 hb_small
      have hc_mid_pos : 0 < c_mid := lt_trans hc0_pos h0_mid
      have hc_oth_pos : 0 < c_oth := by omega
      let g1 : ℕ := Nat.gcd c0 c_mid
      have hg1 : 0 < g1 := Nat.gcd_pos_of_pos_left c_mid hc0_pos
      let a1 : ℕ := c0 / g1
      let b1 : ℕ := c_mid / g1
      have ha1_mul : g1 * a1 = c0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hb1_mul : g1 * b1 = c_mid := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have ha1_pos : 0 < a1 := by
        rcases Nat.eq_zero_or_pos a1 with h0 | hp; · rw [h0, mul_zero] at ha1_mul; omega
        · exact hp
      have hab1_lt : a1 < b1 := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left g1 hle; omega
      have hb1_pos : 0 < b1 := lt_trans ha1_pos hab1_lt
      have hmem2_third : (fun _ : Fin 2 => (1 / 3 : ℝ)) ∈ shiftedMixedLonelinessParamSpace 2 := by
        rw [smlps_two_eq]
        exact ⟨fun _ => ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      let s2Vec : Fin 2 → ℕ := ![a1, b1]
      have hs2Vec : IsDistinctPosSpeeds s2Vec := by
        refine ⟨fun i => by fin_cases i; exact ha1_pos; exact hb1_pos, fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [s2Vec] at hij ⊢ <;> omega
      rcases hmem2_third.2 s2Vec hs2Vec ![0, γ_mid] with ⟨t0, ht0⟩
      rcases lipschitz_subinterval_around_fract t0 (1 / 20000) (by norm_num) (by norm_num)
        with ⟨u, v, hu_pos, huv, hv_lt, huv_len, hdist_f⟩
      let S3 : Set ℝ :=
        subPeriodicUnion (G * g1) u v ∩
          shiftedPeriodicUnion (G * c_oth) (Int.fract γ_oth) (249 / 1000) (1 - 249 / 1000)
      have hGg1 : 0 < G * g1 := Nat.mul_pos hG hg1
      refine ⟨S3,
        (measurableSet_subPeriodicUnion _ _ _).inter (measurableSet_shiftedPeriodicUnion _ _ _ _),
        Set.inter_subset_left.trans (subPeriodicUnion_subset_Ico hGg1 hu_pos hv_lt),
        ?_, ?_⟩
      · have hcop_g1_oth : Nat.Coprime g1 c_oth := by
          rwa [Nat.Coprime]
        let q : ℕ := c_oth / 40000
        have hc_oth_r : (0 : ℝ) < (c_oth : ℝ) := by exact_mod_cast hc_oth_pos
        have hq_le : (q : ℝ) ≤ (c_oth : ℝ) * (v - u) := by
          rw [huv_len]
          have h1 : 40000 * q ≤ c_oth := Nat.mul_div_le c_oth 40000
          have h1_r : 40000 * (q : ℝ) ≤ (c_oth : ℝ) := by exact_mod_cast h1
          linarith
        have hq_ge : (c_oth : ℝ) / 80000 ≤ (q : ℝ) := by
          have hmod : c_oth % 40000 < 40000 := Nat.mod_lt c_oth (by decide)
          have hdiv : 40000 * q + c_oth % 40000 = c_oth := Nat.div_add_mod c_oth 40000
          have h2q : c_oth ≤ 80000 * q := by omega
          have h2q_r : (c_oth : ℝ) ≤ 80000 * (q : ℝ) := by exact_mod_cast h2q
          linarith
        dsimp [S3]
        refine le_trans ?_
          (volume_inter_shifted_flipped_multi_unit_ge q hG hg1 hc_oth_pos hcop_g1_oth
            hu_pos huv hv_lt (by norm_num) (by norm_num)
            (Int.fract_nonneg γ_oth) (Int.fract_lt_one γ_oth) hq_le)
        apply ENNReal.ofReal_le_ofReal
        have hqb : (1 / 80000 : ℝ) ≤ (q : ℝ) / (c_oth : ℝ) := by
          rw [le_div_iff₀ hc_oth_r]; linarith
        linarith
      · intro t ⟨ht_sub, ht_oth⟩
        rcases mem_subPeriodicUnion_bounds hGg1 hu_pos hv_lt ht_sub with ⟨_, m, _, hlo_m, hhi_m⟩
        let y : ℝ := ((G * g1 : ℕ) : ℝ) * t - (m : ℝ)
        have hy_Icc : y ∈ Set.Icc u v := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
        have hy_dist : |y - Int.fract t0| ≤ 1 / 20000 := hdist_f y hy_Icc
        have hlip2 : ∀ (r_sp : ℕ) (γ : ℝ), r_sp < 1000 →
            (1 / 3 : ℝ) ≤ distInt ((r_sp : ℝ) * t0 + γ) →
            (249 / 1000 : ℝ) ≤ distInt ((((G * g1) * r_sp : ℕ) : ℝ) * t + γ) := by
          intro r_sp γ hr_lt hthird
          have hr_le : (r_sp : ℝ) ≤ 1000 := by exact_mod_cast hr_lt.le
          have hrew : ((((G * g1) * r_sp : ℕ) : ℝ) * t + γ) =
              ((r_sp : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ) +
                (((r_sp : ℤ) * ((m : ℤ) - ⌊t0⌋) : ℤ) : ℝ) := by
            dsimp [y]; push_cast; ring
          rw [hrew, distInt_add_int]
          have habs := abs_distInt_sub_distInt_le
            ((r_sp : ℝ) * t0 + γ) ((r_sp : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ)
          have harg : |((r_sp : ℝ) * t0 + γ) - ((r_sp : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ)| =
              (r_sp : ℝ) * |y - Int.fract t0| := by
            have hfr : t0 - (⌊t0⌋ : ℝ) = Int.fract t0 := by linarith [Int.floor_add_fract t0]
            have : ((r_sp : ℝ) * t0 + γ) - ((r_sp : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ) =
                -((r_sp : ℝ) * (y - Int.fract t0)) := by
              calc
                ((r_sp : ℝ) * t0 + γ) - ((r_sp : ℝ) * (y + (⌊t0⌋ : ℝ)) + γ)
                    = (r_sp : ℝ) * ((t0 - (⌊t0⌋ : ℝ)) - y) := by ring
                _ = -((r_sp : ℝ) * (y - Int.fract t0)) := by rw [hfr]; ring
            rw [this, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg r_sp)]
          rw [harg] at habs
          have hmul_le : (r_sp : ℝ) * |y - Int.fract t0| ≤ 1000 * (1 / 20000) :=
            mul_le_mul hr_le hy_dist (abs_nonneg _) (by norm_num)
          have hsub := (abs_le.mp habs).2
          linarith
        have h0_res := hlip2 a1 0 (lt_trans hab1_lt hb_small) (by simpa [s2Vec] using ht0 0)
        have hmid_res := hlip2 b1 γ_mid hb_small (by simpa [s2Vec] using ht0 1)
        have hmul0 : (G * g1) * a1 = G * c0 := by rw [Nat.mul_assoc, ha1_mul]
        have hmul1 : (G * g1) * b1 = G * c_mid := by rw [Nat.mul_assoc, hb1_mul]
        rw [hmul0, add_zero] at h0_res
        rw [hmul1] at hmid_res
        exact ⟨h0_res, hmid_res, mem_shiftedPeriodicUnion_safe (Nat.mul_pos hG hc_oth_pos) ht_oth⟩
    let g01 : ℕ := Nat.gcd c0 c1
    let b01 : ℕ := c1 / g01
    let g02 : ℕ := Nat.gcd c0 c2
    let b02 : ℕ := c2 / g02
    by_cases hb01_lt : b01 < 1000
    · -- Case 2: `b01 < 1000` and `c2 ≥ 10^8 ≥ 100000`:
      rcases hpair_branch c1 c2 α1 α2 hc01 (by omega) hc_prim hb01_lt
        with ⟨S3, hmS, hsubS, hvolS, hsafeS⟩
      refine ⟨S3, hmS, hsubS, hvolS, fun t ht => ?_⟩
      rcases hsafeS t ht with ⟨h0, h1, h2⟩
      rw [hc0_mul] at h0; rw [hc1_mul] at h1; rw [hc2_mul] at h2
      exact ⟨h0, h1, h2⟩
    · by_cases hb02_lt : b02 < 1000
      · -- Case 3: `b02 < 1000` and `c2 ≥ 10^8` implies `c1 > c0 ≥ g02 > 100000`:
        have hg02_big : 100000 ≤ c1 := by
          have hmul02 : g02 * b02 = c2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right c0 c2)
          have hg02_le_c0 : g02 ≤ c0 := Nat.le_of_dvd hc0_pos (Nat.gcd_dvd_left c0 c2)
          nlinarith
        have hprim_swap : Nat.gcd (Nat.gcd c0 c2) c1 = 1 := by
          apply Nat.eq_one_of_dvd_one
          rw [← hc_prim]
          apply Nat.dvd_gcd
          · apply Nat.dvd_gcd
            · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left c0 c2)
            · exact Nat.gcd_dvd_right _ _
          · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right c0 c2)
        rcases hpair_branch c2 c1 α2 α1 (lt_trans hc01 hc12) hg02_big hprim_swap hb02_lt
          with ⟨S3, hmS, hsubS, hvolS, hsafeS⟩
        refine ⟨S3, hmS, hsubS, hvolS, fun t ht => ?_⟩
        rcases hsafeS t ht with ⟨h0, h2, h1⟩
        rw [hc0_mul] at h0; rw [hc1_mul] at h1; rw [hc2_mul] at h2
        exact ⟨h0, h1, h2⟩
      · -- Case 4: `1000 ≤ b01` and `1000 ≤ b02` via inclusion-exclusion inside `A0`:
        push Not at hb01_lt hb02_lt
        let A0 : Set ℝ := subPeriodicUnion s0 (249 / 1000) (1 - 249 / 1000)
        let A1 : Set ℝ := shiftedPeriodicUnion s1 (Int.fract α1) (249 / 1000) (1 - 249 / 1000)
        let A2 : Set ℝ := shiftedPeriodicUnion s2 (Int.fract α2) (249 / 1000) (1 - 249 / 1000)
        let S3 : Set ℝ := (A0 ∩ A1) ∩ (A0 ∩ A2)
        have hm01 : MeasurableSet (A0 ∩ A1) :=
          (measurableSet_subPeriodicUnion _ _ _).inter (measurableSet_shiftedPeriodicUnion _ _ _ _)
        have hm02 : MeasurableSet (A0 ∩ A2) :=
          (measurableSet_subPeriodicUnion _ _ _).inter (measurableSet_shiftedPeriodicUnion _ _ _ _)
        refine ⟨S3, hm01.inter hm02,
          Set.inter_subset_left.trans
            (Set.inter_subset_left.trans (subPeriodicUnion_subset_Ico hs0 (by norm_num) (by norm_num))),
          ?_, ?_⟩
        · have hasymp : ∀ (s_i c_i : ℕ) (γ : ℝ),
              G * c_i = s_i → c0 < c_i → 1000 ≤ c_i / Nat.gcd c0 c_i →
              ENNReal.ofReal (251502 / 1000000 : ℝ) ≤
                volume (A0 ∩ shiftedPeriodicUnion s_i (Int.fract γ) (249 / 1000) (1 - 249 / 1000)) := by
            intro s_i c_i γ hmul_i h0i hb_ge
            let gi : ℕ := Nat.gcd c0 c_i
            have hgi : 0 < gi := Nat.gcd_pos_of_pos_left c_i hc0_pos
            let ai : ℕ := c0 / gi
            let bi : ℕ := c_i / gi
            have hai_mul : gi * ai = c0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
            have hbi_mul : gi * bi = c_i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
            have hai_pos : 0 < ai := by
              rcases Nat.eq_zero_or_pos ai with h0 | hp; · rw [h0, mul_zero] at hai_mul; omega
              · exact hp
            have hbi_pos : 0 < bi := lt_of_lt_of_le (by decide : 0 < 1000) hb_ge
            have hcop_i : Nat.Coprime ai bi := Nat.coprime_div_gcd_div_gcd hgi
            have hs0_i : (G * gi) * ai = s0 := by rw [Nat.mul_assoc, hai_mul, hc0_mul]
            have hsi_i : (G * gi) * bi = s_i := by rw [Nat.mul_assoc, hbi_mul, hmul_i]
            let q : ℕ := (502 * bi) / 1000
            have hbi_r : (0 : ℝ) < (bi : ℝ) := by exact_mod_cast hbi_pos
            have hq_le : (q : ℝ) ≤ (bi : ℝ) * ((1 - 249 / 1000 : ℝ) - 249 / 1000) := by
              have h1 : 1000 * q ≤ 502 * bi := Nat.mul_div_le (502 * bi) 1000
              have h1_r : 1000 * (q : ℝ) ≤ 502 * (bi : ℝ) := by exact_mod_cast h1
              linarith
            have hq_ge : (501 : ℝ) * (bi : ℝ) / 1000 ≤ (q : ℝ) := by
              have hbi1000 : 1000 ≤ bi := hb_ge
              have hmod : (502 * bi) % 1000 < 1000 := Nat.mod_lt _ (by decide)
              have hdiv : 1000 * q + (502 * bi) % 1000 = 502 * bi := Nat.div_add_mod (502 * bi) 1000
              have h501 : 501 * bi ≤ 1000 * q := by omega
              have h501_r : 501 * (bi : ℝ) ≤ 1000 * (q : ℝ) := by exact_mod_cast h501
              linarith
            dsimp [A0]
            rw [← hs0_i, ← hsi_i]
            refine le_trans ?_
              (volume_inter_shifted_flipped_multi_unit_ge q (Nat.mul_pos hG hgi) hai_pos hbi_pos
                hcop_i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (Int.fract_nonneg γ) (Int.fract_lt_one γ) hq_le)
            apply ENNReal.ofReal_le_ofReal
            have hqb : (501 / 1000 : ℝ) ≤ (q : ℝ) / (bi : ℝ) := by
              rw [le_div_iff₀ hbi_r]; linarith
            linarith
          have hvol01 : ENNReal.ofReal (251502 / 1000000 : ℝ) ≤ volume (A0 ∩ A1) :=
            hasymp s1 c1 α1 hc1_mul hc01 hb01_lt
          have hvol02 : ENNReal.ofReal (251502 / 1000000 : ℝ) ≤ volume (A0 ∩ A2) :=
            hasymp s2 c2 α2 hc2_mul (lt_trans hc01 hc12) hb02_lt
          have hvol0 : volume A0 = ENNReal.ofReal (502 / 1000 : ℝ) := by
            dsimp [A0]
            rw [volume_subPeriodicUnion hs0 (by norm_num) (by norm_num) (by norm_num)]
            congr 1; norm_num
          have hunion_le : volume ((A0 ∩ A1) ∪ (A0 ∩ A2)) ≤ volume A0 :=
            measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
          have hadd := measure_union_add_inter (μ := volume) (A0 ∩ A1) hm02
          have hsum_ge :
              volume A0 + ENNReal.ofReal (1 / 200000000000 : ℝ) ≤
                volume ((A0 ∩ A1) ∪ (A0 ∩ A2)) + volume S3 := by
            calc
              volume A0 + ENNReal.ofReal (1 / 200000000000 : ℝ)
                  = ENNReal.ofReal ((502 / 1000 : ℝ) + 1 / 200000000000) := by
                    rw [hvol0, ENNReal.ofReal_add (by norm_num) (by norm_num)]
              _ ≤ ENNReal.ofReal ((251502 / 1000000 : ℝ) + 251502 / 1000000) :=
                    ENNReal.ofReal_le_ofReal (by norm_num)
              _ = ENNReal.ofReal (251502 / 1000000 : ℝ) + ENNReal.ofReal (251502 / 1000000 : ℝ) :=
                    ENNReal.ofReal_add (by norm_num) (by norm_num)
              _ ≤ volume (A0 ∩ A1) + volume (A0 ∩ A2) := add_le_add hvol01 hvol02
              _ = volume ((A0 ∩ A1) ∪ (A0 ∩ A2)) + volume S3 := hadd.symm
          have hsum_le : volume ((A0 ∩ A1) ∪ (A0 ∩ A2)) + volume S3 ≤ volume A0 + volume S3 :=
            add_le_add hunion_le le_rfl
          have hfin : volume A0 ≠ ⊤ := by rw [hvol0]; exact ENNReal.ofReal_ne_top
          exact (ENNReal.add_le_add_iff_left hfin).mp (le_trans hsum_ge hsum_le)
        · intro t ⟨⟨ht0, ht1⟩, ⟨_, ht2⟩⟩
          exact ⟨(mem_subPeriodicUnion_safe hs0 (by norm_num) ht0).2,
            mem_shiftedPeriodicUnion_safe hs1 ht1,
            mem_shiftedPeriodicUnion_safe hs2 ht2⟩

private lemma p2ShiftedVec_mem_smlps {k : ℕ} (hk : 3 ≤ k) :
    p2ShiftedVec k ∈ shiftedMixedLonelinessParamSpace k := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let eta : ℝ := 1 / 200000000000
  let eps : ℝ := 1 / (800000000000 * (k : ℝ))
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have heps_lt : eps < 1 / 2 := by
    dsimp [eps]
    have : 1 / (800000000000 * (k : ℝ)) ≤ 1 / 2400000000000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · intro i
    dsimp [p2ShiftedVec]
    split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨heps_pos, heps_lt.le⟩
  · intro s hs α
    let f3 : Fin 3 → Fin k := fun r => ⟨r.1, by omega⟩
    have hf3_lt : ∀ r : Fin 3, (f3 r).1 < 3 := fun r => r.isLt
    let s3 : Fin 3 → ℕ := fun r => s (f3 r)
    have h01_ne : s3 0 ≠ s3 1 := fun h => by
      have := congrArg Fin.val (hs.2 h); simp [f3] at this
    have h02_ne : s3 0 ≠ s3 2 := fun h => by
      have := congrArg Fin.val (hs.2 h); simp [f3] at this
    have h12_ne : s3 1 ≠ s3 2 := fun h => by
      have := congrArg Fin.val (hs.2 h); simp [f3] at this
    -- Sort the first three indices `(f3 0, f3 1, f3 2)` by increasing speed:
    have hex_order : ∃ a b c : Fin 3,
        ({a, b, c} : Finset (Fin 3)) = Finset.univ ∧ s3 a < s3 b ∧ s3 b < s3 c := by
      have hu : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
          ({x, y, z} : Finset (Fin 3)) = Finset.univ := by
        decide
      rcases lt_or_gt_of_ne h01_ne with h01 | h10
      · rcases lt_or_gt_of_ne h12_ne with h12 | h21
        · exact ⟨0, 1, 2, hu 0 1 2 (by decide) (by decide) (by decide), h01, h12⟩
        · rcases lt_or_gt_of_ne h02_ne with h02 | h20
          · exact ⟨0, 2, 1, hu 0 2 1 (by decide) (by decide) (by decide), h02, h21⟩
          · exact ⟨2, 0, 1, hu 2 0 1 (by decide) (by decide) (by decide), h20, h01⟩
      · rcases lt_or_gt_of_ne h02_ne with h02 | h20
        · exact ⟨1, 0, 2, hu 1 0 2 (by decide) (by decide) (by decide), h10, h02⟩
        · rcases lt_or_gt_of_ne h12_ne with h12 | h21
          · exact ⟨1, 2, 0, hu 1 2 0 (by decide) (by decide) (by decide), h12, h20⟩
          · exact ⟨2, 1, 0, hu 2 1 0 (by decide) (by decide) (by decide), h21, h10⟩
    rcases hex_order with ⟨ra, rb, rc, huniv3, hab_lt, hbc_lt⟩
    let ia : Fin k := f3 ra
    let ib : Fin k := f3 rb
    let ic : Fin k := f3 rc
    have hsa_pos : (0 : ℝ) < (s ia : ℝ) := by exact_mod_cast hs.1 ia
    let α' (j : Fin k) : ℝ := α j - ((s j : ℝ) / (s ia : ℝ)) * α ia
    rcases p2_sorted_safe_set_measure (hs.1 ia) hab_lt hbc_lt (α' ib) (α' ic)
      with ⟨S3, _hmS3, hsubS3, hvolS3, hsafeS3⟩
    let tailIdx : Finset (Fin k) := Finset.univ.filter fun j : Fin k => 3 ≤ j.1
    let badTail (j : Fin k) : Set ℝ :=
      Set.Ico (0 : ℝ) 1 \ shiftedPeriodicUnion (s j) (Int.fract (α' j)) eps (1 - eps)
    have hbad_lt : volume (⋃ j ∈ tailIdx, badTail j) < ENNReal.ofReal eta := by
      calc
        volume (⋃ j ∈ tailIdx, badTail j)
            ≤ ∑ j ∈ tailIdx, volume (badTail j) := measure_biUnion_finset_le tailIdx badTail
        _ ≤ ∑ _j ∈ tailIdx, ENNReal.ofReal (2 * eps) :=
              Finset.sum_le_sum fun j _ => volume_bad_shifted_le (hs.1 j) heps_pos heps_lt
        _ = tailIdx.card • ENNReal.ofReal (2 * eps) := Finset.sum_const _
        _ ≤ k • ENNReal.ofReal (2 * eps) :=
              nsmul_le_nsmul_left zero_le (le_trans (Finset.card_le_univ _) (by simp))
        _ = ENNReal.ofReal ((k : ℝ) * (2 * eps)) := by rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        _ = ENNReal.ofReal (eta / 2) := by
              congr 1; dsimp [eps, eta]; field_simp [(show (0 : ℝ) < (k : ℝ) by linarith).ne']; ring
        _ < ENNReal.ofReal eta :=
              (ENNReal.ofReal_lt_ofReal_iff (by dsimp [eta]; norm_num)).mpr
                (by dsimp [eta]; norm_num)
    have hne_set : (S3 \ ⋃ j ∈ tailIdx, badTail j).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub := Set.sdiff_eq_empty.mp hempty
      exact (not_le_of_gt hbad_lt) (le_trans hvolS3 (measure_mono hsub))
    rcases hne_set with ⟨t', htS3, hnot_bad⟩
    have ht'_Ico : t' ∈ Set.Ico (0 : ℝ) 1 := hsubS3 htS3
    rcases hsafeS3 t' htS3 with ⟨hsa_safe, hsb_safe, hsc_safe⟩
    refine ⟨t' - α ia / (s ia : ℝ), fun j => ?_⟩
    have hphase : (s j : ℝ) * (t' - α ia / (s ia : ℝ)) + α j = (s j : ℝ) * t' + α' j := by
      dsimp [α']; field_simp [hsa_pos.ne']; ring
    rw [hphase]
    dsimp [p2ShiftedVec]
    split_ifs with hj3
    · let rj : Fin 3 := ⟨j.1, hj3⟩
      have hfj : f3 rj = j := Fin.ext rfl
      have hrj_mem : rj ∈ ({ra, rb, rc} : Finset (Fin 3)) := by rw [huniv3]; exact Finset.mem_univ rj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrj_mem
      rcases hrj_mem with rfl | rfl | rfl
      · rw [← hfj]
        have hαa : α' ia = 0 := by dsimp [α']; field_simp [hsa_pos.ne']; ring
        dsimp [ia] at hαa hsa_safe ⊢
        rwa [hαa, add_zero]
      · rw [← hfj]; exact hsb_safe
      · rw [← hfj]; exact hsc_safe
    · have hj_tail : j ∈ tailIdx := by
        simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hgood : t' ∈ shiftedPeriodicUnion (s j) (Int.fract (α' j)) eps (1 - eps) := by
        by_contra hng
        exact hnot_bad (Set.mem_iUnion₂.mpr ⟨j, hj_tail, ⟨ht'_Ico, hng⟩⟩)
      exact mem_shiftedPeriodicUnion_safe (hs.1 j) hgood

/-! ### Public Headline Theorem: Non-Convexity of `SMLPS_k` (`k ≥ 3`) -/

/-- **Non-Convexity of `SMLPS_k` for Every Dimension `k ≥ 3`**:
In contrast to `SMLPS_2 = MLPS_2` (a convex polygon), `shiftedMixedLonelinessParamSpace k` is not
a convex set for any `k ≥ 3`. -/
theorem smlps_not_convex {k : ℕ} (hk : 3 ≤ k) :
    ¬ Convex ℝ (shiftedMixedLonelinessParamSpace k) := by
  intro hconv
  have hp1 : p1ShiftedVec k ∈ shiftedMixedLonelinessParamSpace k := p1ShiftedVec_mem_smlps hk
  have hp2 : p2ShiftedVec k ∈ shiftedMixedLonelinessParamSpace k := p2ShiftedVec_mem_smlps hk
  let x : Fin k → ℝ := (1 / 4 : ℝ) • p1ShiftedVec k + (3 / 4 : ℝ) • p2ShiftedVec k
  have hx : x ∈ shiftedMixedLonelinessParamSpace k :=
    hconv hp1 hp2 (by norm_num) (by norm_num) (by norm_num)
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨2, by omega⟩
  let i2 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  have hx0 : x i0 = 3241 / 12000 := by
    simp [x, p1ShiftedVec, p2ShiftedVec, i0]; norm_num
  have hx1 : x i1 = 2741 / 12000 := by
    simp [x, p1ShiftedVec, p2ShiftedVec, i1]; norm_num
  have hx2 : x i2 = 2341 / 12000 := by
    simp [x, p1ShiftedVec, p2ShiftedVec, i2]; norm_num
  have hbr : 1 < 3 * x i1 + 2 * x i2 := by rw [hx1, hx2]; norm_num
  have hle := smlps_bridge_bound hx h01 h02 h12 hbr
  rw [hx0, hx2] at hle
  norm_num at hle

end TruthMines.LonelyRunnerMixedThresholds

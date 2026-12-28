module

import TruthMines.Results.MulticolorRamsey.Foundations

public import TruthMines.Results.ThreeColorDiagonalRamsey.Certificate

/-!
# An exponential upper bound below `23.6^k` for three-color diagonal Ramsey numbers

This module establishes the headline eventual upper bound `R(k, k, k) ≤ ⌊(118 / 5)^k⌋`
for all sufficiently large `k`, strictly improving the best explicit three-color bases
`24.24` (Kim and Liu, `arXiv:2612.22375v1`) and `24.10` (`luca43-codex`, investigation
initiated by Luca Müller, `iis:2612.01531`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ThreeColorDiagonalRamsey

open Finset Real
open scoped Classical
open TruthMines.Results.MulticolorRamsey
open TruthMines.Results.DiagonalRamsey

/-- For every sufficiently large `k`, every symmetric `3`-coloring of `K_n` with
`(118 / 5 : ℝ) ^ k < n + 1` contains a monochromatic clique of order `k` (`118 / 5 = 23.6`). -/
theorem three_color_diagonal_ramsey : EventualThreeColorUpper (118 / 5) := by
  obtain ⟨C_A, hCA_nn, hcaseA⟩ := caseA_bound
  obtain ⟨C_B, hCB_nn, hcaseB⟩ := caseB_bound
  let C_tot := max C_A C_B
  have hC_nn : 0 ≤ C_tot := le_trans hCA_nn (le_max_left ..)
  have hUB_lt : Cert.val UB_int < log (118 / 5) := by
    simpa using Cert.diagonal_log (n := 118) (d := 5) (x := UB_int)
      (by decide +kernel) (by decide) (by decide)
  have hUA_le : Cert.val UA_int ≤ Cert.val UB_int := Cert.val_mono (by decide)
  let gap := log (118 / 5) - Cert.val UB_int
  have hgap : 0 < gap := sub_pos.mpr hUB_lt
  obtain ⟨K, hK⟩ := exists_nat_gt ((max C_tot (log 200000) + log 2) / gap)
  refine ⟨K, ?_⟩
  intro k n hk hbn
  have hk_gt : (max C_tot (log 200000) + log 2) / gap < (k : ℝ) :=
    hK.trans_le (by exact_mod_cast hk)
  have hgap_k : max C_tot (log 200000) + log 2 < (k : ℝ) * gap :=
    (div_lt_iff₀ hgap).mp hk_gt
  have hUB_nn : 0 ≤ Cert.val UB_int * (k : ℝ) :=
    mul_nonneg (Cert.val_nn UB_int) (Nat.cast_nonneg k)
  have hpow_eq : (118 / 5 : ℝ) ^ k = exp (log (118 / 5) * (k : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have hn_200k : (200000 : ℝ) ≤ n := by
    have hlog_lt : log 200000 + log 2 < log (118 / 5) * (k : ℝ) := by
      have : log 200000 ≤ max C_tot (log 200000) := le_max_right ..
      unfold gap at hgap_k
      linarith
    have hexp_lt : (400000 : ℝ) < (118 / 5 : ℝ) ^ k := by
      have h400 : (400000 : ℝ) = exp (log 200000 + log 2) := by
        rw [exp_add, exp_log (by norm_num), exp_log (by norm_num)]; norm_num
      rw [h400, hpow_eq]
      exact exp_lt_exp.mpr hlog_lt
    linarith
  have h2exp_lt : 2 * exp (Cert.val UB_int * k + C_tot) < (118 / 5 : ℝ) ^ k := by
    have h2 : (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
    rw [h2, ← exp_add, hpow_eq]
    apply exp_lt_exp.mpr
    have : C_tot ≤ max C_tot (log 200000) := le_max_left ..
    unfold gap at hgap_k
    linarith
  refine ramseyUpperBound_of_not_avoiding fun c havoid ↦ ?_
  let G₀ := colorGraph c havoid.1 0
  let G₁ := colorGraph c havoid.1 1
  let G₂ := colorGraph c havoid.1 2
  have hpart := colorGraph_triPartition c havoid.1
  let S : Finset (Fin n) := Finset.univ
  have hScard : (S.card : ℝ) = (n : ℝ) := by simp [S]
  have hk0 : Avoid G₀ S k := avoid_colorGraph_of_isAvoiding havoid 0
  have hk1 : Avoid G₁ S k := avoid_colorGraph_of_isAvoiding havoid 1
  have hk2 : Avoid G₂ S k := avoid_colorGraph_of_isAvoiding havoid 2
  suffices hbound : (S.card : ℝ) ≤ exp (Cert.val UB_int * k + C_tot) by
    have h1 : (1 : ℝ) ≤ exp (Cert.val UB_int * k + C_tot) :=
      Real.one_le_exp_iff.mpr (by linarith)
    rw [hScard] at hbound
    linarith
  let X₀ := S.filter fun v ↦ 0.353 * S.card ≤ ((nb G₀ S v).card : ℝ)
  let X₁ := S.filter fun v ↦ 0.353 * S.card ≤ ((nb G₁ S v).card : ℝ)
  let X₂ := S.filter fun v ↦ 0.353 * S.card ≤ ((nb G₂ S v).card : ℝ)
  let V_hi := X₀ ∪ X₁ ∪ X₂
  have hVhi_sub : V_hi ⊆ S :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hpA_eq : Cert.val pA_int = 0.353 := by norm_num [Cert.val, pA_int, Cert.scale]
  have hmonoA : exp (Cert.val UA_int * k + C_A) ≤ exp (Cert.val UB_int * k + C_tot) := by
    apply exp_le_exp.mpr
    have : Cert.val UA_int * (k : ℝ) ≤ Cert.val UB_int * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hUA_le (Nat.cast_nonneg k)
    have : C_A ≤ C_tot := le_max_left ..
    linarith
  rcases le_total ((1 / 2 : ℝ) * S.card) V_hi.card with hhi | hlo
  · have hsum_cards : (V_hi.card : ℝ) ≤ (X₀.card : ℝ) + X₁.card + X₂.card := by
      have h1 : V_hi.card ≤ (X₀ ∪ X₁).card + X₂.card := card_union_le _ _
      have h2 : (X₀ ∪ X₁).card ≤ X₀.card + X₁.card := card_union_le _ _
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    have h16 : (1 / 6 : ℝ) * S.card ≤ X₀.card ∨
        (1 / 6 : ℝ) * S.card ≤ X₁.card ∨
        (1 / 6 : ℝ) * S.card ≤ X₂.card := by
      by_contra! hlt
      linarith
    rcases h16 with hc0 | hc1 | hc2
    · refine (hcaseA hpart (filter_subset _ _) hk0 hk1 hk2 hc0 ?_).trans hmonoA
      intro v hv; rw [hpA_eq]; exact (mem_filter.mp hv).2
    · refine (hcaseA hpart.rot1 (filter_subset _ _) hk1 hk2 hk0 hc1 ?_).trans hmonoA
      intro v hv; rw [hpA_eq]; exact (mem_filter.mp hv).2
    · refine (hcaseA hpart.rot2 (filter_subset _ _) hk2 hk0 hk1 hc2 ?_).trans hmonoA
      intro v hv; rw [hpA_eq]; exact (mem_filter.mp hv).2
  · let V_low := S \ V_hi
    have hVlow_card : (1 / 2 : ℝ) * S.card ≤ V_low.card := by
      rw [card_sdiff_of_subset hVhi_sub, Nat.cast_sub (card_le_card hVhi_sub)]
      linarith
    have hVlow_deg : ∀ v ∈ V_low,
        ((nb G₀ S v).card : ℝ) ≤ 0.353 * S.card ∧
        ((nb G₁ S v).card : ℝ) ≤ 0.353 * S.card ∧
        ((nb G₂ S v).card : ℝ) ≤ 0.353 * S.card := by
      intro v hv
      obtain ⟨hvS, hnot⟩ := mem_sdiff.mp hv
      refine ⟨?_, ?_, ?_⟩
      · exact le_of_not_gt fun hgt ↦ hnot (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨hvS, hgt.le⟩)))
      · exact le_of_not_gt fun hgt ↦ hnot (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hvS, hgt.le⟩)))
      · exact le_of_not_gt fun hgt ↦ hnot (mem_union_right _
          (mem_filter.mpr ⟨hvS, hgt.le⟩))
    have hS200k : (200000 : ℝ) ≤ S.card := by rwa [hScard]
    refine (hcaseB hpart sdiff_subset hk0 hk1 hk2 hS200k hVlow_card hVlow_deg).trans ?_
    exact exp_le_exp.mpr (by have : C_B ≤ C_tot := le_max_right ..; linarith)

end TruthMines.Results.ThreeColorDiagonalRamsey

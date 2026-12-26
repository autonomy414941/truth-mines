module

public import TruthMines.Results.Quantization.Optimality
public import TruthMines.Results.Quantization.Attainment

/-!
# Symmetry of every smoothed optimum, allowing collapse at high noise
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Centering and equal distances. The zero array is allowed at this stage. -/
structure Regular (c : ι → E) : Prop where
  center : ∑ i, c i = 0
  side : ∀ i j k l, i ≠ j → k ≠ l → ‖c i-c j‖ = ‖c k-c l‖

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {r : ℝ} {c : ι → E}

theorem Stable.bisector (hc : Stable r c) (i j k : ι) (hi : i ≠ k) (hj : j ≠ k) :
    ‖c i-c k‖ = ‖c j-c k‖ := by
  by_cases h : i = j
  · rw [h]
  have he : 2 * ⟪c i - c k,c i - c j⟫ = ‖c i-c j‖^2 := by
    by_contra hn
    exact (hc.rigid h).1 ⟨k, mem_rest.mpr ⟨hj.symm, hi.symm⟩, hn⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show c j-c k = (c i-c k)-(c i-c j) by abel, norm_sub_sq_real (c i - c k) (c i - c j)]
  linarith

theorem Stable.sides (hc : Stable r c) (i j k l : ι) (h : i ≠ j) (h' : k ≠ l) :
    ‖c i-c j‖ = ‖c k-c l‖ := by
  by_cases hj : k = j
  · subst k
    rw [norm_sub_rev (c j)]
    exact hc.bisector i l j h h'.symm
  rw [hc.bisector i k j h hj, norm_sub_rev (c k), norm_sub_rev (c k) (c l)]
  exact hc.bisector j l k (Ne.symm hj) h'.symm

theorem Stable.probs (hc : Stable r c) (hr : 0 < r) (hin : Function.Injective c)
    (i j : ι) : prob r c i = prob r c j := by
  by_cases h : i = j
  · rw [h]
  have hD (a : ι) : degree r c a = ((Fintype.card ι - 1 : ℕ) : ℝ) * diag r c a := by
    have H (k : ι) (hk : k ∈ others a) : edge r c a k = diag r c a := by
      have ha := (mem_others.mp hk).symm
      exact ((hc.rigid ha).2 (hin.ne ha)).symm
    rw [degree, sum_congr rfl H, sum_const, nsmul_eq_mul, others, card_erase_of_mem
      (mem_univ a), card_univ]
  have he : diag r c i = diag r c j := by
    rw [(hc.rigid h).2 (hin.ne h), (hc.rigid (Ne.symm h)).2 (hin.ne (Ne.symm h)), edge_symm]
  have hd : degree r c i = degree r c j := by rw [hD, hD j, he]
  unfold diag at he
  exact mul_left_cancel₀ hr.ne' (by linarith)

theorem Best.regular [Nonempty ι] (hc : Best r c) (hr : 0 < r)
    (hd : Fintype.card ι < Module.finrank ℝ E) : Regular c := by
  have H := hc.stable hd
  refine ⟨?_, H.sides⟩
  obtain ⟨k⟩ := ‹Nonempty ι›
  have hw := hc.weighted_center hr
  by_cases hin : Function.Injective c
  · have hh (i : ι) : prob r c i = prob r c k := H.probs hr hin i k
    have hz : prob r c k • ∑ i, c i = 0 := by
      rw [smul_sum]
      exact (sum_congr rfl fun i _ => congrArg (fun a : ℝ => a • c i) (hh i).symm).trans hw
    exact (smul_eq_zero.mp hz).resolve_left (prob_pos ..).ne'
  · rw [Function.Injective] at hin
    push Not at hin
    obtain ⟨i, j, he, hij⟩ := hin
    have ha (l : ι) : c l = c k := by
      by_cases hl : l = k
      · rw [hl]
      have h := H.sides l k i j hl hij
      rw [he, sub_self, norm_zero] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp h)
    have hz : (∑ l, prob r c l) • c k = 0 := by
      rw [sum_smul]
      exact (sum_congr rfl fun l _ => congrArg (fun a => prob r c l • a) (ha l).symm).trans hw
    have hp : 0 < ∑ l, prob r c l := sum_pos (fun _ _ => prob_pos ..) Finset.univ_nonempty
    have h0 := (smul_eq_zero.mp hz).resolve_left hp.ne'
    exact sum_eq_zero fun l _ => (ha l).trans h0

end TruthMines.Results.Quantization

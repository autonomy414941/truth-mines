module

public import TruthMines.Results.RandomTranslateCoverage.Labels
public import TruthMines.Results.RandomTranslateCoverage.Candidates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specifying a shift set at successive scales

For each scale there exists a small sample S for which S together with the
list computed from S contains the whole shift set B. This suffices to encode
the next sample, even if the two samples are not nested.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P : Finset (ZMod N)) (net : Finset ℂ)
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Fintype α] [Nonempty α] in
private lemma test_changes (B : Finset (ZMod N)) (b : ZMod N) (A : Finset α)
    {k J c : ℝ} (hk : 0 < k) (hJ : 0 ≤ J)
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hd : DifferenceBound P J)
    (hc : 0 < c) (hs : (2 * J + P.card * (2 * (P.card : ℝ) / N)) / k ≤ c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (i : Fin B.card) (x y : Fin B.card → α)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    ‖discrepancy W P (selected B A x) b k z - discrepancy W P (selected B A y) b k z‖ ≤ c := by
  rcases selected_change B A x y i hxy with h | h | h
  · rw [h, sub_self, norm_zero]
    exact hc.le
  · rw [h]
    exact (discrepancy_insert W P _ b hW hk hJ hd hz _).trans hs
  · rw [h, norm_sub_rev]
    exact (discrepancy_insert W P _ b hW hk hJ hd hz _).trans hs

/-- At one scale a short sample lists all remaining shifts. The concentration
cost only pays for one test per shift. The net is used after sampling. -/
theorem exists_encoding_sample (A : Finset α) {k L J T c t r d : ℝ}
    (hk : 0 < k) (hP : P.card ≤ k) (hL : 1 ≤ L) (hJ : 0 ≤ J)
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hd : DifferenceBound P J)
    (hT : 0 < T) (hc : 0 < c) (hs : (2 * J + P.card * (2 * (P.card : ℝ) / N)) / k ≤ c)
    (ha : A.card / (Fintype.card α : ℝ) = t) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hr : 0 < r) (hr' : r / 2 ≤ 2 * T * c) (hsig : 4 * r ≤ (1 / (2 * L)) ^ (1 / t))
    (htail : 4 * T * exp (-(r ^ 2) / (16 * T * c ^ 2)) < 1 / 2)
    (hnet : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w ∈ net, ‖w‖ ≤ 1 ∧ ‖z - w‖ ≤ d)
    (hd' : 0 ≤ d) (hmesh : (T * J + P.card * (T * P.card / N)) / k * d ≤ r)
    (B : Finset (ZMod N)) (hBT : B.card ≤ T) (hB : PrivateSurplus W P B (k / L)) :
    ∃ S ⊆ B, (S.card : ℝ) ≤ 2 * t * T ∧ B ⊆ S ∪ candidates W P S net k (2 * r) := by
  classical
  let Ω := (univ : Finset (Fin B.card → α))
  let D (b : ZMod N) := Ω.filter fun x =>
    b ∉ selected B A x ∪ candidates W P (selected B A x) net k (2 * r)
  have hcΩ : (Ω.card : ℝ) = (Fintype.card α : ℝ) ^ B.card := by simp [Ω]
  let p := exp (-(r ^ 2) / (16 * T * c ^ 2))
  have hD (b : ZMod N) (hb : b ∈ B) : ((D b).card : ℝ) ≤ 4 * (Ω.card * p) := by
    obtain ⟨z, hz, h⟩ :=
      witness_before_sampling W P net hk hP hL hJ hW hd ht ht' hsig hnet hB hb
    rw [hcΩ]
    let f (S : Finset (ZMod N)) := discrepancy W P S b k z
    apply complex_diff_tail (fun x => f (selected B A x))
      (test_changes W P B b A hk hJ hW hd hc hs hz) hc hT hBT hr.le hr'
    intro x hx
    rw [selected_expect B A f, ha]
    have hm : ((selected B A x).card : ℝ) ≤ T :=
      (Nat.cast_le.mpr (card_le_card (selected_subset _ _ _))).trans hBT
    have hu := not_or.mp (mt mem_union.mpr (mem_filter.mp hx).2)
    apply le_of_not_gt
    intro hlt
    apply hu.2
    exact h _ hu.1 (le_trans (by gcongr) hmesh) hlt.le
  have hsmall : ((B.biUnion D).card : ℝ) < Ω.card / 2 := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    apply lt_of_le_of_lt (sum_le_sum hD)
    rw [sum_const, nsmul_eq_mul]
    have hΩ : 0 < (Ω.card : ℝ) := by rw [hcΩ]; positivity
    have hp : 0 < p := exp_pos _
    have hl := mul_le_mul_of_nonneg_right hBT (show 0 ≤ 4 * (Ω.card * p) by positivity)
    apply lt_of_le_of_lt hl
    change 4 * T * p < 1 / 2 at htail
    linarith only [mul_lt_mul_of_pos_right htail hΩ]
  let U := Ω.filter fun x => 2 * t * T < (selected B A x).card
  have hu : (U.card : ℝ) ≤ Ω.card / 2 := by
    rw [hcΩ]
    exact oversized_count B A hBT hT ht ha
  have htΩ : (U ∪ B.biUnion D).card < Ω.card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith
  obtain ⟨x, hx, hg⟩ := exists_mem_notMem_of_card_lt_card htΩ
  obtain ⟨hx₁, hx₂⟩ := not_or.mp (mt mem_union.mpr hg)
  refine ⟨selected B A x, selected_subset _ _ _, le_of_not_gt
    (fun h => hx₁ (mem_filter.mpr ⟨hx, h⟩)), ?_⟩
  intro b hb
  by_contra h
  exact hx₂ (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hx, h⟩⟩)

end TruthMines.Results.RandomTranslateCoverage

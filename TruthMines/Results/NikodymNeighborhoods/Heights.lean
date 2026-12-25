module

public import TruthMines.Results.NikodymNeighborhoods.Slack

/-!
# Refining dyadic partitions with a summable sequence of widths
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

variable {w u : ℕ → ℝ} (hp : ∀ i, 0 < w i) (hu : ∀ i, 1 ≤ u i)
  (hs : Summable (fun i => u i * w i))

private lemma round_down {b : ℝ} (h : 0 < b) :
    ∃ j : ℕ, dyad j ≤ b ∧ (b ≤ 1 → b ≤ 2*dyad j) := by
  have H := ((tendsto_nhdsWithin_iff.mp dyad_tendsto).1.eventually_le_const h).exists
  refine ⟨_,Nat.find_spec H,?_⟩
  intro hb
  by_cases h0 : Nat.find H = 0
  · rw [h0,dyad_zero]; linarith
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hu : b < dyad j := lt_of_not_ge (Nat.find_min H (m := j) (by omega))
  rw [hj, dyad_succ]
  linarith

include hu hp hs in
private lemma round_widths : ∃ a : ℕ → ℕ, Summable (fun k => u k * dyad (a k)) ∧
    Tendsto (fun k => w k / dyad (a k)) atTop (𝓝 0) := by
  have hu' (k : ℕ) := zero_lt_one.trans_le (hu k)
  obtain ⟨b,hb,hbs,h0⟩ := slack (fun i => mul_pos (hu' i) (hp i)) hs
  choose a ha he using fun k => round_down (div_pos (hb k) (hu' k))
  refine ⟨a,hbs.of_nonneg_of_le (fun i => (mul_pos (hu' i) (dyad_pos (a i))).le) ?_,?_⟩
  · intro i
    rw [mul_comm]
    exact (le_div_iff₀ (hu' i)).mp (ha i)
  have ht : Tendsto (fun k => 2 * (u k * w k / b k)) atTop (𝓝 0) := by
    simpa using h0.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun i => div_nonneg (hp i).le (dyad_pos _).le
  filter_upwards [hbs.tendsto_atTop_zero.eventually_le_const one_pos] with i hi
  rw [← mul_div_assoc,div_le_div_iff₀ (dyad_pos _) (hb i)]
  have he' := (div_le_iff₀ (hu' i)).mp (he i ((div_le_iff₀ (hu' i)).mpr
    (by simpa using hi.trans (hu i))))
  linarith only [mul_le_mul_of_nonneg_left he' (hp i).le]

include hp hu hs in
theorem widths (hw : Antitone w) : ∃ a : ℕ → ℕ, Monotone a ∧
    Summable (fun k => u k * dyad (a k)) ∧
    Tendsto (fun k => w k / dyad (a k)) atTop (𝓝 0) := by
  obtain ⟨b,hb,ht⟩ := round_widths hp hu hs
  have hu' (k : ℕ) := zero_lt_one.trans_le (hu k)
  have hw' : Summable w := hs.of_nonneg_of_le (fun k => (hp k).le)
    (fun k => le_mul_of_one_le_left (hp k).le (hu k))
  let a := fun k => (Finset.range (k+1)).sup b
  refine ⟨a,fun i j h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h)), ?_, ?_⟩
  · exact hb.of_nonneg_of_le (fun i => (mul_pos (hu' i) (dyad_pos _)).le)
      (fun k => mul_le_mul_of_nonneg_left (dyad_strict.antitone
        (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k)))) (hu' k).le)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const he)
  have h0 : Tendsto (fun k => w k / dyad (a N)) atTop (𝓝 0) := by
    simpa using hw'.tendsto_atTop_zero.div_const (dyad (a N))
  filter_upwards [h0.eventually_lt_const he] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (hp _) (dyad_pos _))]
  obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup (Finset.range (k+1))
    ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ b
  rw [show a k = b i from heq]
  by_cases h : N ≤ i
  · exact (div_le_div_of_nonneg_right (hw (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (dyad_pos _).le).trans_lt (hN i h)
  have ha : b i ≤ a N := Finset.le_sup (Finset.mem_range.mpr (by omega))
  exact (div_le_div_of_nonneg_left (hp _).le (dyad_pos _) (dyad_strict.antitone ha)).trans_lt hk

end TruthMines.Results.NikodymNeighborhoods.Uniform

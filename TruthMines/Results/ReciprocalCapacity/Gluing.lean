module

public import TruthMines.Results.ReciprocalCapacity.Entropy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Gluing compact pieces at the scales supplied by their masses
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {ι : Type*} [Countable ι] {d : ℕ}

lemma choose_depths (hd : 0 < d) {m : ι → ℝ≥0∞}
    (hm : (∑' i, m i) < ∞) (he : (∑' i, entropyTerm (m i)) < ∞) :
    ∃ n : ι → ℕ, (∑' i, ENNReal.ofReal (radius (n i)) ^ d) < ∞ ∧
      (∑' i, (n i : ℝ≥0∞) * m i) < ∞ := by
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ι
  choose n hn hn' using fun i => depth_of_mass ((ENNReal.le_tsum (f := m) i).trans_lt hm) (hδ i)
  refine ⟨n, ?_, ?_⟩
  · have hb i : ENNReal.ofReal (radius (n i)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (radius_le_one _)
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun i =>
      (pow_le_of_le_one zero_le (hb i) hd.ne').trans (hn i)))
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hm, hδ'.trans ENNReal.one_lt_top⟩
  · apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hn')
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_lt_top.mpr ⟨hm, ENNReal.mul_lt_top ENNReal.ofReal_lt_top he⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ σ : Measure X}
    {K : ι → Set X} {n : ι → ℕ}

lemma cost_of_pieces (hf : μ (⋃ i, K i)ᶜ = 0) (n : ι → ℕ) :
    cost μ (⋃ i, thickening (radius (n i)) (K i))ᶜ ≤
      ∑' i, (n i : ℝ≥0∞) * μ (K i) := by
  let L (j : ℕ) (i : ι) := if j < n i then K i else ∅
  have he (i : ι) : (∑' j, μ (L j i)) = (n i : ℝ≥0∞) * μ (K i) := by
    rw [tsum_eq_sum (s := Finset.range (n i)) (by
      intro j hj; simp [L, Finset.mem_range.mpr.mt hj])]
    calc
      _ = ∑ _j ∈ Finset.range (n i), μ (K i) := Finset.sum_congr rfl fun j hj => by
        simp [L, Finset.mem_range.mp hj]
      _ = _ := by simp
  simp_rw [← he]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hi : thickening (radius j) (⋃ i, thickening (radius (n i)) (K i))ᶜ ⊆
      (⋃ i, K i)ᶜ ∪ ⋃ i, L j i := by
    intro x hx
    by_cases h : x ∈ ⋃ i, K i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have hl : j < n i := by
        by_contra! hle
        obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
        refine hy (mem_iUnion.mpr ⟨i, mem_thickening_iff.mpr ⟨x,hi,?_⟩⟩)
        rw [dist_comm]; exact hxy.trans_le (radius_anti hle)
      exact Or.inr (mem_iUnion.mpr ⟨i, by simpa [L,hl] using hi⟩)
    · exact Or.inl h
  apply (measure_mono hi).trans
  apply (measure_union_le _ _).trans
  rw [hf, zero_add]
  exact measure_iUnion_le _

/-- A compact piece with a collar fits inside a ball of radius the
diameter plus the collar width. -/
lemma collar_volume {A : ℝ≥0∞}
    (hv : ∀ x : X, ∀ b : ℝ, 0 < b → σ (ball x b) ≤ A * ENNReal.ofReal b ^ d)
    {s : Set X} (hs : IsCompact s) {b : ℝ} (hb : 0 < b) :
    σ (thickening b s) ≤ A * 2 ^ d * (ediam s ^ d + ENNReal.ofReal b ^ d) := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [thickening_empty, measure_empty]; exact zero_le
  have hi : thickening b s ⊆ ball x (diam s + b) := by
    intro y hy
    obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp hy
    rw [mem_ball]
    linarith [dist_triangle y z x, dist_le_diam_of_mem hs.isBounded hz hx]
  apply (measure_mono hi).trans
  apply (hv _ _ (by positivity)).trans
  rw [mul_assoc, ENNReal.ofReal_add diam_nonneg hb.le, diam,
    ENNReal.ofReal_toReal hs.isBounded.ediam_ne_top]
  apply mul_le_mul_right
  rcases le_total (ediam s) (ENNReal.ofReal b) with h|h
  · apply (pow_le_pow_left₀ zero_le (add_le_add_left h _) d).trans
    rw [← two_mul, mul_pow]
    exact mul_le_mul_right le_add_self _
  · apply (pow_le_pow_left₀ zero_le (add_le_add_right h _) d).trans
    rw [← two_mul, mul_pow]
    exact mul_le_mul_right le_self_add _

end TruthMines.ReciprocalCapacity

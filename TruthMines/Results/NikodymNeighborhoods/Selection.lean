module

public import TruthMines.Results.NikodymNeighborhoods.Stretch

/-!
# Choosing the nested schedule from two numerical bounds

The reciprocal of w measures the allowed cost in each block. The
reciprocal of u measures how close to each base point we must reach.
Summability of the products lets us reserve slack for both.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

theorem schedule {w u : ℕ → ℝ} (hp : ∀ i, 0 < w i) (hu : ∀ i, 1 ≤ u i)
    (hs : Summable (fun k => u k * w k)) (hw : Antitone w)
    (hsmall : Tendsto (fun k => u k / size k) atTop (𝓝 0)) :
    ∃ s : Schedule, Tendsto (fun k => u k / s.v k) atTop (𝓝 0) ∧
      Tendsto (fun k => (s.count k:ℝ) * w k) atTop (𝓝 0) := by
  obtain ⟨a,ha,hs',ht⟩ := widths hp hu hs hw
  obtain ⟨v,hv,hv',hsum,hsmall⟩ := stretch hu (fun k => dyad_pos (a k)) hs' hsmall
  let C := ∑' k, v k * dyad (a k)
  have h0 : Tendsto (fun k => C * dyad k) atTop (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_iff.mp dyad_tendsto).1.const_mul C)
  obtain ⟨L,hL⟩ := (h0.eventually_le_const (show (0:ℝ) < 1/20 by norm_num)).exists
  have hbudget (k : ℕ) : (∑ i ∈ Finset.range k, v i * dyad (a i+L)) ≤ 1/20 := by
    simp_rw [dyad_add,← mul_assoc,← Finset.sum_mul]
    apply le_trans _ hL
    exact mul_le_mul_of_nonneg_right (hsum.sum_le_tsum (Finset.range k)
      (fun i _ => mul_nonneg (zero_le_one.trans (hv i).1) (dyad_pos _).le)) (dyad_pos L).le
  let s : Schedule := ⟨fun i => a i + L, fun _ _ h => Nat.add_le_add_right (ha h) L,
    v, hv, hv', hbudget⟩
  refine ⟨s,hsmall,?_⟩
  have h (k : ℕ) : (s.count k:ℝ) * w k = (w k / dyad (a k)) * 2^L := by
    simp only [s,Schedule.count,dyad,div_inv_eq_mul,pow_add]
    push_cast
    ring
  simp_rw [h]
  simpa using ht.mul_const ((2:ℝ)^L)

end TruthMines.Results.NikodymNeighborhoods.Uniform

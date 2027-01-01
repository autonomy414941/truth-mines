module

public import TruthMines.Results.EvenSlicing.Partition

/-!
# Separation of the transition regions of smoothed gap cuts
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_step)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

lemma add_dist {d : ℕ} (x z : Space d) : dist x (x+z) = ‖z‖ := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left]

open TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual

namespace Averages

open Slice

variable {d m : ℕ} {P : Gauge} (A : Averages d) (E : Envelope d m P)

lemma gate_bounds (N i : ℕ) {s : ℝ} (hs : 0 < s) (x : Space d) :
    A.smooth s (gate E N i) x ∈ Icc (0:ℝ) 1 := by
  apply A.smooth_mem hs
  intro z _
  unfold gate
  split
  · exact E.cut_bounds _ _
  · exact ⟨zero_le_one, le_rfl⟩

lemma quiet {N i : ℕ} (hi : i ≤ N) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    {x y : Space d} (h : E.gap y ≤ P.cost (2*R))
    (hxy : 16*(R+(dist y x+s)) ≤ 256 * scale i) :
    A.smooth s (gate E N i) x = 0 := by
  have e := A.smooth_mem hs (a := 0) (b := 0) (x := x) (f := gate E N i) fun z hz => by
    have h1 := E.gap_transfer hR h
      (show dist y (x+z) ≤ dist y x + s from
        (dist_triangle ..).trans (add_le_add le_rfl ((add_dist x z).trans_le hz)))
    rw [gate, ite_eq_left hi, Icc_self, mem_singleton_iff]
    exact E.cut_zero (mul_pos (by norm_num) (scale_pos _))
      (h1.trans (P.mono (by positivity) hxy))
  exact e.2.antisymm e.1

lemma small_witness {N i : ℕ} {s : ℝ} (hs : 0 < s) {x : Space d}
    (hne : A.smooth s (gate E N i) x ≠ 1) :
    ∃ y, dist x y ≤ s ∧ E.gap y ≤ P.cost (2*(256 * scale i)) := by
  by_contra! h
  have e := A.smooth_mem hs (a := 1) (b := 1) (x := x) (f := gate E N i) fun z hz => by
    rw [Icc_self, mem_singleton_iff, gate]
    split
    · exact E.cut_one (mul_pos (by norm_num) (scale_pos _))
        (h _ ((add_dist x z).trans_le hz)).le
    · rfl
  exact hne (e.2.antisymm e.1)

lemma separated {N i k : ℕ} (hi : i ≤ N) (hik : i < k)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ scale i) (ht' : t ≤ scale i)
    {x y : Space d} (hxy : dist x y ≤ 4 * scale i)
    (hy : A.smooth t (gate E N k) y ≠ 1) : A.smooth s (gate E N i) x = 0 := by
  obtain ⟨z,hz,h⟩ := A.small_witness E ht hy
  have a : 256 * scale k ≤ scale i := by
    linarith [scale_anti (show i+1 ≤ k by omega), scale_step i]
  apply A.quiet E hi hs (mul_nonneg (by norm_num) (scale_pos _).le) h
  linarith [dist_triangle_right z x y, dist_comm z y, scale_pos i]

lemma weight_cases {N i : ℕ} (hi : i ≤ N) (x : Space d) :
    A.smooth (scale i) (gate E N i) x = 0 ∨
    A.smooth (scale (i+2)) (gate E N (i+1)) x = 1 := by
  by_cases h : A.smooth (scale (i+2)) (gate E N (i+1)) x = 1
  · exact .inr h
  exact .inl (A.separated E hi (by omega : i < i+1) (scale_pos _) (scale_pos _)
    le_rfl (scale_anti (by omega)) (by rw [dist_self]; linarith [scale_pos i]) h)

theorem weight_bounds {N i : ℕ} (hi : i ≤ N) (x : Space d) :
    A.weight E N i x ∈ Icc (0:ℝ) 1 := by
  have a := A.gate_bounds E N i (scale_pos i) x
  have b := A.gate_bounds E N (i+1) (scale_pos (i+2)) x
  rw [weight, ContinuousMap.sub_apply, mem_Icc]
  rcases A.weight_cases E hi x with e|e <;> constructor <;> linarith [a.1,a.2,b.1,b.2]

lemma weight_witness {N i : ℕ} (hi : i ≤ N) {x : Space d} (h : A.weight E N i x ≠ 0) :
    A.smooth (scale (i+2)) (gate E N (i+1)) x ≠ 0 ∧
    A.smooth (scale i) (gate E N i) x ≠ 1 := by
  rw [weight, ContinuousMap.sub_apply, sub_ne_zero] at h
  rcases A.weight_cases E hi x with e|e <;> rw [e] at h ⊢
  · exact ⟨h, zero_ne_one⟩
  · exact ⟨one_ne_zero,h.symm⟩

lemma large_gap {N i : ℕ} (hi : i < N) {x : Space d} (h : A.weight E N i x ≠ 0) :
    P.cost (8*scale (i+1)) ≤ E.gap x := by
  by_contra! hc
  apply (A.weight_witness E hi.le h).1
  rw [show 8 * scale (i+1) = 2 * (4 * scale (i+1)) by ring] at hc
  apply A.quiet E hi (scale_pos _) (mul_nonneg (by norm_num) (scale_pos _).le) hc.le
  rw [dist_self]
  linarith [scale_anti (by omega : i+1 ≤ i+2),scale_pos (i+1)]

end Averages

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

lemma gate_bounds (N i : ℕ) {s : ℝ} (hs : 0 < s) (x : Space d) :
    A.smooth s (gate E N i) x ∈ Icc (0:ℝ) 1 :=
  A.averages.gate_bounds E N i hs x

lemma quiet {N i : ℕ} (hi : i ≤ N) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    {x y : Space d} (h : E.gap y ≤ (2*R)^(2*j+1))
    (hxy : 16*(R+(dist y x+s)) ≤ 256 * scale i) :
    A.smooth s (gate E N i) x = 0 :=
  A.averages.quiet E hi hs hR h hxy

lemma small_witness {N i : ℕ} {s : ℝ} (hs : 0 < s) {x : Space d}
    (hne : A.smooth s (gate E N i) x ≠ 1) :
    ∃ y, dist x y ≤ s ∧ E.gap y ≤ (2*(256 * scale i))^(2*j+1) :=
  A.averages.small_witness E hs hne

lemma separated {N i k : ℕ} (hi : i ≤ N) (hik : i < k)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ scale i) (ht' : t ≤ scale i)
    {x y : Space d} (hxy : dist x y ≤ 4 * scale i)
    (hy : A.smooth t (gate E N k) y ≠ 1) : A.smooth s (gate E N i) x = 0 :=
  A.averages.separated E hi hik hs ht hs' ht' hxy hy

lemma weight_cases {N i : ℕ} (hi : i ≤ N) (x : Space d) :
    A.smooth (scale i) (gate E N i) x = 0 ∨
    A.smooth (scale (i+2)) (gate E N (i+1)) x = 1 :=
  A.averages.weight_cases E hi x

theorem weight_bounds {N i : ℕ} (hi : i ≤ N) (x : Space d) :
    A.weight E N i x ∈ Icc (0:ℝ) 1 :=
  A.averages.weight_bounds E hi x

lemma weight_witness {N i : ℕ} (hi : i ≤ N) {x : Space d} (h : A.weight E N i x ≠ 0) :
    A.smooth (scale (i+2)) (gate E N (i+1)) x ≠ 0 ∧
    A.smooth (scale i) (gate E N i) x ≠ 1 :=
  A.averages.weight_witness E hi h

end Slice

end TruthMines.EvenSlicing

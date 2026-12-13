module

public import TruthMines.EvenSlicing.Support

/-!
# At most two scales enter any local difference
-/

@[expose] public section

open Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open Finset

open TruthMines.Core.OrthogonalHaar

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

def Near (N i : ℕ) (x : Space d) :=
  ∃ w, dist x w ≤ 2 * scale (i+1) ∧ A.weight E N i w ≠ 0

lemma near_order {N i k : ℕ} (hi : i ≤ N) (hk : k ≤ N)
    {x : Space d} (a : A.Near E N i x) (b : A.Near E N k x) : k ≤ i+1 := by
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := a
  obtain ⟨z,hz,hz'⟩ := b
  have t := (A.weight_witness E hk hz').2
  have s := (A.weight_witness E hi hy').1
  apply s
  apply A.separated E (by omega : i+1 ≤ N) h (scale_pos _) (scale_pos _)
    (scale_anti (by omega)) (scale_anti (by omega)) _ t
  linarith [scale_anti (by omega : i+1 ≤ k+1), dist_triangle_left y z x]

open scoped Classical in
def relevant (N : ℕ) (x : Space d) :=
  (range (N+1)).filter (fun i => A.Near E N i x)

lemma mem_relevant {N i : ℕ} {x : Space d} :
    i ∈ A.relevant E N x ↔ i ≤ N ∧ A.Near E N i x := by
  simp only [relevant, mem_filter, mem_range, Nat.lt_succ_iff]

theorem overlap (N : ℕ) (x : Space d) : (A.relevant E N x).card ≤ 2 := by
  classical
  by_cases h : (A.relevant E N x).Nonempty
  · let i := (A.relevant E N x).min' h
    obtain ⟨hi,ha⟩ := (A.mem_relevant E).mp ((A.relevant E N x).min'_mem h)
    have hsub : A.relevant E N x ⊆ ({i,i+1} : Finset ℕ) := by
      intro k hk
      obtain ⟨hk',hb⟩ := (A.mem_relevant E).mp hk
      have l : i ≤ k := min'_le _ _ hk
      have u : k ≤ i+1 := A.near_order E hi hk' ha hb
      simp only [mem_insert, mem_singleton]
      omega
    exact (card_le_card hsub).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    norm_num

def factorLength : ℝ := 1000000

lemma factorLength_ge : 2 ≤ factorLength := by unfold factorLength; norm_num

lemma near_gap {N i : ℕ} (hi : i ≤ N) {x : Space d} (a : A.Near E N i x) :
    E.gap x ≤ (2*(factorLength * scale (i+1)))^(2*j+1) := by
  obtain ⟨w,hw,hw'⟩ := a
  obtain ⟨z,hz,h⟩ := A.small_witness E (scale_pos i) (A.weight_witness E hi hw').2
  have hdist : dist z x ≤ scale i + 2 * scale (i+1) := by
    linarith [dist_triangle_left z x w,dist_comm w x]
  refine (E.gap_transfer (mul_nonneg (by norm_num) (scale_pos _).le) h hdist).trans ?_
  have hi := scale_pos i
  have hi' := scale_pos (i+1)
  exact pow_le_pow_left₀ (by positivity)
    (by unfold factorLength; linarith [scale_step i]) _

lemma large_gap {N i : ℕ} (hi : i < N) {x : Space d} (h : A.weight E N i x ≠ 0) :
    (8*scale (i+1))^(2*j+1) ≤ E.gap x := by
  by_contra! hc
  apply (A.weight_witness E hi.le h).1
  rw [show 8 * scale (i+1) = 2 * (4 * scale (i+1)) by ring] at hc
  apply A.quiet E hi (scale_pos _) (mul_nonneg (by norm_num) (scale_pos _).le) hc.le
  rw [dist_self]
  linarith [scale_anti (by omega : i+1 ≤ i+2),scale_pos (i+1)]

end Slice

end TruthMines.EvenSlicing

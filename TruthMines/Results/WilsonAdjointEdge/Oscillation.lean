module
public import TruthMines.Results.WilsonAdjointEdge.GridBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finite overlap and oscillation inside lattice cells. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

theorem corners_card (z : Grid) : (corners z).card = 16 := by
  rw [corners, Fintype.card_piFinset]
  simp

theorem corner_diff {y z : Grid} :
    y ∈ corners z ↔ y - z ∈ corners 0 := by
  simp only [mem_corners, Pi.sub_apply, Pi.zero_apply, sub_eq_iff_eq_add, zero_add, add_zero, add_comm]

theorem corner_add {z y : Grid} (hy : y ∈ corners 0) : z + y ∈ corners z := by
  rw [corner_diff, add_sub_cancel_left]
  exact hy

theorem sum_shift_le {s : Finset Grid} {e : Grid → ℝ} (hn : ∀ z, 0 ≤ e z)
    (he : Outside s e) (t : Finset Grid) (w : Grid) :
    (∑ z ∈ t, e (z+w)) ≤ ∑ z ∈ s, e z := by
  let u := t.image (· + w)
  have hu : (∑ z ∈ t, e (z+w)) = ∑ z ∈ u, e z := by
    rw [show u = t.image (· + w) from rfl, Finset.sum_image]
    exact fun _ _ _ _ h => add_right_cancel h
  rw [hu]
  have hv : ∑ z ∈ u ∩ s, e z = ∑ z ∈ u, e z := by
    apply Finset.sum_subset Finset.inter_subset_left
    exact fun z hz h => he z fun hs => h (Finset.mem_inter.mpr ⟨hz,hs⟩)
  rw [← hv]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun z _ _ => hn _

theorem shift_diff_le {s : Finset Grid} {g : Grid → ℝ} (hg : Outside s g)
    (t : Finset Grid) (w : Grid) (i : Fin 4) :
    (∑ z ∈ t, (g (z+w+step i) - g (z+w))^2) ≤
      ∑ z ∈ edges s i, (g (z+step i) - g z)^2 := by
  refine sum_shift_le (e := fun z => (g (z+step i)-g z)^2) (fun _ => sq_nonneg _) ?_ t w
  intro z hz
  rw [edges_mem, not_or] at hz
  simp [hg z hz.1, hg _ hz.2]

def localSq (g : Grid → ℝ) (z : Grid) :=
  ∑ w ∈ corners 0, ∑ i, (g (z+w+step i) - g (z+w))^2

theorem localSq_nn (g : Grid → ℝ) (z : Grid) : 0 ≤ localSq g z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem localSq_le {s : Finset Grid} {g : Grid → ℝ} (hg : Outside s g)
    (t : Finset Grid) : (∑ z ∈ t, localSq g z) ≤ 16 * free s g := by
  unfold localSq
  rw [Finset.sum_comm]
  have hh (w : Grid) : (∑ z ∈ t, ∑ i, (g (z+w+step i) - g (z+w))^2) ≤ free s g := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => shift_diff_le hg t w i
  exact (Finset.sum_le_sum (s := corners 0) fun w _ => hh w).trans (by
    simp [corners_card])

def patch (z y : Grid) (t : Finset (Fin 4)) : Grid :=
  fun i => if i ∈ t then y i else z i

theorem patch_mem {z y : Grid} (h : y ∈ corners z) (t : Finset (Fin 4)) :
    patch z y t ∈ corners z := by
  refine mem_corners.mpr fun i => ?_
  unfold patch
  split
  · exact mem_corners.mp h i
  · exact Or.inl rfl

theorem patch_step {z y : Grid} (h : y ∈ corners z) {i : Fin 4} {t : Finset (Fin 4)}
    (hi : i ∉ t) :
    patch z y (insert i t) = patch z y t ∨
    patch z y (insert i t) = patch z y t + step i := by
  rcases mem_corners.mp h i with h|h
  · left
    ext j
    by_cases hj : j = i
    · subst j; simp [patch, hi, h]
    · simp [patch, hj]
  · right
    ext j
    by_cases hj : j = i
    · subst j; simp [patch, hi, h, step]
    · simp [patch, hj, step]

theorem corner_bound {z y : Grid} (h : y ∈ corners z)
    (g : Grid → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ w ∈ corners z, ∀ i, |g (w+step i) - g w| ≤ r) :
    |g y - g z| ≤ 4*r := by
  have ht (t : Finset (Fin 4)) : |g (patch z y t) - g z| ≤ t.card * r := by
    induction t using Finset.induction_on with
    | empty =>
      simp [show patch z y ∅ = z by ext; simp [patch]]
    | @insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have hi' : |g (patch z y (insert i t)) - g (patch z y t)| ≤ r := by
        rcases patch_step h hi with he|he
        · simpa [he] using hr
        · rw [he]; exact hstep _ (patch_mem h t) _
      exact (abs_sub_le _ _ _).trans ((add_le_add hi' ih).trans (by linarith))
  simpa [show patch z y Finset.univ = y by ext; simp [patch]] using ht Finset.univ

theorem osc {z y : Grid} (h : y ∈ corners z) (g : Grid → ℝ) :
    |g y - g z| ≤ 4 * Real.sqrt (localSq g z) := by
  apply corner_bound h g (Real.sqrt_nonneg _)
  intro w hw i
  have hw' := corner_diff.mp hw
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have ha : ∀ b : Grid, 0 ≤ ∑ j, (g (z+b+step j) - g (z+b))^2 :=
    fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (Finset.single_le_sum (fun b _ => ha b) hw')
  rw [add_sub_cancel]
  exact Finset.single_le_sum (f := fun j => (g (w+step j)-g w)^2) (fun _ _ =>
    sq_nonneg _) (Finset.mem_univ i)

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge

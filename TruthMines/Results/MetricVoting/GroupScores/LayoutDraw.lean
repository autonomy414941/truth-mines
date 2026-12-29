module

public import TruthMines.Results.MetricVoting.GroupScores.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneously rounding the distinguished groups

Reflect all nodes of the suffix about the end of the leader's residual
interval. The sum of the new sizes becomes a *single* difference of two
rounded nodes. This ensures the upper bound one even for a full partition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores.Layout

open Finset
open scoped Classical

variable {ι : Type} {I : Finset ι} {key : ι → ℕ} {a : ι → Slot}

private def path (m : Mesh) (X : ℝ) (t : Shift) (y : ℝ) : ℝ :=
  if y ≤ X then m.rnd y t else m.rnd X t - m.rnd (X-y) t

private theorem path_right (m : Mesh) (X : ℝ) (t : Shift) {y : ℝ} (hy : X ≤ y) :
    path m X t y = m.rnd X t - m.rnd (X-y) t := by
  rcases hy.eq_or_lt with rfl|h
  · simp [path, m.rnd_zero]
  · simp [path, h.not_ge]

/-- Orient the entire slot the same way, including the node `p-q`, which
can be on the other side of the split from the slot itself. -/
private def orient (m : Mesh) (X : ℝ) (b : Slot) (t : Shift) (y : ℝ) : ℝ :=
  if b.e ≤ X then m.rnd y t else m.rnd X t - m.rnd (X-y) t

private theorem orient_draw (m : Mesh) (X : ℝ) (I : Finset ι) (a : ι → Slot) :
    ∃ E, ∀ i ∈ I, (a i).valid →
      (a i).Draw m E (fun t => (a i).round (orient m X (a i) t)) := by
  let N := I.biUnion fun i => (a i).nodes
  obtain ⟨E, h⟩ := m.shifts (N ∪ N.image (X - ·))
  refine ⟨E, fun i hi ha => Slot.round_draw ha _ (fun t => ?_) ?_⟩
  · simp [orient,m.rnd_zero]
  intro u hu v hv
  have hn {y} (hy : y ∈ (a i).nodes) : y ∈ N := mem_biUnion.mpr ⟨i,hi,hy⟩
  by_cases he : (a i).e ≤ X
  · simp only [orient, ite_eq_left he]
    exact m.round_sub E (h _ (mem_union_left _ (hn hu))) (h _ (mem_union_left _ (hn hv)))
  · have H := m.round_sub E
      (h _ (mem_union_right _ (mem_image_of_mem (X - ·) (hn hv))))
      (h _ (mem_union_right _ (mem_image_of_mem (X - ·) (hn hu))))
    simp only [orient, ite_eq_right he, sub_sub_sub_cancel_left] at H ⊢
    exact H

private theorem decompose (I : Finset ι) (a : ι → Slot) :
    mass (fun j => (a j).size) I = mass (fun j => (a j).l) I + ∑ j ∈ I, (1-(a j).z) := by
  simp only [mass, Slot.size, sum_add_distrib]

/-- Simultaneous decomposition into grid layouts with the same order. -/
theorem draw (m : Mesh) (h : Layout I key a) (hk : Set.InjOn key I)
    (hl : ∀ i ∈ I, ∀ j ∈ I, (a i).z < 1 → (a j).z < 1 → i = j) :
    ∃ (E : Mean) (v : Shift → ι → Slot),
      (∀ i ∈ I, (a i).Draw m E (fun t => v t i)) ∧ ∀ t, Layout I key (v t) := by
  obtain ⟨X,h0,ht,hs,hlead⟩ := h.split hk hl
  obtain ⟨E,he⟩ := orient_draw m X I a
  let v (t : Shift) (i : ι) := (a i).round (orient m X (a i) t)
  refine ⟨E, v, fun i hi => he i hi (h.legal i hi), fun t => ?_⟩
  have hz : path m X t 0 = 0 := by simp [path,h0,m.rnd_zero]
  have hp (i : ι) (hi : i ∈ I) : (v t i).p = path m X t (a i).p := by
    change orient m X (a i) t (a i).p = _
    by_cases hle : (a i).e ≤ X
    · have hb := (le_add_of_nonneg_right (a := (a i).p) (h.legal i hi).l0).trans hle
      simp only [orient,path,ite_eq_left hle,ite_eq_left hb]
    · rw [path_right _ _ _ ((hs i hi).resolve_left hle), orient, ite_eq_right hle]
  have hv (i : ι) (hi : i ∈ I) :
      (v t i).l = path m X t (a i).e - path m X t (a i).p := by
    rw [← hp i hi]
    rfl
  have hr := h.remap hk _ hz _ hv
  refine ⟨fun i hi => (he i hi (h.legal i hi)).legal t, ?_, ?_⟩
  · intro i hi
    rw [hp i hi,h.start i hi,offset,offset]
    exact (hr _ (filter_subset _ _) (fun _ hj _ hk' hjk =>
      mem_prior.mpr ⟨hk', (mem_prior.mp hj).2.trans hjk⟩)).symm
  · let G (x : ℝ) := m.rnd (X+x) t - m.rnd X t
    have hg : G 0 = 0 := by simp [G]
    have hvz (i : ι) (hi : i ∈ I) : 1 - (v t i).z = G (1-(a i).z) := by
      rcases (h.legal i hi).z1.eq_or_lt with hz'|hz'
      · simp [v, Slot.round, Slot.d, hz', hg]
      · have hh := hlead i hi hz'
        simp only [v, Slot.round, Slot.d, orient, hh, ite_eq_left le_rfl, sub_sub_cancel, G]
    have hsum := h.total
    rw [decompose] at hsum
    rw [decompose, hr I Subset.rfl (fun _ _ _ hj _ => hj), sum_congr rfl hvz,
      h.top_sum hl G hg, path_right _ _ _ ht]
    unfold G
    rw [sub_add_sub_cancel']
    exact (m.near_diff _ _ _).upper m.one (by linarith only [hsum])

end TruthMines.MetricVoting.GroupScores.Layout

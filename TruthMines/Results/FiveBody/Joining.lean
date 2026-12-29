module

public import TruthMines.Results.FiveBody.NewtonOccupation

/-!
# Joining regular segments with the same phase point
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def splice {E : Type*} (T : ℝ) (x y : ℝ → E) (t : ℝ) := if t ≤ T then x t else y t

lemma splice_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T s : ℝ} {x y : ℝ → E} {v : E} (he : x T = y T)
    (hx : s ≤ T → HasDerivAt x v s) (hy : T ≤ s → HasDerivAt y v s) :
    HasDerivAt (splice T x y) v s := by
  rcases lt_trichotomy s T with h|rfl|h
  · apply (hx h.le).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with u hu
    exact ite_eq_left hu.le
  · have hl : HasDerivWithinAt (splice s x y) v (Iic s) s :=
      (hx le_rfl).hasDerivWithinAt.congr (fun _ ht => ite_eq_left ht) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (splice s x y) v (Ici s) s := by
      apply (hy le_rfl).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro t ht
      rcases (show s ≤ t from ht).eq_or_lt with rfl|hu
      · exact (ite_eq_left le_rfl).trans he
      · exact ite_eq_right hu.not_ge
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · apply (hy h.le).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with u hu
    exact ite_eq_right hu.not_ge

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {T b : ℝ} {q u x y : ℝ → Config ι}

theorem Regular.append (h : Regular m q u (Icc 0 T)) (h' : Regular m x y (Icc T b))
    (he : (q T,u T) = (x T,y T)) :
    Regular m (splice T q x) (splice T u y) (Icc 0 b) := by
  obtain ⟨hq,hu⟩ := Prod.mk.inj he
  have hr {f g : ℝ → Config ι} (hh : f T = g T) {s : ℝ} (hs : T ≤ s) :
      splice T f g s = g s := by
    rcases hs.eq_or_lt with rfl|ht
    · exact (ite_eq_left le_rfl).trans hh
    · exact ite_eq_right ht.not_ge
  constructor
  · intro s hs
    apply splice_deriv hq
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.position s ⟨hs.1,ht⟩
    · intro ht
      rw [hr hu ht]
      exact h'.position s ⟨ht,hs.2⟩
  · intro s hs
    apply splice_deriv hu
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.velocity s ⟨hs.1,ht⟩
    · intro ht
      rw [hr hq ht]
      exact h'.velocity s ⟨ht,hs.2⟩
  · intro s hs
    rcases le_total s T with ht|ht
    · rw [splice,ite_eq_left ht]
      exact h.free s ⟨hs.1,ht⟩
    · rw [hr hq ht]
      exact h'.free s ⟨ht,hs.2⟩

end TruthMines.FiveBody

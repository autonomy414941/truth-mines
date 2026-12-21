module

public import TruthMines.HyperDeck.Groups
public import TruthMines.HyperDeck.Upgrade

/-!
# Restriction by ordered positions on a group of axes

A common mask can control any number of axes. Fixing some other axes
to arbitrary masks still produces a family of the kind allowed by the
degree invariant. Clipping to the ambient index range only affects
inputs outside that range.
-/

@[expose] public section

namespace TruthMines.HyperDeck

noncomputable section

open Finset Real

variable {d n : ℕ}
open HyperTrace
open MatrixTrace (entry)

/-- Use each index subset in increasing order. -/
def layout : (d : ℕ) → (Fin d → Mask) → Axes d
  | 0, _ => ()
  | d+1, A => (ord (A 0), layout d (fun i => A i.succ))

lemma layout_all (n d : ℕ) : layout d (fun _ => range n) = whole n d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [layout,whole,ord_range,ih]

lemma layout_twice {A U : Fin d → Mask} (h : ∀ i, U i ⊆ range (A i).card) (X : Tensor d) :
    restrict d (layout d (fun i => chooseWithin (A i) (U i))) X =
      restrict d (layout d U) (restrict d (layout d A) X) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [layout,layout,layout,ord_choose (h 0)]
    apply HyperTrace.compose _ (ih (A := fun i => A i.succ) (U := fun i => U i.succ)
      (fun i => h i.succ))
    intro j hj
    rw [length_ord,List.mem_range]
    exact mem_range.mp (h 0 (mem_ord.mp hj))

lemma filtered (n : ℕ) (I : Mask) :
    ord (I ∩ range n) = (List.range n).filter (fun i => decide (i ∈ I)) := by
  apply (sortedLT_sort _).eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  intro i
  simp [and_comm]

lemma Simple.test {f : Mask → Mask} (hf : Simple f) (i : ℕ) :
    Low 1 (fun I => if i ∈ f I then 1 else 0) := by
  rcases hf with rfl | ⟨A,rfl⟩
  · exact Low.bit _
  exact Low.const _

lemma Simple.varies {ι : Type} {ρ : (Mask → ι) → Prop} {f : Mask → Mask}
    (hf : Simple f) {g : ℕ → Mask → ι} (hg : ∀ i, ρ (g i)) (l : List ℕ) :
    Family ρ (fun I => (l.filter (fun i => decide (i ∈ f I))).map (fun i => g i I)) := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l i ih =>
    convert Family.step ih (hg i) (fun I => i ∈ f I) (hf.test i) using 1
    funext I
    by_cases h : i ∈ f I <;> simp [h]

lemma layout_varies (X : Tensor d) {V : Fin d → Mask → Mask} (hv : ∀ i, Simple (V i)) :
    Varies n d (fun I => restrict d (layout d (fun i => V i I ∩ range n)) X) := by
  induction d with
  | zero => exact ⟨_,rfl⟩
  | succ d ih =>
    let g (i : ℕ) (I : Mask) :=
      restrict d (layout d (fun j => V j.succ I ∩ range n)) (entry (X : List (Tensor d)) i)
    have hg (i : ℕ) : Varies n d (g i) := ih _ (fun j => hv j.succ)
    constructor
    · have he (I : Mask) :
          restrict (d+1) (layout (d+1) (fun i => V i I ∩ range n)) X =
          ((List.range n).filter (fun i => decide (i ∈ V 0 I))).map (fun i => g i I) := by
        simp only [layout,HyperTrace.restrict,List.map_map,filtered]
        rfl
      simp_rw [he]
      exact (hv 0).varies hg (List.range n)
    intro I
    simp only [layout,HyperTrace.restrict,List.length_map,length_ord]
    exact (card_le_card inter_subset_right).trans_eq (card_range _)

end

end TruthMines.HyperDeck

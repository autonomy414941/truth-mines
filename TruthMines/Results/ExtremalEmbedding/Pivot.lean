module

public import TruthMines.Results.ExtremalEmbedding.Blocks
public import TruthMines.Results.ExtremalEmbedding.Selection
public import TruthMines.Results.IntersectionEmbedding.Meets
public import Mathlib.Data.Finset.Max

/-!
# Forcing a common first insertion

In a larger four-crown-free table, allow arbitrary insertion times on the
zeros of each row. Find a copy of the input and a single extra column i
which is zero on all the chosen rows. On each row, i comes at least as
early as every zero of the copy.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalEmbedding

open Finset Function IntersectionEmbedding

variable {B R X : Type}

private theorem labels [Fintype X] [DecidableEq B] {F : Finset (Finset B)} {J : Finset B}
    (hJ : Fintype.card X ≤ J.card) (hsh : F.Shatters J) (Z : R → X → Prop) :
    ∃ (e : X ↪ B) (s : R → Finset B), (∀ x, e x ∈ J) ∧ (∀ r, s r ∈ F) ∧
      ∀ r x, Z r x ↔ e x ∉ s r := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (show Fintype.card X ≤ Fintype.card J by
    rwa [Fintype.card_coe])
  let e : X ↪ B := ⟨fun x => (f x).val, Subtype.val_injective.comp f.injective⟩
  have he (x) : e x ∈ J := (f x).property
  choose s hs ht using fun r => hsh (sdiff_subset (s := J) (t := (row Z r).map e))
  refine ⟨e, s, he, hs, fun r x => ?_⟩
  have h : e x ∈ J ∩ s r ↔ e x ∈ J \ (row Z r).map e := by rw [ht]
  simp only [mem_sdiff, mem_inter, he, true_and, mem_map', mem_row] at h
  exact (not_iff_not.mp (by simpa using h.symm : ¬ Z r x ↔ ¬ (e x ∉ s r)))

/-- The extra column and the copy are chosen after seeing all the orders. -/
theorem exists_pivot [Finite R] [Finite X] {Z : R → X → Prop} (hz : CrownFree Z) :
    ∃ (T Y : Type) (_ : Finite T) (_ : Finite Y) (A : T → Y → Prop), CrownFree A ∧
      ∀ w : T → Y → ℕ, ∃ (i : Y) (e : X ↪ Y) (u : R → T),
        ∀ r, ¬ A (u r) i ∧ ∀ x, (A (u r) (e x) ↔ Z r x) ∧
          (¬ Z r x → w (u r) i ≤ w (u r) (e x)) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨B, hB, hdec, hsel⟩ := exists_alphabet (Fintype.card X)
  obtain ⟨V, hV, ⟨v₀⟩, M, hm, hf, hblocks⟩ := exists_blocks B hz
  obtain ⟨U, hU, A, ha, hfree, hst⟩ :=
    stabilize hm hf (univ.filter (Valid (B := B))) fun _ h => (mem_filter.mp h).2
  refine ⟨Finset B × U, B × U, inferInstance, inferInstance, A, hfree, fun w => ?_⟩
  obtain ⟨d, a, b, he, ht⟩ := hst fun r x y => decide (w r x ≤ w r y)
  let first (s : Finset B) (i : B) := ∀ j ∈ s, i ≠ j → d (s, i, j) = true
  have select (s : Finset B) (hs : s.Nonempty) : ∃ i ∈ s, first s i := by
    obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun j => w (s, a s v₀) (j, b j v₀)) hs
    refine ⟨i, hi, fun j hj hn => ?_⟩
    rw [← ht s i j (mem_filter.mpr ⟨mem_univ _, hi, hj, hn⟩) v₀ v₀ v₀]
    exact decide_eq_true (hmin j hj)
  obtain ⟨i, F, J, hJ, hsh, hiJ, hfirst⟩ := hsel first select
  obtain ⟨e, s, hsub, hs, hzero⟩ := labels hJ hsh Z
  obtain ⟨u, v, hcopy⟩ := hblocks e s hzero
  refine ⟨(i, b i v₀),
    ⟨fun x => (e x, b (e x) (v x)), fun _ _ h => e.injective (congrArg Prod.fst h)⟩,
    fun r => (s r, a (s r) (u r)), fun r => ?_⟩
  obtain ⟨hi, hmin⟩ := hfirst (s r) (hs r)
  refine ⟨fun h => ha _ _ h hi, fun x =>
    ⟨(he (s r) (u r) (e x) (v x)).trans (hcopy r x), fun hn => ?_⟩⟩
  have hx : e x ∈ s r := by_contra fun h => hn ((hzero r x).mpr h)
  have ne : i ≠ e x := fun h => hiJ (h.symm ▸ hsub x)
  exact of_decide_eq_true ((ht (s r) i (e x)
    (mem_filter.mpr ⟨mem_univ _, hi, hx, ne⟩) (u r) v₀ (v x)).trans (hmin (e x) hx ne))

end TruthMines.Results.ExtremalEmbedding

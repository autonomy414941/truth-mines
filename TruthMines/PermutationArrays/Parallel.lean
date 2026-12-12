module

public import TruthMines.PermutationArrays.Quadratic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Simultaneous insertion in translation blocks

In each block, old words are distinct translates of a common permutation.
For each new symbol separately, different blocks have disjoint supports for
the insertion position and disjoint supports for the displaced value.
The distance condition is imposed on the actual extended words.

Only rows inserting every symbol are counted here. Appended rows and
single exchanges have no such requirement in the lower bound construction.
-/

@[expose] public section

open Function Finset Sum
open scoped Classical

namespace TruthMines.PermutationArrays

/-- A parallel insertion scheme with row set `W` and block set `I`.
Different symbols in one block may have overlapping supports. -/
structure ParallelInsertion (E I W : Type*) [Field E] (r : ℕ) where
  block : W → I
  base : I → E → E
  perm : ∀ i, Injective (base i)
  shift : W → E
  unique : ∀ ⦃x y⦄, block x = block y → shift x = shift y → x = y
  pos : W → Fin r → E
  distinct : ∀ x, Injective (pos x)
  separate_pos : ∀ ⦃x y⦄ (j), pos x j = pos y j → block x = block y
  separate_val : ∀ ⦃x y⦄ (j),
    base (block x) (pos x j) + shift x = base (block y) (pos y j) + shift y →
      block x = block y
  distance : ∀ ⦃x y⦄, x ≠ y →
    AtMostOne (insertAll (fun t => base (block x) t + shift x) (pos x))
      (insertAll (fun t => base (block y) t + shift y) (pos y))

/-- Feasibility of `m` fully inserted rows on an old alphabet of size `n`. -/
def HasParallelInsertion (n r m : ℕ) : Prop :=
  ∃ (E I W : Type) (_ : Field E) (_ : Fintype E) (_ : Fintype I) (_ : Fintype W),
    Fintype.card E = n ∧ Fintype.card W = m ∧ Nonempty (ParallelInsertion E I W r)

variable {E I W : Type*} [Field E] {q n r m : ℕ}

theorem HasParallelInsertion.toArray (h : HasParallelInsertion n r m) :
    HasArray (n + r) m := by
  obtain ⟨E, I, W, _, _, _, _, hE, hW, ⟨P⟩⟩ := h
  have : 1 < Fintype.card E := Fintype.one_lt_card
  refine hasArray_of_rows (X := E ⊕ Fin r) (by rw [Fintype.card_sum, hE, Fintype.card_fin])
    hW (by omega) (fun x => insertAll (fun t => P.base (P.block x) t + P.shift x) (P.pos x))
    (fun x => insertAll_injective ?_ (P.distinct x)) P.distance
  exact fun _ _ h => P.perm _ (add_right_cancel h)

theorem HasParallelInsertion.array (h : HasParallelInsertion n r m) (_hr : 2 ≤ r) :
    HasArray (n + r) m := h.toArray

namespace ParallelInsertion

variable (P : ParallelInsertion E I W r)

/-- A column records either a position or its displaced value. -/
def column (j : Fin r ⊕ Fin r) (x : W) : E :=
  Sum.elim (P.pos x) (fun k => P.base (P.block x) (P.pos x k) + P.shift x) j

theorem same_block {x y : W} {j : Fin r ⊕ Fin r} (h : P.column j x = P.column j y) :
    P.block x = P.block y := by
  cases j with
  | inl j => exact P.separate_pos j h
  | inr j => exact P.separate_val j h

private def address (x : W) : Fin r ⊕ Fin r → E ⊕ Fin r := Sum.map (P.pos x) id

private theorem inserted (x : W) (j : Fin r) :
    insertAll (fun t => P.base (P.block x) t + P.shift x) (P.pos x) (inl (P.pos x j)) = inr j := by
  simp only [insertAll]
  split
  · rename_i h
    exact congrArg inr (P.distinct x h.choose_spec)
  · exact (‹¬∃ k, P.pos x k = P.pos x j› ⟨j, rfl⟩).elim

private theorem match_column {x y : W} {j : Fin r ⊕ Fin r} (h : P.column j x = P.column j y) :
    insertAll (fun t => P.base (P.block x) t + P.shift x) (P.pos x) (P.address x j) =
      insertAll (fun t => P.base (P.block y) t + P.shift y) (P.pos y) (P.address x j) := by
  cases j with
  | inl i =>
    change P.pos x i = P.pos y i at h
    rw [address, Sum.map_inl, P.inserted x, h, P.inserted y]
  | inr i => exact congrArg inl h

/-- Two equal columns would give two agreements in the extended words. -/
theorem unique_column {x y : W} (ne : x ≠ y) {j k : Fin r ⊕ Fin r}
    (hj : P.column j x = P.column j y) (hk : P.column k x = P.column k y) : j = k := by
  have ha : Injective (P.address x) := Sum.map_injective.mpr ⟨P.distinct x, injective_id⟩
  exact ha (P.distance ne (P.match_column hj) (P.match_column hk))

theorem pair_injective {j k : Fin r ⊕ Fin r} (ne : j ≠ k) :
    Injective (fun x => (P.column j x, P.column k x)) := by
  intro x y he
  by_contra h
  exact ne (P.unique_column h (congrArg Prod.fst he) (congrArg Prod.snd he))

variable [Fintype W]

/-- The row set of one block. -/
noncomputable def rows (i : I) := univ.filter (fun x => P.block x = i)

theorem mem_rows {i : I} {x : W} : x ∈ P.rows i ↔ P.block x = i := by simp [rows]

theorem size_le [Fintype E] (i : I) : (P.rows i).card ≤ Fintype.card E := by
  have hi : Set.InjOn P.shift (P.rows i) := fun _ hx _ hy =>
    P.unique ((P.mem_rows.mp hx).trans (P.mem_rows.mp hy).symm)
  rw [← card_image_iff.mpr hi]
  exact card_le_univ _

variable [Fintype I]

/-- Across blocks, the supports of any one column use at most the whole alphabet. -/
theorem total_support [Fintype E] (j : Fin r ⊕ Fin r) :
    ∑ i, ((P.rows i).image (P.column j)).card ≤ Fintype.card E := by
  rw [← card_biUnion]
  · exact card_le_univ _
  · intro i _ k _ ne
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    obtain ⟨y, hy, he⟩ := mem_image.mp hw
    exact ne ((P.mem_rows.mp hx).symm.trans ((P.same_block he.symm).trans (P.mem_rows.mp hy)))

theorem total_size : ∑ i, (P.rows i).card = Fintype.card W := by
  unfold rows
  simpa using sum_card_fiberwise_eq_card_filter univ univ P.block

end ParallelInsertion

end TruthMines.PermutationArrays

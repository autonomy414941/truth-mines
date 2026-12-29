module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Zify
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

/-!
# Counting ordered pairs in a finite relation

For an arbitrary binary relation, count its restriction to a product of finite
sets and the corresponding row sizes. The two sets may overlap and the
relation may contain loops. On an induced set (when the two sets coincide),
a symmetric loop-free relation contributes two ordered pairs for each unordered
edge. The degree-core estimate uses symmetry, but not irreflexivity. The
underlying pair sets and row filters are Mathlib's `Rel.interedges` and
`Finset.bipartiteAbove`.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.FiniteRelationCounting

variable {Q : Type*} (E : Q → Q → Prop) [DecidableRel E]

lemma count_rows (X Y : Finset Q) :
    #(Rel.interedges E X Y) = ∑ x ∈ X, #(bipartiteAbove E Y x) := by
  simp only [Rel.interedges, bipartiteAbove, card_filter, sum_product]

variable {E} {X Y U V : Finset Q}

/-- Relational and vertex-set monotonicity together, extending
`Rel.interedges_mono` to an enlargement of the relation itself. -/
lemma interedges_mono_rel {F : Q → Q → Prop} [DecidableRel F] (h : ∀ x y, E x y → F x y)
    (hx : X ⊆ U) (hy : Y ⊆ V) : Rel.interedges E X Y ⊆ Rel.interedges F U V := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx', hy', he⟩ := Rel.mk_mem_interedges_iff.mp hxy
  exact Rel.mk_mem_interedges_iff.mpr ⟨hx hx', hy hy', h x y he⟩

lemma count_flip (E : Q → Q → Prop) [DecidableRel E]
    [DecidableRel (fun x y => E y x)] (X Y : Finset Q) :
    #(Rel.interedges (fun x y => E y x) X Y) = #(Rel.interedges E Y X) := by
  exact card_bij' (fun z _ => z.swap) (fun z _ => z.swap)
    (by rintro ⟨x,y⟩; simp [Rel.mk_mem_interedges_iff, and_left_comm])
    (by rintro ⟨x,y⟩; simp [Rel.mk_mem_interedges_iff, and_left_comm])
    (by simp) (by simp)

lemma count_le_of_degree {e : ℕ} (h : ∀ x ∈ X, #(bipartiteAbove E Y x) ≤ e) :
    #(Rel.interedges E X Y) ≤ X.card * e := by
  rw [count_rows]
  simpa using sum_le_sum h

lemma count_ge_of_degree {h : ℕ} (hu : U ⊆ X)
    (hd : ∀ x ∈ U, h ≤ #(bipartiteAbove E Y x)) :
    U.card * h ≤ #(Rel.interedges E X Y) := by
  rw [count_rows]
  calc
    _ = ∑ _x ∈ U, h := by simp
    _ ≤ ∑ x ∈ U, #(bipartiteAbove E Y x) := sum_le_sum hd
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)

lemma count_or_le (F G : Q → Q → Prop) [DecidableRel F] [DecidableRel G] (h : ∀ x y, E x y → F x y ∨ G x y) :
    #(Rel.interedges E X Y) ≤ #(Rel.interedges F X Y) + #(Rel.interedges G X Y) := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx, hy, he⟩ := Rel.mk_mem_interedges_iff.mp hxy
  rcases h x y he with hf | hg
  · exact mem_union.mpr (.inl (Rel.mk_mem_interedges_iff.mpr ⟨hx, hy, hf⟩))
  · exact mem_union.mpr (.inr (Rel.mk_mem_interedges_iff.mpr ⟨hx, hy, hg⟩))

variable [DecidableEq Q]

lemma count_cut (E : Q → Q → Prop) [DecidableRel E] (X Y U V : Finset Q) :
    #(Rel.interedges E X Y) ≤
      #(Rel.interedges E U V) + #(Rel.interedges E (X \ U) Y) + #(Rel.interedges E X (Y \ V)) := by
  have hsub : Rel.interedges E X Y ⊆
      Rel.interedges E U V ∪ Rel.interedges E (X \ U) Y ∪ Rel.interedges E X (Y \ V) := by
    rintro ⟨x,y⟩ hxy
    simp only [mem_union, Rel.mk_mem_interedges_iff, mem_sdiff] at hxy ⊢
    tauto
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- A symmetric relation, possibly with loops, has a restricted subset of
minimum row size `h`, possibly empty, losing at most `2 h n` ordered pairs. -/
lemma exists_core [Fintype Q] (hs : ∀ ⦃x y⦄, E x y → E y x) (h : ℕ) :
    ∃ C : Finset Q, (∀ x ∈ C, h ≤ #(bipartiteAbove E C x)) ∧
      #(Rel.interedges E univ univ) ≤ #(Rel.interedges E C C) + 2 * h * Fintype.card Q := by
  have : Std.Symm E := ⟨fun _ _ he => hs he⟩
  obtain ⟨C, _, hc⟩ := exists_max_image (univ : Finset (Finset Q))
    (fun S => (#(Rel.interedges E S S) : ℤ) - 2 * (h : ℤ) * S.card) univ_nonempty
  refine ⟨C, ?_, ?_⟩
  · intro x hx
    have hu := count_cut E C C (C.erase x) (C.erase x)
    have hd : C \ C.erase x = {x} := by
      ext z
      by_cases he : z = x <;> simp [he, hx]
    rw [hd, Rel.card_interedges_comm (r := E) C {x}, count_rows E {x}, sum_singleton] at hu
    have hm := hc (C.erase x) (mem_univ _)
    have heq : ((C.erase x).card : ℤ) + 1 = C.card := by
      exact_mod_cast card_erase_add_one hx
    have hn := congrArg (fun z : ℤ => 2 * (h : ℤ) * z) heq
    have hu' : (#(Rel.interedges E C C) : ℤ) ≤ #(Rel.interedges E (C.erase x) (C.erase x)) +
        #(bipartiteAbove E C x) + #(bipartiteAbove E C x) := by exact_mod_cast hu
    zify
    linarith
  · have hm := hc univ (mem_univ _)
    rw [card_univ] at hm
    zify
    linarith [show 0 ≤ (2 : ℤ) * h * C.card by positivity]

end TruthMines.Core.Combinatorics.FiniteRelationCounting

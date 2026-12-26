module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Field.Rat

/-!
# Choosing spanning columns with a size requirement

Scan the columns in order, picking a basis greedily. If it has fewer than
$d$ members, add the first unused columns until we reach $d$ or exhaust
the set. Two properties matter here. A chosen column is still chosen on
any smaller set containing it, and the number chosen increases weakly
when the available set grows.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC

open Finset Submodule Module

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
variable (v : Fin n → V) (d : ℕ) (S : Finset (Fin n))

/-- The subspace spanned by the columns in a set. -/
def space : Submodule ℚ V := span ℚ (v '' (S : Set (Fin n)))

theorem space_mono {S T : Finset (Fin n)} (h : S ⊆ T) : space v S ≤ space v T :=
  span_mono (Set.image_mono h)

/-- Columns of a set preceding the given index. -/
def earlier (i : Fin n) : Finset (Fin n) := S.filter (· < i)

private theorem earlier_mono {S T : Finset (Fin n)} (h : S ⊆ T) (i : Fin n) :
    earlier S i ⊆ earlier T i :=
  filter_subset_filter _ h

private theorem earlier_insert {a i : Fin n} (h : i ≤ a) :
    earlier (insert a S) i = earlier S i := by
  simp [earlier, filter_insert, not_lt.mpr h]

private theorem earlier_last {a : Fin n} (h : ∀ i ∈ S, i < a) :
    earlier (insert a S) a = S := by
  rw [earlier_insert S le_rfl]
  exact filter_true_of_mem h

/-- Indices accepted by the greedy basis algorithm. -/
noncomputable def pivots : Finset (Fin n) := by
  classical
  exact S.filter fun i => v i ∉ space v (earlier S i)

theorem pivots_subset : pivots v S ⊆ S := by
  classical
  exact filter_subset _ _

private theorem pivot_iff (i : Fin n) :
    i ∈ pivots v S ↔ i ∈ S ∧ v i ∉ space v (earlier S i) := by
  classical
  exact mem_filter

open scoped Classical in
private theorem pivots_insert {a : Fin n} (h : ∀ i ∈ S, i < a) :
    pivots v (insert a S) =
      if v a ∈ space v S then pivots v S else insert a (pivots v S) := by
  classical
  ext i
  rw [pivot_iff]
  by_cases he : i = a
  · subst i
    have ha : a ∉ S := fun ha => (h a ha).false
    rw [earlier_last S h]
    split <;> simp_all [pivot_iff]
  · have hh : i ∈ S → earlier (insert a S) i = earlier S i :=
      fun hi => earlier_insert S (h i hi).le
    split <;> simp only [mem_insert, he, false_or, pivot_iff] <;> exact and_congr_right
      fun hi => by rw [hh hi]

private theorem basis_data :
    LinearIndepOn ℚ v (pivots v S) ∧ space v (pivots v S) = space v S := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp [pivots]
  | insert a S h ih =>
    rw [pivots_insert v S h]
    split
    · rename_i ha
      refine ⟨ih.1, ih.2.trans ?_⟩
      simp only [space, coe_insert, Set.image_insert_eq]
      exact (span_insert_eq_span ha).symm
    · rename_i ha
      constructor
      · rw [coe_insert]
        apply ih.1.insert
        change v a ∉ space v (pivots v S)
        rwa [ih.2]
      · simp only [space, coe_insert, Set.image_insert_eq, span_insert]
        exact congrArg (fun L => (ℚ ∙ v a) ⊔ L) ih.2

theorem pivots_card : (pivots v S).card = finrank ℚ (space v S) := by
  have hi : LinearIndependent ℚ (fun i : pivots v S => v i.val) := (basis_data v S).1
  have hr : Set.range (fun i : pivots v S => v i.val) = v '' (pivots v S : Set (Fin n)) := by
    ext x
    simp
  rw [← (basis_data v S).2, space, ← hr, finrank_span_eq_card hi, Fintype.card_coe]

private theorem pivots_card_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    (pivots v S).card ≤ (pivots v T).card := by
  have : Module.Finite ℚ (space v T) :=
    Module.Finite.span_of_finite ℚ ((T.finite_toSet).image v)
  rw [pivots_card, pivots_card]
  exact Submodule.finrank_mono (space_mono v h)

/-- The first $k$ columns of a set. -/
def initial (k : ℕ) : Finset (Fin n) := S.filter fun i => (earlier S i).card < k

private theorem initial_card (k : ℕ) : (initial S k).card = min k S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [initial]
  | insert a S h ih =>
    have ha : a ∉ S := fun ha => (h a ha).false
    have eq : initial (insert a S) k =
        if S.card < k then insert a (initial S k) else initial S k := by
      ext i
      unfold initial
      rw [mem_filter]
      by_cases he : i = a
      · subst i
        rw [earlier_last S h]
        split <;> simp_all
      · have hh : i ∈ S → earlier (insert a S) i = earlier S i :=
          fun hi => earlier_insert S (h i hi).le
        split <;> simp only [mem_insert, he, false_or, mem_filter] <;> exact and_congr_right
          fun hi => by rw [hh hi]
    have hn : a ∉ initial S k := fun hi => ha (mem_filter.mp hi).1
    rw [eq, card_insert_of_notMem ha]
    split
    · rw [card_insert_of_notMem hn, ih]
      omega
    · omega

/-- All pivots, supplemented by unused columns up to a total of $d$. -/
noncomputable def select : Finset (Fin n) :=
  pivots v S ∪ initial (S \ pivots v S) (d - (pivots v S).card)

theorem select_subset : select v d S ⊆ S :=
  union_subset (pivots_subset v S) (fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)

theorem select_card :
    (select v d S).card = max (pivots v S).card (min d S.card) := by
  have hs := pivots_subset v S
  have hd : Disjoint (pivots v S) (initial (S \ pivots v S) (d - (pivots v S).card)) :=
    disjoint_left.mpr fun _ hp hi => (mem_sdiff.mp (mem_filter.mp hi).1).2 hp
  rw [select, card_union_of_disjoint hd, initial_card, card_sdiff_of_subset hs]
  have := card_le_card hs
  omega

theorem select_card_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    (select v d S).card ≤ (select v d T).card := by
  rw [select_card, select_card]
  exact max_le_max (pivots_card_mono v h) (min_le_min le_rfl (card_le_card h))

theorem select_of_small (hs : S.card ≤ d) : select v d S = S := by
  apply eq_of_subset_of_card_le (select_subset v d S)
  rw [select_card]
  omega

private theorem unused_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    S \ pivots v S ⊆ T \ pivots v T := by
  intro i hi
  obtain ⟨hs, hp⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨h hs, fun hpt => hp ?_⟩
  exact (pivot_iff v S i).mpr ⟨hs, fun hx =>
    (pivot_iff v T i).mp hpt |>.2 (space_mono v (earlier_mono h i) hx)⟩

/-- Rejection persists under enlargement. -/
theorem select_hereditary {S T : Finset (Fin n)} (h : S ⊆ T) {i : Fin n}
    (hi : i ∈ S) (ht : i ∈ select v d T) : i ∈ select v d S := by
  by_cases hp : i ∈ pivots v S
  · exact mem_union_left _ hp
  have hu := unused_mono v h
  have hi' := mem_sdiff.mpr ⟨hi, hp⟩
  have hf := mem_filter.mp ((mem_union.mp ht).resolve_left (mem_sdiff.mp (hu hi')).2)
  exact mem_union_right _ (mem_filter.mpr ⟨hi', lt_of_le_of_lt
    (card_le_card (earlier_mono hu i))
    (hf.2.trans_le (Nat.sub_le_sub_left (pivots_card_mono v h) d))⟩)

/-- A column outside the span of a set is always selected on insertion. -/
theorem select_of_outside {i : Fin n} (hi : v i ∉ space v S) :
    i ∈ select v d (insert i S) := by
  apply mem_union_left
  apply (pivot_iff ..).mpr
  rw [earlier_insert S le_rfl]
  exact ⟨mem_insert_self .., fun h => hi (space_mono v (filter_subset _ S) h)⟩

end TruthMines.Results.MaximumDualVC

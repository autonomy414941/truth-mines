module

public import TruthMines.CancellativeRegion.Interpolation
public import Mathlib.Data.Finset.Powerset

/-!
# Erasing a coordinate in a family of sets

Decode the first set from the second one and the difference.
Here we require this in only one direction. For a fixed erasure
set containing the coordinate, deletion of that coordinate
preserves the full number of possible messages.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative

open Finset Filter Real
open scoped Classical
variable {I : Type*} [DecidableEq I]

abbrev Family (I : Type*) := Finset (Finset I)

/-- Every b in G can be erased from members of F without ambiguity. -/
def Decodes (F G : Family I) : Prop :=
  ∀ a ∈ F, ∀ a' ∈ F, ∀ b ∈ G, a \ b = a' \ b → a = a'

def weight (F : Family I) (x : I → ℝ) := ∑ a ∈ F, ∏ i ∈ a, x i

omit [DecidableEq I] in
theorem weight_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (F : Family I) :
    0 ≤ weight F x :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun i _ ↦ hx i

def left (i : I) (F : Family I) := F.filter fun a ↦ i ∉ a

def right (i : I) (F : Family I) := (F.filter fun a ↦ i ∈ a).image (fun a ↦ a.erase i)

variable {i : I} {F G : Family I} {a : Finset I}

@[simp] theorem mem_left : a ∈ left i F ↔ a ∈ F ∧ i ∉ a := by simp [left]

@[simp] theorem mem_right : a ∈ right i F ↔ insert i a ∈ F ∧ i ∉ a := by
  constructor
  · intro ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,hi⟩ := mem_filter.mp hs
    exact ⟨by rwa [insert_erase hi],by simp⟩
  rintro ⟨ha,hi⟩
  exact mem_image.mpr ⟨insert i a,mem_filter.mpr ⟨ha,mem_insert_self ..⟩,
    erase_insert hi⟩

theorem parts {s : Finset I} (h : F ⊆ (insert i s).powerset) :
    left i F ⊆ s.powerset ∧ right i F ⊆ s.powerset := by
  constructor
  · intro a ha
    obtain ⟨ha,hn⟩ := mem_left.mp ha
    refine mem_powerset.mpr fun j hj ↦ ?_
    exact (mem_insert.mp ((mem_powerset.mp (h ha)) hj)).resolve_left (by rintro rfl; contradiction)
  intro a ha
  obtain ⟨ha,hn⟩ := mem_right.mp ha
  refine mem_powerset.mpr fun j hj ↦ ?_
  have he := mem_insert.mp ((mem_powerset.mp (h ha)) (mem_insert_of_mem hj))
  exact he.resolve_left (by rintro rfl; contradiction)

theorem weight_split (i : I) (F : Family I) (x : I → ℝ) :
    weight F x = weight (left i F) x + x i * weight (right i F) x := by
  unfold weight left right
  rw [sum_image,mul_sum,add_comm]
  · have he (a : Finset I) (ha : a ∈ F.filter (fun a ↦ i ∈ a)) :
        x i * ∏ j ∈ a.erase i, x j = ∏ j ∈ a, x j := by
      exact (mul_comm ..).trans (prod_erase_mul _ _ (mem_filter.mp ha).2)
    rw [sum_congr rfl he]
    exact (sum_filter_add_sum_filter_not F (fun a ↦ i ∈ a) _).symm
  intro a ha b hb he
  dsimp only at he
  rw [← insert_erase (mem_filter.mp ha).2,← insert_erase (mem_filter.mp hb).2,he]

theorem Decodes.left (h : Decodes F G) (i : I) :
    Decodes (Cancellative.left i F) (Cancellative.left i G) :=
  fun a ha b hb c hc ↦ h a (mem_left.mp ha).1 b (mem_left.mp hb).1 c (mem_left.mp hc).1

theorem Decodes.right_left (h : Decodes F G) (i : I) :
    Decodes (right i F) (Cancellative.left i G) := by
  intro a ha b hb c hc he
  obtain ⟨ha,hia⟩ := mem_right.mp ha
  obtain ⟨hb,hib⟩ := mem_right.mp hb
  obtain ⟨hc,hic⟩ := mem_left.mp hc
  have hh := h _ ha _ hb _ hc (by
    ext j
    by_cases hj : j = i
    · simp [hj,hic]
    simpa [hj] using Finset.ext_iff.mp he j)
  simpa [hia,hib] using congrArg (fun s : Finset I ↦ s.erase i) hh

private theorem restore (a : Finset I) (ha : a ∈ left i F ∪ right i F) :
    ∃ c ∈ F, c.erase i = a := by
  rcases mem_union.mp ha with h|h
  · exact ⟨a,(mem_left.mp h).1,erase_eq_of_notMem (mem_left.mp h).2⟩
  exact ⟨_,(mem_right.mp h).1,erase_insert (mem_right.mp h).2⟩

theorem Decodes.union_right (h : Decodes F G) (i : I) :
    Decodes (Cancellative.left i F ∪ right i F) (right i G) := by
  intro a ha b hb c hc he
  obtain ⟨a',ha',rfl⟩ := restore _ ha
  obtain ⟨b',hb',rfl⟩ := restore _ hb
  have hh := h _ ha' _ hb' _ (mem_right.mp hc).1 (by
    ext j
    by_cases hj : j = i
    · simp [hj]
    simpa [hj] using Finset.ext_iff.mp he j)
  rw [hh]

theorem Decodes.disjoint (h : Decodes F G) (hg : (right i G).Nonempty) :
    Disjoint (Cancellative.left i F) (right i F) := by
  obtain ⟨b,hb⟩ := hg
  rw [disjoint_left]
  intro a ha ha'
  have he := h a (mem_left.mp ha).1 _ (mem_right.mp ha').1 _ (mem_right.mp hb).1 (by
    ext j
    by_cases hj : j = i <;> simp [hj])
  exact (mem_left.mp ha).2 (he.symm ▸ mem_insert_self ..)


end TruthMines.Cancellative

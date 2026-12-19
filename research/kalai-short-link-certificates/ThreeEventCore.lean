import Mathlib

open Finset

namespace KalaiThreeEventCore

variable {V : Type*} [DecidableEq V]

/-- Three distinct two-vertex images with successive one-point intersections
cannot use three different union triangles unless they have a common anchor.
The first two images have already been written as ab and bc. -/
theorem threeEvents_anchor {a b c : V} (hac : a ≠ c)
    (R : Finset V) (hR : R.card = 2)
    (hp : ∃ x ∈ R, x = a ∨ x = b) (hq : ∃ x ∈ R, x = b ∨ x = c)
    (hfaces : ({a,b,c} : Finset V) ≠ {b,c} ∪ R) :
    b ∈ R := by
  by_contra hn
  obtain ⟨x,hx,hxa | hxb⟩ := hp
  · obtain ⟨y,hy,hyb | hyc⟩ := hq
    · exact hn (hyb ▸ hy)
    · have ha : a ∈ R := hxa ▸ hx
      have hc : c ∈ R := hyc ▸ hy
      have hs : ({a,c} : Finset V) ⊆ R := by simpa [Finset.insert_subset_iff] using And.intro ha hc
      have hcard : ({a,c} : Finset V).card = 2 := by simp [hac]
      have hr := Finset.eq_of_subset_of_card_le hs (by omega)
      apply hfaces
      rw [← hr]
      ext z
      simp only [mem_insert,mem_singleton,mem_union]
      tauto
  · exact hn (hxb ▸ hx)

section CyclicParity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An odd number of events cannot be the crossed edges of one cut along any
cyclic walk. Here rotate permutes occurrences, not necessarily distinct vertices. -/
theorem events_even (rotate : Equiv.Perm ι) (marks : ι → ZMod 2) (events : Finset ι)
    (h : ∀ i, (if i ∈ events then (1 : ZMod 2) else 0) = marks i + marks (rotate i)) :
    (events.card : ZMod 2) = 0 := by
  have hsum : (∑ i : ι, marks (rotate i)) = ∑ i : ι, marks i := Equiv.sum_comp rotate marks
  calc
    (events.card : ZMod 2) = ∑ i : ι, if i ∈ events then 1 else 0 := by
      simp
    _ = ∑ i : ι, (marks i + marks (rotate i)) := sum_congr rfl (fun i _ => h i)
    _ = 0 := by
      rw [sum_add_distrib,hsum,← two_mul]
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem no_three_crossings (rotate : Equiv.Perm ι) (marks : ι → ZMod 2) (events : Finset ι)
    (h : ∀ i, (if i ∈ events then (1 : ZMod 2) else 0) = marks i + marks (rotate i)) :
    events.card ≠ 3 := by
  intro h3
  have he := events_even rotate marks events h
  rw [h3] at he
  exact (by decide : (3 : ZMod 2) ≠ 0) he

end CyclicParity

#print axioms threeEvents_anchor
#print axioms no_three_crossings
end KalaiThreeEventCore

module

public import TruthMines.Results.AmpleObstruction.Faces
public import TruthMines.Results.AmpleObstruction.Supports

/-!
# A representation map supplies an inverse table

On the face with free directions given by the code, the projected
code shatters all the free directions. On the smallest face containing
two points, projected injectivity yields separation on the symmetric
difference of codes.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
  {C : Family X} {r : Finset X → Finset X}

private theorem at_code (h : Represents (family C) r) {x : Finset X} (hx : x ∈ family C)
    (s : Row X) (he : r x = supp s) : Cube C s (mask x) := by
  let u := supp s
  have hm : x ∈ face (family C) u x := mem_face.mpr ⟨hx, fun _ _ => Iff.rfl⟩
  have hsh : (face (family C) u x).Shatters u := by
    have hh := (h.face_bijection u x).mapsTo hm
    have he' : u ∩ r x = u := by rw [he]; exact inter_self _
    change u ∩ r x ∈ (face (family C) u x).shatterer at hh
    rw [he'] at hh
    exact mem_shatterer.mp hh
  intro y hy
  obtain ⟨z, hz, hez⟩ := hsh (show u ∩ supp y ⊆ u from inter_subset_left)
  obtain ⟨hzc, hzx⟩ := mem_face.mp hz
  have eq : mask z = y := by
    funext i
    by_cases hi : i ∈ u
    · have hzi := inter_iff.mp hez i hi
      exact Bool.eq_iff_iff.mpr (by simpa using hzi)
    · rw [← hy i (by simpa [u] using hi)]
      exact Bool.eq_iff_iff.mpr (by simpa using hzx i hi)
  rw [← eq]
  exact mem_family.mp hzc

private theorem delta_separated (h : Represents (family C) r) {x y : Finset X}
    (hx : x ∈ family C) (hy : y ∈ family C)
    {s t : Row X} (hs : r x = supp s) (ht : r y = supp t) (hn : s ≠ t) :
    ∃ i, s i ≠ t i ∧ mask x i ≠ mask y i := by
  by_contra! hbad
  let u := univ.filter (fun i => mask x i ≠ mask y i)
  have hxf : x ∈ face (family C) u x := mem_face.mpr ⟨hx, fun _ _ => Iff.rfl⟩
  have hyf : y ∈ face (family C) u x := by
    refine mem_face.mpr ⟨hy, ?_⟩
    intro i hi
    have he : mask x i = mask y i := by simpa [u] using hi
    simpa using Bool.eq_iff_iff.mp he.symm
  have he : u ∩ r x = u ∩ r y := by
    rw [hs, ht]
    apply inter_iff.mpr
    intro i hi
    have he' : s i = t i := by_contra fun hne => (mem_filter.mp hi).2 (hbad i hne)
    simp [he']
  have hxy := (h.face_bijection u x).injOn hxf hyf he
  apply hn
  simpa using congrArg mask (hs.symm.trans ((congrArg r hxy).trans ht))

theorem Represents.table (h : Represents (family C) r) : ∃ f, Table C f := by
  classical
  have pick (s : Row X) : ∃ x, Sh C s → x ∈ family C ∧ r x = supp s := by
    by_cases hs : Sh C s
    · obtain ⟨x, hx, he⟩ := h.1.surjOn (sh_supp.mpr hs)
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
    · exact ⟨∅, fun hh => (hs hh).elim⟩
  choose p hp using pick
  refine ⟨fun s => mask (p s), ?_, ?_⟩
  · intro s hs
    exact at_code h (hp s hs).1 _ (hp s hs).2
  · intro s t hs ht hn
    exact delta_separated h (hp s hs).1 (hp t ht).1 (hp s hs).2 (hp t ht).2 hn

end TruthMines.Results.AmpleObstruction

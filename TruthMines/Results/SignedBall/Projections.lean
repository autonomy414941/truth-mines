module

public import TruthMines.Results.AmpleObstruction.Faces
public import TruthMines.Results.AmpleObstruction.Supports
public import TruthMines.Results.NonpartitionableBall.Construction

/-!
# Counting traces on a face of the cube

For an extremal family the number of traces on a domain is exactly
the number of shattered sets in it. We will apply this identity *after*
fixing a collection of labels.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset AmpleObstruction IntersectionEmbedding
open scoped FinsetFamily

variable {X : Type} [DecidableEq X] {C : Finset (Finset X)}

def traces (C : Finset (Finset X)) (s : Finset X) := C.image (s ∩ ·)

theorem traces_mono {D : Finset (Finset X)} (h : D ⊆ C) (s : Finset X) :
    traces D s ⊆ traces C s := image_subset_image h

private theorem drop_one (hc : C.card = C.shatterer.card) (i : X) :
    (C.image (·.erase i)).card = (C.image (·.erase i)).shatterer.card := by
  have hd : (𝓓 i C).card = (𝓓 i C).shatterer.card := by
    refine le_antisymm (card_le_card_shatterer _) ?_
    rw [Down.card_compression, hc]
    exact card_le_card (shatterer_compress_subset_shatterer i C)
  have he : C.image (·.erase i) = (𝓓 i C).filter (fun x => i ∉ x) := by
    ext x
    rw [mem_image, mem_filter, Down.mem_compression]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, notMem_erase i y⟩
      by_cases h : y.erase i ∈ C
      · exact .inl ⟨h, by simpa⟩
      have hi : i ∈ y := by_contra fun hn => h (by rwa [erase_eq_of_notMem hn])
      exact .inr ⟨h, by rwa [insert_erase hi]⟩
    rintro ⟨h, hi⟩
    rcases h with h | h
    · exact ⟨x, h.1, erase_eq_of_notMem hi⟩
    exact ⟨_, h.2, erase_insert hi⟩
  rw [he]
  exact (fixed_sections hd i).2

variable [Fintype X]

private theorem traces_extremal (hc : C.card = C.shatterer.card) (s : Finset X) :
    (traces C s).card = (traces C s).shatterer.card := by
  obtain ⟨u, rfl⟩ : ∃ u : Finset X, uᶜ = s := ⟨sᶜ, compl_compl _⟩
  induction u using Finset.induction_on with
  | empty => simpa [traces] using hc
  | @insert i t _ ih =>
    rw [compl_insert]
    have he : traces C (tᶜ.erase i) = (traces C tᶜ).image (·.erase i) := by
      simp only [traces, image_image, Function.comp_def, erase_inter]
    rw [he]
    exact drop_one ih i

theorem trace_count (hc : C.card = C.shatterer.card) (s : Finset X) :
    (traces C s).card = (s.powerset.filter fun t => t ∈ C.shatterer).card := by
  rw [traces_extremal hc]
  congr 1
  ext t
  rw [mem_filter, mem_powerset, mem_shatterer, mem_shatterer]
  constructor
  · intro ht
    obtain ⟨_, hu, htu⟩ := ht.exists_superset
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    have hts := htu.trans inter_subset_left
    refine ⟨hts, fun v hv => ?_⟩
    obtain ⟨_, hw, he⟩ := ht hv
    obtain ⟨w, hwc, rfl⟩ := mem_image.mp hw
    exact ⟨w, hwc, by rwa [← inter_assoc, inter_eq_left.mpr hts] at he⟩
  rintro ⟨hts, ht⟩ v hv
  obtain ⟨w, hw, he⟩ := ht hv
  exact ⟨s ∩ w, mem_image_of_mem _ hw, by rwa [← inter_assoc, inter_eq_left.mpr hts]⟩

theorem section_extremal (hc : C.card = C.shatterer.card) (u z : Finset X) :
    (face C u z).card = (face C u z).shatterer.card := by
  unfold face
  generalize uᶜ = v
  induction v using Finset.induction_on with
  | empty => simpa using hc
  | @insert i v hi ih =>
    have he : ∀ x : Finset X, insert i v ∩ x = insert i v ∩ z ↔
        v ∩ x = v ∩ z ∧ (i ∈ x ↔ i ∈ z) := by
      intro x
      simp only [inter_iff, forall_mem_insert, and_comm]
    by_cases hz : i ∈ z
    · simpa only [he, hz, iff_true, filter_filter] using (fixed_sections ih i).1
    simpa only [he, hz, iff_false, filter_filter] using (fixed_sections ih i).2

theorem trace_on_face (C : Finset (Finset X)) (u z t : Finset X) :
    traces (face C u z) (t ∪ uᶜ) =
      (traces C (t ∪ uᶜ)).filter fun y => uᶜ ∩ y = uᶜ ∩ z := by
  have eq (x : Finset X) : uᶜ ∩ ((t ∪ uᶜ) ∩ x) = uᶜ ∩ x := by
    rw [← inter_assoc, inter_eq_left.mpr subset_union_right]
  ext y
  simp only [traces, face, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨⟨x,hx,rfl⟩, (eq x).trans he⟩
  rintro ⟨⟨x, hx, rfl⟩, h⟩
  exact ⟨x, ⟨hx, (eq x).symm.trans h⟩, rfl⟩

theorem trace_count_on_face (hc : C.card = C.shatterer.card) (u z t : Finset X)
    : (traces (face C u z) (t ∪ uᶜ)).card =
    (t.powerset.filter fun v => v ∈ (face C u z).shatterer).card := by
  rw [trace_count (section_extremal hc u z)]
  congr 1
  ext v
  simp only [mem_filter, mem_powerset]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.trans subset_union_left, h.2⟩⟩
  intro i hi
  refine (mem_union.mp (h.1 hi)).resolve_right fun hn => ?_
  have hsh := mem_shatterer.mp h.2
  obtain ⟨x, hx, hvx⟩ := hsh.exists_superset
  obtain ⟨y, hy, he⟩ := hsh (empty_subset _)
  have hxz := (mem_face.mp hx).2 i (mem_compl.mp hn)
  have hyz := (mem_face.mp hy).2 i (mem_compl.mp hn)
  exact notMem_empty i (he ▸ mem_inter.mpr ⟨hi, hyz.mpr (hxz.mp (hvx hi))⟩)

end TruthMines.Results.SignedBall

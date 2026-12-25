module

public import TruthMines.Results.BinaryTuza.Attachments
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Two choices per single

For each single, consider the bipartite graph joining its elements to the
unused tips of their contacts. A matching saturating the single would give
three disjoint requests. Hall's theorem then supplies at most two vertices
meeting all of these bipartite edges.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza.Layout

open Finset Geometry Piece
open scoped Classical

variable {α : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α} {F : Family α}
  (L : Layout M F) {s : Finset α}

def Contact (x z : α) : Prop :=
  z ∉ L.used ∧ ∃ y ∈ L.used, y ∉ L.fixed ∧ M.Triple x y z

/-- Two distinct tips cannot give the same pin. A contact pinned in the
single itself would give a tip parallel to its third point. Both obstructions
would create a triangle with two unused elements. -/
lemma no_transversal (hF : Optimal M cutScore F) (hs : single s ∈ F)
    (tip : s → α) (hi : Function.Injective tip) (hc : ∀ i : s, L.Contact i (tip i)) : False := by
  have hl : M.Line s := hF.valid _ hs
  have ht : ∀ i, tip i ∉ L.used := fun i => (hc i).1
  choose pin hp hf hv using fun i => (hc i).2
  have outside : ∀ i, pin i ∉ s := by
    intro i he
    obtain ⟨x, hx, hix⟩ := hl.at_two i.property he (hv i).ne
    let j : s := ⟨x, hx⟩
    have heq : M.col (tip i) = M.col j := (hv i).symm.trans hix
    have hh : M.Triple (pin j) (tip i) (tip j) := by
      unfold Triple
      rw [heq]
      exact (hv j).swap
    exact L.no_two_loose hF hh (hf j) (ht i) (ht j)
  have inj : Function.Injective pin := by
    intro i j he
    by_contra hij
    obtain ⟨x, hx, hijx⟩ := hl.at_two i.property j.property (fun e => hij (Subtype.ext e))
    have hj : M.Triple (pin i) j (tip j) := he.symm ▸ (hv j).swap
    have hh := (hv i).swap.opposite hj hijx
    exact L.no_two_loose hF hh.flip.swap (L.single_unpaid hs hx) (ht i) (ht j)
  let t := fun i : s => ({i.val, pin i, tip i} : Finset α)
  have sep : Pairwise (fun i j => Disjoint (t i) (t j)) := by
    intro i j ne
    have hn : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    have hpt (a b : s) : pin a ≠ tip b := fun he => ht b (he ▸ hp a)
    have hst (a b : s) : a.val ≠ tip b := fun he => ht b (he ▸ L.mem_single hs a.property)
    have hsp (a b : s) : a.val ≠ pin b := fun he => outside b (he ▸ a.property)
    have hpp := inj.ne ne
    have htt := hi.ne ne
    refine disjoint_left.mpr fun x hx hx' => ?_
    simp only [t, mem_insert, mem_singleton] at hx hx'
    grind
  let T : Requests M s := ⟨t, pin, fun i => (hv i).line, sep, fun i => by simp [t]⟩
  have land : ∀ i, ∃ g ∈ F.erase (single s), pin i ∈ L.region g := by
    intro i
    obtain ⟨g, hg, hx⟩ := mem_biUnion.mp (hp i)
    refine ⟨g, mem_erase.mpr ⟨?_, hg⟩, hx⟩
    rintro rfl
    rw [(L.single_eq _ hs).1] at hx
    exact outside i hx
  choose target hg hpin using land
  have place : T.Placement L s := by
    refine ⟨target, hg, hf, ?_⟩
    intro i g hgm x hx hx'
    obtain ⟨hne, hgm'⟩ := mem_erase.mp hgm
    change x ∈ t i at hx'
    simp only [t, mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact (hne (L.sep.elim hgm' hs fun hd =>
        disjoint_left.mp hd hx (L.sub hs i.property))).elim
    · exact ⟨rfl, L.sep.elim hgm' (mem_erase.mp (hg i)).2 fun hd =>
        disjoint_left.mp hd hx (hpin i)⟩
    · exact (ht i (L.mem_used hgm' hx)).elim
  have hk := T.gain hF hs place
  simp [Fintype.card_coe, hl.card] at hk

lemma repairs [Fintype α] (hF : Optimal M cutScore F) (hs : single s ∈ F) :
    ∃ a b : Finset α, a.card + b.card ≤ 2 ∧
      ∀ x ∈ s, ∀ z, L.Contact x z → x ∈ a ∨ z ∈ b := by
  let N := fun i : s => univ.filter (L.Contact i)
  have hn : ¬∀ I : Finset s, I.card ≤ (I.biUnion N).card := by
    intro hh
    obtain ⟨tip, hi, hc⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hh
    exact L.no_transversal hF hs tip hi fun i => (mem_filter.mp (hc i)).2
  obtain ⟨I, hI⟩ := not_forall.mp hn
  let a := I.image (fun i : s => i.val)
  have hsub : a ⊆ s := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact i.property
  have he : a.card = I.card := card_image_of_injective I Subtype.val_injective
  refine ⟨s \ a, I.biUnion N, ?_, ?_⟩
  · have hl : M.Line s := hF.valid _ hs
    have hle := card_le_card hsub
    rw [hl.card, he] at hle
    rw [card_sdiff_of_subset hsub, hl.card, he]
    omega
  · intro x hx z hz
    by_cases h : x ∈ a
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact Or.inr (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hz⟩⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hx, h⟩)

end TruthMines.Results.BinaryTuza.Layout

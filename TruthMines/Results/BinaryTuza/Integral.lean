module

public import TruthMines.Results.BinaryTuza.Counting
public import TruthMines.Results.BinaryTuza.CutCover

/-!
# Comparing the two covers

Use a larger of the two packings and a smaller of the two covers. The
deterministic score of the cut optimizer is at most that of the deterministic
optimizer, so it cancels when the estimates are added.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry Piece

variable {α : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α}

def Geometry.Packing (M : Geometry n α) (P : Finset (Finset α)) : Prop :=
  (∀ t ∈ P, M.Line t) ∧ (P : Set (Finset α)).PairwiseDisjoint id

lemma Good.packing {F : Family α} (hF : Good M F) :
    ∃ P, M.Packing P ∧ P.card = F.card := by
  choose! page hl hs using fun g hg => (hF.valid g hg).page
  have hd {g h : Piece α} (hg : g ∈ F) (hh : h ∈ F) (ne : g ≠ h) :
      Disjoint (page g) (page h) := (hF.sep hg hh ne).mono (hs _ hg) (hs _ hh)
  refine ⟨F.image page, ⟨?_, ?_⟩, card_image_iff.mpr ?_⟩
  · intro t ht
    obtain ⟨g, hg, rfl⟩ := mem_image.mp ht
    exact hl _ hg
  · intro s hs t ht ne
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hs
    obtain ⟨h, hh, rfl⟩ := mem_image.mp ht
    exact hd hg hh fun e => ne (congrArg _ e)
  · intro g hg h hh eq
    by_contra hn
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (page g).card by rw [(hl _ hg).card]; decide)
    exact disjoint_left.mp (hd hg hh hn) hx (eq ▸ hx)

/-- An integral cover and a disjoint packing of triangles on the column
indices. Columns may repeat, including on different pages of one book. -/
theorem Geometry.integral [Fintype α] (M : Geometry n α) :
    ∃ P C, M.Packing P ∧ M.Covers C ∧ 3 * C.card ≤ 8 * P.card := by
  obtain ⟨D, hD⟩ := exists_optimal M detScore
  obtain ⟨Q, hQ⟩ := exists_optimal M cutScore
  obtain ⟨d, hd, hdk⟩ := Deterministic.cover hD
  obtain ⟨q, hq, hqk⟩ := Layout.cover hQ
  have hs : (∑ g ∈ Q, detScore g) ≤ ∑ g ∈ D, detScore g := hD.best _ hQ.toGood
  have hp : ∃ P, M.Packing P ∧ D.card ≤ P.card ∧ Q.card ≤ P.card := by
    rcases le_total D.card Q.card with h | h
    · obtain ⟨P, hP, he⟩ := hQ.toGood.packing
      exact ⟨P, hP, by omega⟩
    · obtain ⟨P, hP, he⟩ := hD.toGood.packing
      exact ⟨P, hP, by omega⟩
  obtain ⟨P, hP, hpd, hpq⟩ := hp
  rcases le_total d.card q.card with h | h
  · exact ⟨P, d, hP, hd, by omega⟩
  · exact ⟨P, q, hP, hq, by omega⟩

end TruthMines.Results.BinaryTuza

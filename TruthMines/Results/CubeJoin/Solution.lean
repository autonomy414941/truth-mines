module

public import TruthMines.Results.CubeJoin.Statement
import TruthMines.Results.CubeJoin.Messages

/-!
# Unlabeled compression becomes optimal after joining with a full cube

An affirmative answer to the last open question of Pálvölgyi and Tardos,
*Unlabeled Compression Schemes Exceeding the VC-dimension* (arXiv:1811.12471,
p. 8). Five times the size of the original domain suffices.
-/

namespace TruthMines.Results.CubeJoin

open Finset

section Helpers

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (F : Finset (Finset X)) (code : Request X Y → Finset Y)

/-- S is the original sample domain, P its positives, E the complement
of the observed cube positives. In the exceptional case omit additional
cube coordinates according to the matching. -/
private noncomputable def pack (S P : Finset X) (E : Finset Y) : Finset (X ⊕ Y) :=
  if h : E.card < Fintype.card X ∧ F.vcDim < P.card then
    P.disjSum (code ⟨(P, E), h.1⟩)ᶜ
  else
    (marks S P (mask F (entry code E).1)).disjSum Eᶜ

/-- Only cube positives are ever transmitted on the right, and their
entire set is recovered. On the left we recover the labels throughout S. -/
private theorem pack_spec (hi : Function.Injective code)
    (hc : ∀ p, p.val.2 ⊆ code p ∧ Fintype.card X ≤ (code p).card)
    (S : Finset X) {f : Finset X} (hf : f ∈ F) (E : Finset Y) :
    let t := pack F code S (S ∩ f) E
    t ⊆ S.disjSum Eᶜ ∧ t.card ≤ F.vcDim + Fintype.card Y ∧
      S ∩ (unpack F code t).toLeft = S ∩ f ∧ (unpack F code t).toRight = Eᶜ := by
  dsimp only [pack]
  split
  · rename_i h
    let p : Request X Y := ⟨(S ∩ f, E), h.1⟩
    have he : unpack F code ((S ∩ f).disjSum (code p)ᶜ) = (S ∩ f).disjSum Eᶜ :=
      unpack_reserved F code hi p h.2
    rw [he, toLeft_disjSum, toRight_disjSum, card_disjSum]
    refine ⟨disjSum_mono inter_subset_left (compl_subset_compl.2 (hc p).1), ?_, by simp, rfl⟩
    have h₁ := (card_le_univ (S ∩ f)).trans (hc p).2
    have h₂ := card_add_card_compl (code p)
    exact (Nat.add_le_add_right h₁ _).trans (h₂.trans_le (Nat.le_add_left _ _))
  · rename_i h
    rw [unpack_ordinary F code hf S E, toLeft_disjSum, toRight_disjSum, card_disjSum]
    refine ⟨disjSum_mono inter_subset_left (Subset.refl _), ?_, marks_correct S f _, rfl⟩
    by_cases hsmall : E.card < Fintype.card X
    · have hp : (S ∩ f).card ≤ F.vcDim := le_of_not_gt fun h' => h ⟨hsmall, h'⟩
      rw [entry_small code hc E hsmall]
      simp only [mask_empty, marks_empty]
      exact Nat.add_le_add hp (card_le_univ _)
    · have h₁ := card_le_univ (marks S (S ∩ f) (mask F (entry code E).1))
      have h₂ := card_add_card_compl E
      omega

/-- A single encoder and decoder work on all restrictions of all rows. -/
private theorem compressible_cubeJoin (hk : 5 * Fintype.card X ≤ Fintype.card Y) :
    Compressible (cubeJoin F Y) (F.vcDim + Fintype.card Y) := by
  obtain ⟨c, hi, hc⟩ := exists_code hk
  refine ⟨fun S P => pack F c S.toLeft P.toLeft P.toRightᶜ, unpack F c, ?_⟩
  intro S f hf
  let W := S.toRight ∩ f.toRight
  have hw : W ⊆ S.toRight := inter_subset_left
  have h := pack_spec F c hi hc S.toLeft (mem_cubeJoin.1 hf) Wᶜ
  dsimp only
  rw [split_trace S f, toLeft_disjSum, toRight_disjSum]
  obtain ⟨hs, hn, hl, hr⟩ := h
  rw [compl_compl] at hs hr
  refine ⟨hs.trans (disjSum_subset.2 ⟨Subset.refl _, hw⟩), hn, ?_⟩
  rw [split_trace, hl, hr, inter_eq_right.2 hw]

end Helpers

/-- Every nonempty binary class on m sites admits an optimal unlabeled
compression scheme after joining with a full k-cube, for every k ≥ 5m. -/
public theorem ucs_cubeJoin.{u, v} : Claim.ucs_cubeJoin.{u, v} := by
  intro X Y _ _ _ _ F hF hk
  apply le_antisymm (compressible_cubeJoin F hk).ucs_le
  rw [← vcDim_cubeJoin hF Y]
  exact vcDim_le_ucs _

/-- The existential form asked by Pálvölgyi and Tardos. This includes
the empty class with the convention that its VC dimension is zero. -/
public theorem exists_cube_exact.{u} : Claim.exists_cube_exact.{u} := by
  intro X _ _ F
  by_cases hF : F.Nonempty
  · refine ⟨5 * Fintype.card X, ?_⟩
    simpa using ucs_cubeJoin (Y := Fin (5 * Fintype.card X)) hF (by simp)
  · rw [not_nonempty_iff_eq_empty.1 hF]
    refine ⟨0, ?_⟩
    have hz : (∅ : Finset (Finset X)).vcDim = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro S h
      obtain ⟨f, hf, _⟩ := (mem_shatterer.1 h) (empty_subset S)
      exact (notMem_empty _ hf).elim
    rw [hz, Nat.add_zero]
    apply Nat.eq_zero_of_le_zero
    apply Compressible.ucs_le
    exact ⟨fun _ _ => ∅, id, fun _ _ hf => (notMem_empty _ (mem_cubeJoin.1 hf)).elim⟩

end TruthMines.Results.CubeJoin

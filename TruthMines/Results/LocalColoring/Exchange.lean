module

public import TruthMines.Results.LocalColoring.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Maximizing a set with colorable incident edges

For a fixed vertex set W, maximize A inside W subject to all edges of W
incident to A having a common (a+1)-coloring. This costs at most a colors
in passing to the complement. A change of coloring across a cut can lose
vertices on either of the two layers touching the cut. A cyclic shift saves
at least one (a+1)-st of their combined population in A.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.LocalColoring

variable {V : Type*} {G : SimpleGraph V} {W A : Finset V} {a s r j : ℕ} {b : V → Fin (a+1)}

/-- Only edges of W touching A must be properly colored. -/
def ProperAt (G : SimpleGraph V) (W A : Finset V) (b : V → Fin (a+1)) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → u ∈ A → v ∈ W → b u ≠ b v

structure Largest (G : SimpleGraph V) (W A : Finset V) (b : V → Fin (a+1)) : Prop where
  sub : A ⊆ W
  valid : ProperAt G W A b
  largest : ∀ (T : Finset V) (g : V → Fin (a+1)), T ⊆ W → ProperAt G W T g → T.card ≤ A.card

theorem exists_largest (G : SimpleGraph V) (W : Finset V) (a : ℕ) :
    ∃ (A : Finset V) (b : V → Fin (a+1)), Largest G W A b := by
  let L := W.powerset.filter fun T ↦ ∃ b : V → Fin (a+1), ProperAt G W T b
  have hn : L.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ ↦ 0,
      fun u _ _ hu ↦ (notMem_empty u hu).elim⟩⟩
  obtain ⟨A, ha, hmax⟩ := L.exists_max_image card hn
  obtain ⟨hs, b, hb⟩ := mem_filter.mp ha
  exact ⟨A, b, mem_powerset.mp hs, hb, fun T g ht hg ↦
    hmax T (mem_filter.mpr ⟨mem_powerset.mpr ht, g, hg⟩)⟩

/-- Absorb one independent class of the complement into the palette for A. -/
theorem Largest.remainder (h : Largest G W A b) (hw : ¬ Paint G W (s+a)) :
    ¬ Paint G (W \ A) s := by
  rintro ⟨f, hf⟩
  let use (v : V) := v ∈ A ∨ (f v).val = 0
  let g (v : V) : Fin (s+a+1) :=
    if use v then ⟨(b v).val, by omega⟩ else ⟨a + (f v).val, by omega⟩
  apply hw
  refine ⟨g, ?_⟩
  intro u v e hu hv he
  have hi (hu' : u ∉ A) (hv' : v ∉ A) : (f u).val ≠ (f v).val :=
    fun h' ↦ hf e (mem_sdiff.mpr ⟨hu, hu'⟩) (mem_sdiff.mpr ⟨hv, hv'⟩) (Fin.ext h')
  have hj (h' : u ∈ A ∨ v ∈ A) : (b u).val ≠ (b v).val := by
    rcases h' with h' | h'
    · exact fun he' ↦ h.valid e h' hv (Fin.ext he')
    · exact fun he' ↦ h.valid e.symm h' hu (Fin.ext he'.symm)
  have he' := congrArg Fin.val he
  unfold g use at he'
  split_ifs at he' <;> simp only at he' <;> grind

/-- Rotate a local coloring to agree with the old one on a largest fiber. -/
private theorem match_colors (L : Finset V) (f b : V → Fin (a+1)) :
    ∃ t, (a+1)*(L.filter fun v ↦ f v + t ≠ b v).card ≤ a*L.card := by
  let F (v : V) := b v - f v
  let size (t : Fin (a+1)) := (L.filter fun v ↦ F v = t).card
  obtain ⟨t, _, ht⟩ := univ.exists_max_image size univ_nonempty
  have h₁ : L.card ≤ (a+1)*size t := by
    calc
      _ = ∑ i : Fin (a+1), size i := card_eq_sum_card_fiberwise
        (f := F) (s := L) (t := univ) (fun _ _ ↦ mem_univ _)
      _ ≤ ∑ _i : Fin (a+1), size t := sum_le_sum ht
      _ = _ := by simp
  have he : L.filter (fun v ↦ f v + t ≠ b v) = L.filter (fun v ↦ ¬(F v = t)) := by
    ext v
    simp only [mem_filter, ne_eq, F, sub_eq_iff_eq_add, add_comm t, eq_comm (a := b v)]
  refine ⟨t, ?_⟩
  rw [he]
  have h₂ : size t + (L.filter (fun v ↦ ¬(F v = t))).card = L.card :=
    L.card_filter_add_card_filter_not _
  nlinarith only [h₁, congrArg (fun n ↦ (a+1)*n) h₂]

variable [Fintype V] {x : V}

private theorem Largest.change (h : Largest G W A b) (x : V) (j : ℕ)
    (f : V → Fin (a+1)) (hf : ∀ ⦃u v⦄, G.Adj u v → u ∈ ball G x (j+1) → f u ≠ f v) :
    ((W \ A) ∩ ball G x j).card ≤
    (((A ∩ ball G x (j+2)) \ (A ∩ ball G x j)).filter fun v ↦ f v ≠ b v).card := by
  let D := ((A ∩ ball G x (j+2)) \ (A ∩ ball G x j)).filter fun v ↦ f v ≠ b v
  let I := (W \ A) ∩ ball G x j
  let g (v : V) := if v ∈ ball G x (j+1) then f v else b v
  have hmatch {u : V} (hu : u ∈ A) (hd : u ∉ D)
      (hin : u ∈ ball G x (j+2)) (hout : u ∉ ball G x j) : f u = b u :=
    by_contra fun hn ↦ hd (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨hu, hin⟩, fun h' ↦ hout (mem_inter.mp h').2⟩, hn⟩)
  have h₁ : ball G x j ⊆ ball G x (j+1) := ball_mono _ _ (by omega)
  have h₂ : ball G x (j+1) ⊆ ball G x (j+2) := ball_mono _ _ (by omega)
  have hg : ProperAt G W ((A \ D) ∪ I) g := by
    intro u v e hu hv
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨ha, hd⟩ := mem_sdiff.mp hu
      unfold g
      split_ifs with h₃ h₄ h₄
      · exact hf e h₃
      · rw [hmatch ha hd (h₂ h₃) (fun h' ↦ h₄ (step e h'))]
        exact h.valid e ha hv
      · rw [← hmatch ha hd (step e.symm h₄) (fun h' ↦ h₃ (h₁ h'))]
        exact (hf e.symm h₄).symm
      · exact h.valid e ha hv
    · have h₃ := (mem_inter.mp hu).2
      simpa only [g, ite_eq_left (h₁ h₃), ite_eq_left (step e h₃)] using hf e (h₁ h₃)
  have hw : (A \ D) ∪ I ⊆ W := union_subset (sdiff_subset.trans h.sub)
    (inter_subset_left.trans sdiff_subset)
  have hs : D ⊆ A := (filter_subset _ _).trans (sdiff_subset.trans inter_subset_left)
  have hdis : Disjoint (A \ D) I := disjoint_left.mpr fun _ hu hi ↦
    (mem_sdiff.mp (mem_inter.mp hi).1).2 (mem_sdiff.mp hu).1
  have hn := h.largest _ _ hw hg
  rw [card_union_of_disjoint hdis] at hn
  exact Nat.le_of_add_le_add_left (hn.trans_eq (card_sdiff_add_card_eq_card hs).symm)

theorem Largest.two_layers (h : Largest G W A b) (hl : Local G a r)
    (x : V) (hj : j+2 ≤ r) :
    (a+1)*((W \ A) ∩ ball G x j).card ≤
      a*((A ∩ ball G x (j+2)) \ (A ∩ ball G x j)).card := by
  obtain ⟨f, hf⟩ := hl x (j+1) hj
  obtain ⟨t, ht⟩ := match_colors ((A ∩ ball G x (j+2)) \ (A ∩ ball G x j)) f b
  apply le_trans _ ht
  apply Nat.mul_le_mul_left
  apply h.change x j (fun v ↦ f v + t)
  intro u v e hu
  simpa using hf e hu

end TruthMines.Results.LocalColoring

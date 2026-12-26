module

public import TruthMines.Results.SignedBall.Projections

/-!
# Projection onto a coordinate block

Use the trace count for extremal families to pass to an injectively
indexed set of coordinates. The pulled back class remains extremal.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset SignedBall

variable {X W : Type} [Fintype X] [DecidableEq X] [DecidableEq W]
    {D : Finset (Finset W)} {s : Finset X} {e : X ↪ W}

def pull (e : X ↪ W) (u : Finset W) : Finset X := univ.filter fun x => e x ∈ u

def project (e : X ↪ W) (D : Finset (Finset W)) := D.image (pull e)

omit [DecidableEq X] in
@[simp] theorem mem_pull {x : X} {t : Finset W} : x ∈ pull e t ↔ e x ∈ t := by simp [pull]

omit [DecidableEq X] in
private theorem pull_map (e : X ↪ W) (u : Finset W) :
    (pull e u).map e = univ.map e ∩ u := by
  ext i
  simp only [mem_map,mem_pull,mem_inter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,hx⟩
  rintro ⟨⟨x,rfl⟩,hx⟩
  exact ⟨x,hx,rfl⟩

theorem shatter_project (h : (project e D).Shatters s) : D.Shatters (s.map e) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := subset_map_iff.mp ht
  obtain ⟨v,hv,he⟩ := h hu
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  refine ⟨w,hw,?_⟩
  rw [← he, map_inter, pull_map, ← inter_assoc, inter_eq_left.mpr
    (map_subset_map.mpr (subset_univ _))]

theorem vc_project (e : X ↪ W) (D : Finset (Finset W)) : (project e D).vcDim ≤ D.vcDim := by
  apply Finset.sup_le
  intro t ht
  simpa only [card_map] using (shatter_project (mem_shatterer.mp ht)).card_le_vcDim

theorem project_extremal [Fintype W] (e : X ↪ W) (hd : D.card = D.shatterer.card) :
    (project e D).card = (project e D).shatterer.card := by
  let A := univ.map e
  have he : traces D A = (project e D).image (map e) := by
    unfold project
    rw [image_image]
    simp only [traces, A, Function.comp_def, pull_map]
  apply le_antisymm (card_le_card_shatterer _)
  calc
    _ ≤ (A.powerset.filter fun t => t ∈ D.shatterer).card := by
      apply card_le_card_of_injOn (map e) _ (map_injective e).injOn
      intro t ht
      exact mem_filter.mpr ⟨mem_powerset.mpr (map_subset_map.mpr (subset_univ _)),
        mem_shatterer.mpr (shatter_project (mem_shatterer.mp ht))⟩
    _ = _ := by rw [← trace_count hd, he, card_image_of_injective _ (map_injective e)]

end TruthMines.Results.PartialCubeGap

module

public import TruthMines.Results.PartialCubeGap.Projection
public import TruthMines.Results.PartialCubeGap.Seed
public import TruthMines.Results.ExtremalEmbedding.Reduction

/-!
# An unrestricted set of labels adds to the completion cost

If an extremal class realizes every seed row together with arbitrary
labels on a set S, pass to upper endpoints of edges in one free direction
at a time. On any fixed face where both labels occur, extremality gives
such an edge. The final projection is an extremal extension of the seed.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap

open Finset SignedBall AmpleObstruction ExtremalEmbedding
open scoped FinsetFamily

variable {W : Type} [DecidableEq W] {D : Finset (Finset W)} {i : W}

private theorem has_edge (hd : D.card = D.shatterer.card) {x y : Finset W}
    (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ x) (hn : i ∉ y) : (edges i D).Nonempty := by
  have eq : (𝓓 i D).shatterer = D.shatterer := by
    apply eq_of_subset_of_card_le (shatterer_compress_subset_shatterer i D)
    rw [← hd, ← Down.card_compression i D]
    exact card_le_card_shatterer _
  have hs : {i} ∈ D.shatterer := by
    apply mem_shatterer.mpr
    intro t ht
    rcases subset_singleton_iff.mp ht with rfl | rfl
    · exact ⟨y,hy,by simp [hn]⟩
    exact ⟨x,hx,inter_eq_left.mpr (singleton_subset_iff.mpr hi)⟩
  rw [← eq] at hs
  obtain ⟨u,hu,hu'⟩ := (mem_shatterer.mp hs).exists_superset
  exact ⟨u,mem_filter.mpr ⟨hu, singleton_subset_iff.mp hu'⟩⟩

def FreeSeed (D : Finset (Finset W)) (e : Bit ↪ W) (s : Finset W) : Prop :=
  ∀ b ∈ seed, ∀ z : Finset W, ∃ t ∈ D,
    (∀ x, e x ∈ t ↔ x ∈ b) ∧ ∀ j ∈ s, j ∈ t ↔ j ∈ z

variable [Fintype W] {s : Finset W} {e : Bit ↪ W}

private theorem strip (hd : D.card = D.shatterer.card) (hi : i ∉ s)
    (h : FreeSeed D e (insert i s)) : FreeSeed (edges i D) e s := by
  intro b hb z
  obtain ⟨x,hx,hxb,hxz⟩ := h b hb (insert i z)
  obtain ⟨y,hy,hyb,hyz⟩ := h b hb (z.erase i)
  let T := s ∪ univ.map e
  have xi : i ∈ x := (hxz i (mem_insert_self ..)).mpr (mem_insert_self ..)
  have yi : i ∉ y := fun h' => notMem_erase i z ((hyz i (mem_insert_self ..)).mp h')
  have lab (j) (hj : j ∈ s) : j ∈ x ↔ j ∈ z := by
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simpa [ne] using hxz j (mem_insert_of_mem hj)
  have fy : y ∈ face D Tᶜ x := by
    refine mem_face.mpr ⟨hy, fun j hj => ?_⟩
    rcases mem_union.mp (notMem_compl.mp hj) with hs | he
    · have ne : j ≠ i := fun e => hi (e ▸ hs)
      rw [lab j hs]
      simpa [ne] using hyz j (mem_insert_of_mem hs)
    obtain ⟨a,-,rfl⟩ := mem_map.mp he
    exact (hyb a).trans (hxb a).symm
  have fx : x ∈ face D Tᶜ x := mem_face.mpr ⟨hx,fun _ _ => Iff.rfl⟩
  obtain ⟨t,ht⟩ := has_edge (section_extremal hd _ _) fx fy xi yi
  obtain ⟨hit,h₁,h₂⟩ := mem_edges.mp ht
  obtain ⟨htD,hagree⟩ := mem_face.mp h₁
  refine ⟨t, mem_edges.mpr ⟨hit,htD,(mem_face.mp h₂).1⟩, fun a => ?_, fun j hj => ?_⟩
  · exact (hagree _ (notMem_compl.mpr (mem_union.mpr
      (.inr ((mem_map' e).mpr (mem_univ a)))))).trans (hxb a)
  exact (hagree _ (notMem_compl.mpr (mem_union.mpr (.inl hj)))).trans (lab j hj)

theorem free_cost (hd : D.card = D.shatterer.card) (h : FreeSeed D e s) :
    s.card + 4 ≤ D.vcDim := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
    have sub : seed ⊆ project e D := by
      intro b hb
      obtain ⟨x,hx,he,-⟩ := h b hb ∅
      exact mem_image.mpr ⟨x,hx,by ext j; rw [mem_pull,he]⟩
    simpa using (seed_cost sub (project_extremal e hd)).trans (vc_project e D)
  | @insert i t hi ih =>
    have h' := strip hd hi h
    obtain ⟨x,hx,-⟩ := h' _ empty_seed ∅
    have hl := ih (extremal_edges hd i) h'
    have hv := vcDim_edges_lt (D := D) (i := i) ⟨x,hx⟩
    rw [card_insert_of_notMem hi]
    omega

end TruthMines.Results.PartialCubeGap

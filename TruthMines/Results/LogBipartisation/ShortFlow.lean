module

public import TruthMines.Results.LogBipartisation.Width
public import TruthMines.Results.LogBipartisation.Potential

/-!
# Small support for a terminal flow

Project the graph onto the potential levels. Unit steps and projections
of used arcs suffice for all paths, giving cutwidth at most the value
plus one. A terminal cover then bounds the potential range.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*} {A B : Arcs V} {S T : Set V} {p : V → ℕ}
    {L r i k R : ℕ}

private def project (p : V → ℕ) (e : V × V) := (p e.1, p e.2)

private def levels (A : Arcs V) (p : V → ℕ) (L : ℕ) : Ordered.Edges :=
  ((range L).image fun i => (i, i+1)) ∪ (A.image (project p))

private lemma levels_width (hp : Pinned S T p L) (hc : Compatible B A p)
    (hb : Balanced A S T r) : Ordered.Width (levels A p L) (r+1) := by
  intro i
  have sub : Ordered.crossing (levels A p L) i ⊆
      insert (i,i+1) ((exits A (lower p i)).image (project p)) := by
    intro e he
    obtain ⟨he, h₁, h₂⟩ := mem_filter.mp he
    apply mem_insert.mpr
    rcases mem_union.mp he with h | h
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      dsimp at h₁ h₂
      rw [show j = i by omega]
      exact Or.inl rfl
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact Or.inr (mem_image.mpr
        ⟨a, mem_exits.mpr ⟨ha, h₁, not_le.mpr h₂⟩, rfl⟩)
  have he : (exits A (lower p i)).card ≤ r := by
    by_cases h : i < L
    · exact (used_at hp hc hb h).le
    · have h' : exits A (lower p i) = ∅ := by
        ext e
        have h'' : e.2 ∈ lower p i := (hp.bound _).trans (by omega)
        simp [h'']
      simp [h']
  exact (card_le_card sub).trans
    ((card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans he) _))

private lemma levels_step (hp : Pinned S T p L) (hc : Compatible B A p)
    {x y : V} (he : (x,y) ∈ B) (h : p x < p y) :
    (p x, p y) ∈ levels A p L := by
  by_cases ha : (x,y) ∈ A
  · exact mem_union_right _ (mem_image.mpr ⟨_, ha, rfl⟩)
  · have := hc.free he ha
    exact mem_union_left _ (mem_image.mpr
      ⟨p x, mem_range.mpr (h.trans_le (hp.bound _)), Prod.ext rfl (by dsimp; omega)⟩)

private lemma levels_cover (hp : Pinned S T p L) (hc : Compatible B A p)
    (hs : ∀ ⦃u v⦄, (u,v) ∈ B → (v,u) ∈ B) {v : V}
    (h : Near (fun u v => (u,v) ∈ B) (· ∈ S ∪ T) R v) :
    p v ∈ Ordered.ball (levels A p L) 0 R ∪ Ordered.ball (levels A p L) L R := by
  simp only [mem_union, Ordered.mem_ball]
  induction R generalizing v with
  | zero =>
    rcases (show v ∈ S ∪ T from h) with h | h
    · exact Or.inl (.start (hp.low _ h).symm)
    · exact Or.inr (.start (hp.high _ h).symm)
  | succ R ih =>
    rcases h with h | ⟨u, hu, he⟩
    · exact (ih h).imp (fun a => a.mono (by omega)) (fun a => a.mono (by omega))
    by_cases eq : p u = p v
    · rw [← eq]
      exact (ih hu).imp (fun a => a.mono (by omega)) (fun a => a.mono (by omega))
    have link : Ordered.link (levels A p L) (p u) (p v) := by
      unfold Ordered.link
      rcases lt_or_gt_of_ne eq with l | l
      · rw [min_eq_left l.le, max_eq_right l.le]
        exact levels_step hp hc he l
      · rw [min_eq_right l.le, max_eq_left l.le]
        exact levels_step hp hc (hs he) l
    exact (ih hu).imp (fun h => h.step link) (fun h => h.step link)

private lemma support_bound (hp : Pinned S T p L) (hc : Compatible B A p)
    (hb : Balanced A S T r) : A.card ≤ L*r := by
  have sub : A ⊆ (range L).biUnion fun i => exits A (lower p i) := by
    intro e he
    have hl := (hc.used he).2
    exact mem_biUnion.mpr ⟨p e.1, mem_range.mpr (hl.trans_le (hp.bound _)),
      mem_exits.mpr ⟨he, le_refl (p e.1), not_le.mpr hl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl (g := fun _ => r) (fun i hi => used_at hp hc hb (mem_range.mp hi))]
  simp

/-- A certificate for a cut lower bound with bounded support. -/
theorem short_flow [Fintype V] (hm : CutBound B S T k)
    (hs : ∀ ⦃u v⦄, (u,v) ∈ B → (v,u) ∈ B)
    (hr : ∀ v ∈ endpoints B, Near (fun u v => (u,v) ∈ B) (· ∈ S ∪ T) R v) :
    ∃ A ⊆ B, A.card ≤ 2 * 4^(R+(k+1)) * k ∧ CutBound A S T k := by
  obtain ⟨A, p, L, hp, hc, hb, ho⟩ := flow hm
  let E := levels A p L
  have sub : range L ⊆ Ordered.ball E 0 R ∪ Ordered.ball E L R := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := ho i (mem_range.mp hi)
    exact levels_cover hp hc hs (hr v hv)
  have hw := levels_width hp hc hb
  have hl := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (Ordered.ball_bound hw 0 R) (Ordered.ball_bound hw L R)))
  rw [card_range, ← two_mul] at hl
  refine ⟨A, fun _ he => (hc.used he).1,
    (support_bound hp hc hb).trans (Nat.mul_le_mul_right k hl), ?_⟩
  intro U hu
  have h := net_le A U
  rw [hb U hu] at h
  exact_mod_cast h

end TruthMines.Results.LogBipartisation

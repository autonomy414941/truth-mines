module

public import TruthMines.Results.RuskaiAudenaert.Radial

/-!
# Descending connectedness by one rank level

Any closed separation of the lower level extends to a closed separation
of the next level by filling the chords within each side. At a new point
the endpoints of all chords through it lie in a connected set of the
lower level. At an old point the entire chord stays in the lower level.
-/

@[expose] public section

namespace TruthMines.Results.RuskaiAudenaert
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chords (A : Set E) : Set E :=
  {x | ∃ u ∈ A, ∃ v ∈ A, x ∈ segment ℝ u v}

private theorem sub_chords (A : Set E) : A ⊆ chords A := fun x hx =>
  ⟨x, hx, x, hx, left_mem_segment _ _ _⟩

private theorem compact_chords {A : Set E} (ha : IsCompact A) : IsCompact (chords A) := by
  let f (z : ℝ × E × E) := (1-z.1) • z.2.1 + z.1 • z.2.2
  have eq : chords A = f '' (Icc 0 1 ×ˢ A ×ˢ A) := by
    ext x
    constructor
    · rintro ⟨u, hu, v, hv, hx⟩
      rw [segment_eq_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨(t,u,v), ⟨ht, hu, hv⟩, rfl⟩
    · rintro ⟨⟨t,u,v⟩, ⟨ht, hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩⟩
  rw [eq]
  exact (isCompact_Icc.prod (ha.prod ha)).image (by unfold f; fun_prop)

private theorem open_chord {A : Set E} {x : E} (hx : x ∈ chords A) :
    ∃ u ∈ A, ∃ v ∈ A, x ∈ openSegment ℝ u v := by
  by_cases ha : x ∈ A
  · exact ⟨x, ha, x, ha, by simp⟩
  obtain ⟨u, hu, v, hv, h⟩ := hx
  exact ⟨u, hu, v, hv, mem_openSegment_of_ne_left_right
    (fun e => ha (e ▸ hu)) (fun e => ha (e ▸ hv)) h⟩

/-- At each new point a connected subset Y contains at least one endpoint
of any chord from the old level and itself supplies a chord. -/
def Linked (L : Set E) (x : E) : Prop :=
  ∃ Y ⊆ L, IsPreconnected Y ∧ x ∈ chords Y ∧
    ∀ u ∈ L, ∀ v ∈ L, x ∈ openSegment ℝ u v → u ∈ Y

private theorem old_point {L : Set E} {x : E} (hx : x ∈ L)
    (low : ∀ u ∈ L, ∀ v ∈ L, x ∈ openSegment ℝ u v → segment ℝ u v ⊆ L)
    (U V : Set E) (hu : IsClosed U) (hv : IsClosed V) (hl : L ⊆ U ∪ V)
    (sep : ¬ (L ∩ (U ∩ V)).Nonempty) (h : x ∈ chords (L ∩ U)) : x ∈ U := by
  by_contra hn
  obtain ⟨u, ⟨ul, uu⟩, v, ⟨vl, _⟩, h⟩ := open_chord h
  have sub := low u ul v vl h
  have e := isPreconnected_closed_iff.mp (convex_segment u v (𝕜 := ℝ)).isPreconnected
    U V hu hv (sub.trans hl) ⟨u, left_mem_segment _ _ _, uu⟩
    ⟨x, openSegment_subset_segment _ _ _ h, (hl hx).resolve_left hn⟩
  obtain ⟨z, hz, hz'⟩ := e
  exact sep ⟨z, sub hz, hz'⟩

theorem connected_step {L H : Set E} (hc : IsCompact L) (sub : L ⊆ H)
    (high : IsConnected H)
    (low : ∀ x ∈ L, ∀ u ∈ L, ∀ v ∈ L, x ∈ openSegment ℝ u v → segment ℝ u v ⊆ L)
    (link : ∀ x ∈ H, x ∉ L → Linked L x) : IsConnected L := by
  constructor
  · obtain ⟨x, hx⟩ := high.nonempty
    by_cases h : x ∈ L
    · exact ⟨x, h⟩
    obtain ⟨Y, hy, _, ⟨u, hu, _⟩, _⟩ := link x hx h
    exact ⟨u, hy hu⟩
  apply isPreconnected_closed_iff.mpr
  intro U V hu hv hl lu lv
  by_contra sep
  have side {Y : Set E} (ys : Y ⊆ L) (yp : IsPreconnected Y) : Y ⊆ U ∨ Y ⊆ V := by
    by_cases h : Y ⊆ U
    · exact Or.inl h
    obtain ⟨a, ha, hna⟩ := not_subset.mp h
    right
    intro b hb
    by_contra hnb
    obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.mp yp U V hu hv (ys.trans hl)
      ⟨b, hb, (hl (ys hb)).resolve_right hnb⟩ ⟨a, ha, (hl (ys ha)).resolve_left hna⟩
    exact sep ⟨z, ys hz, hz'⟩
  have cover : H ⊆ chords (L ∩ U) ∪ chords (L ∩ V) := by
    intro x hx
    by_cases h : x ∈ L
    · exact (hl h).imp (fun e => sub_chords _ ⟨h, e⟩) (fun e => sub_chords _ ⟨h, e⟩)
    obtain ⟨Y, ys, yp, ⟨u, h₁, v, h₂, h₃⟩, _⟩ := link x hx h
    exact (side ys yp).imp
      (fun z => ⟨u, ⟨ys h₁, z h₁⟩, v, ⟨ys h₂, z h₂⟩, h₃⟩)
      (fun z => ⟨u, ⟨ys h₁, z h₁⟩, v, ⟨ys h₂, z h₂⟩, h₃⟩)
  obtain ⟨a, ha⟩ := lu
  obtain ⟨b, hb⟩ := lv
  obtain ⟨x, hx, xu, xv⟩ := isPreconnected_closed_iff.mp high.isPreconnected _ _
    (compact_chords (hc.inter_right hu)).isClosed (compact_chords (hc.inter_right hv)).isClosed
    cover ⟨a, sub ha.1, sub_chords _ ha⟩ ⟨b, sub hb.1, sub_chords _ hb⟩
  by_cases h : x ∈ L
  · apply sep
    refine ⟨x, h, old_point h (low x h) U V hu hv hl sep xu, ?_⟩
    exact old_point h (low x h) V U hv hu (by rwa [union_comm]) (by rwa [inter_comm V]) xv
  obtain ⟨Y, ys, yp, _, ye⟩ := link x hx h
  obtain ⟨u, ⟨ul, uu⟩, u', hu', e⟩ := open_chord xu
  obtain ⟨v, ⟨vl, vv⟩, v', hv', f⟩ := open_chord xv
  rcases side ys yp with c | c
  · exact sep ⟨v, vl, c (ye v vl v' hv'.1 f), vv⟩
  · exact sep ⟨u, ul, uu, c (ye u ul u' hu'.1 e)⟩

end TruthMines.Results.RuskaiAudenaert

module

public import TruthMines.Results.ShortLinkReconstruction.LivePhases
public import TruthMines.Results.ShortLinkReconstruction.SourceRim
public import TruthMines.Results.ShortLinkReconstruction.SplitNeighbors

/-!
# A blue link vertex has an alternating six-ring of rim vertices
-/

@[expose] public section

namespace TruthMines.Results.ShortLinkReconstruction

private def HexAlternating (f : Fin 6 → Bool) : Prop := ∀ i, f (i + 1) ≠ f i

private instance (f : Fin 6 → Bool) : Decidable (HexAlternating f) := by
  unfold HexAlternating
  infer_instance

private theorem hex_alternating_table : ∀ f : Fin 6 → Bool, HexAlternating f →
    ∀ i, f i = if i.val % 2 = 0 then f 0 else !(f 0) := by decide

private theorem hex_prev_next_distinct : ∀ i : Fin 6,
    i - 1 ≠ i ∧ i ≠ i + 1 ∧ i - 1 ≠ i + 1 ∧ i + 1 - 1 = i := by decide

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

/-- The ring around a zero edge starts at a chosen directed blue ridge.
Its rim alternates zero/live, and the six starting facets alternate their
bipartition bits. At every even step the two blue labels are exchanged
and the original vertex is fixed. -/
theorem blue_ring_coordinates {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (side : ↑S.facets → Bool) (hB : ∀ ⦃t s⦄, (facetGraph S.facets).Adj t s → side t ≠ side s)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (u b c : U) (hub : u ≠ b) (hcu : c ≠ u) (hcb : c ≠ b)
    (hBzero : edgeCarrier g {u,b} = ∅) (hCzero : edgeCarrier g {u,c} = ∅)
    {t s : ↑S.facets} (hAdj : (facetGraph S.facets).Adj t s)
    (hT : ({u,b,c} : Finset U) ⊆ t.val) (hS : ({u,b,c} : Finset U) ⊆ s.val) (hSide : side t = true) :
    ∃ (Q : Fin 6 ↪ ↑S.facets) (L : Fin 6 ↪ U),
      Q 0 = t ∧ Q 1 = s ∧ L 0 = c ∧
      (∀ i, (Q i).val = ({u,b} : Finset U) ∪ {L (i - 1), L i}) ∧
      (∀ i, L i ∉ ({u,b} : Finset U)) ∧
      (∀ z : ↑S.facets, z ∈ Set.range Q ↔ ({u,b} : Finset U) ⊆ z.val) ∧
      (∀ i, (edgeCarrier g {u,L i}).Nonempty ↔ i.val % 2 = 1) ∧
      (∀ i, side (Q i) = (if i.val % 2 = 0 then true else false)) ∧
      (∀ i, ∀ h₀ : u ∈ (Q i).val, ∀ h₁ : u ∈ (Q (i + 1)).val, i.val % 2 = 0 →
        (canonicalCorner g (Q i) ⟨u,h₀⟩).val = (canonicalCorner g (Q (i + 1)) ⟨u,h₁⟩).val) := by
  classical
  let e : Finset U := {u,b}
  have hec : e.card = 2 := by simp [e, hub]
  have heSub : e ⊆ ({u,b,c} : Finset U) := by
    intro x hx
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have heT : e ⊆ t.val := heSub.trans hT
  have heS : e ⊆ s.val := heSub.trans hS
  have he := tetra_pair_is_edge S t e hec heT
  have h6 : (incident S.facets e).card = 6 := by
    rcases hFS e he with h4 | h6
    · have h := marked_four_edge_carrier g e he h4
      simp [e, hBzero] at h
    · exact h6
  obtain ⟨Q, L, hQ0, hQ1, hR, hOut, hAdjQ, hScope⟩ := source_six_rim_start g e he h6 heT heS hAdj
  have hMemE (i : Fin 6) : e ⊆ (Q i).val := (hScope (Q i)).mp ⟨i, rfl⟩
  have hU (i : Fin 6) : u ∈ (Q i).val := hMemE i (by simp [e])
  have hBv (i : Fin 6) : b ∈ (Q i).val := hMemE i (by simp [e])
  have hRimMem (i : Fin 6) : L i ∈ (Q i).val := by rw [hR]; simp
  have hRimPrevMem (i : Fin 6) : L (i - 1) ∈ (Q i).val := by rw [hR]; simp
  have hRI (i : Fin 6) : (Q i).val ∩ (Q (i + 1)).val = e ∪ {L i} := by
    have hh := hex_prev_next_distinct i
    rw [hR, hR, hh.2.2.2]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hne : L (i - 1) ≠ L (i + 1) := fun h => hh.2.2.1 (L.injective h)
    constructor
    · intro H
      by_cases he : x ∈ e
      · exact Or.inl he
      · right
        rcases H.1 with he' | e₁ | e₂
        · exact (he he').elim
        · rcases H.2 with he' | e₃ | e₄
          · exact (he he').elim
          · exact e₃
          · exact (hne (e₁.symm.trans e₄)).elim
        · exact e₂
    · intro H
      exact H.elim (fun h => ⟨Or.inl h, Or.inl h⟩) (fun h => ⟨Or.inr (Or.inr h), Or.inr (Or.inl h)⟩)
  have hL0 : L 0 = c := by
    have h : c ∈ (Q 0).val ∩ (Q 1).val := by
      rw [hQ0, hQ1]
      exact Finset.mem_inter.mpr ⟨hT (by simp), hS (by simp)⟩
    have H0 := hRI 0
    change (Q 0).val ∩ (Q 1).val = e ∪ {L 0} at H0
    rw [H0, Finset.mem_union, Finset.mem_singleton] at h
    exact (h.resolve_left (by simp [e, hcu, hcb])).symm
  let red (i : Fin 6) : Bool := decide ((edgeCarrier g {u,L i}).Nonempty)
  have hNeU (i : Fin 6) : L i ≠ u := fun h => hOut i (h.symm ▸ (by simp [e] : u ∈ e))
  have hNeB (i : Fin 6) : L i ≠ b := fun h => hOut i (h.symm ▸ (by simp [e] : b ∈ e))
  have rAlt (i : Fin 6) : red (i + 1) ≠ red i := by
    obtain ⟨a, ha, hau, haLive, hA⟩ := split_corner_has_one_live g hFS (Q (i+1)) (hSplit _) u (hU _)
    have han : a ≠ b := fun e => (Finset.nonempty_iff_ne_empty.mp haLive) (e.symm ▸ hBzero)
    have hha : a = L i ∨ a = L (i + 1) := by
      rw [hR, (hex_prev_next_distinct i).2.2.2] at ha
      have hh := Finset.mem_union.mp ha
      rcases hh with h | h
      · exfalso
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at h
        exact h.elim hau han
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using h
    have hP : (edgeCarrier g {u,L i}).Nonempty ↔ L i = a :=
      hA _ (by rw [hR, (hex_prev_next_distinct i).2.2.2]; simp) (hNeU i)
    have hN : (edgeCarrier g {u,L (i+1)}).Nonempty ↔ L (i+1) = a :=
      hA _ (hRimMem _) (hNeU _)
    have hne : L i ≠ L (i+1) := fun h => (hex_prev_next_distinct i).2.1 (L.injective h)
    rcases hha with h | h
    · have hY := hP.mpr h.symm
      have hNo : ¬ (edgeCarrier g {u,L (i+1)}).Nonempty := fun hh => hne (h.symm.trans (hN.mp hh).symm)
      simp [red, hY, hNo]
    · have hY := hN.mpr h.symm
      have hNo : ¬ (edgeCarrier g {u,L i}).Nonempty := fun hh => hne ((hP.mp hh).trans h)
      simp [red, hY, hNo]
  have r0 : red 0 = false := by simp [red, hL0, hCzero]
  have rParity (i : Fin 6) : (edgeCarrier g {u,L i}).Nonempty ↔ i.val % 2 = 1 := by
    have h := hex_alternating_table red rAlt i
    rw [r0] at h
    by_cases hp : i.val % 2 = 0
    · have hn : ¬ (edgeCarrier g {u,L i}).Nonempty := by simpa [red, hp] using h
      simp [hp, hn]
    · have hh : i.val % 2 = 1 := by omega
      have hm : (edgeCarrier g {u,L i}).Nonempty := by simpa [red, hp] using h
      simp [hh, hm]
  have sParity (i : Fin 6) : side (Q i) = if i.val % 2 = 0 then true else false := by
    have h := hex_alternating_table (side ∘ Q) (fun i => (hB (hAdjQ i)).symm) i
    simpa [Function.comp_def, hQ0, hSide] using h
  refine ⟨Q,L,hQ0,hQ1,hL0,hR,hOut,hScope,rParity,sParity,?_⟩
  intro i h₀ h₁ hp
  have hZi : edgeCarrier g {u,L i} = ∅ := by
    by_contra h
    have h1 := (rParity i).mp (Finset.nonempty_iff_ne_empty.mpr h)
    omega
  have hiS : L i ∈ (Q (i+1)).val := by rw [hR, (hex_prev_next_distinct i).2.2.2]; simp
  obtain ⟨_, _, _, _, _, _, hLive, _⟩ := split_corner_two_zero g hFS (Q i) (hSplit (Q i))
    u b (L i) h₀ (hBv i) (hRimMem i) hub.symm (hNeU i) (hNeB i).symm hBzero hZi
  have hR' : (Q i).val ∩ (Q (i+1)).val = {b,L i,u} := by
    rw [hRI]
    ext x
    simp only [e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact (majority_transposition g hFS ⟨side,hB⟩ (hAdjQ i) b (L i) u hR'
    (hNeB i).symm hub.symm (hNeU i) hLive (by rwa [Finset.pair_comm])
    (hBv i) (hBv (i+1)) (hRimMem i) hiS h₀ h₁).2.2


end TruthMines.Results.ShortLinkReconstruction

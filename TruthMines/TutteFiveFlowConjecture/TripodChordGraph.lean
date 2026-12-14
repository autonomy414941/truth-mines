import TruthMines.TutteFiveFlowConjecture.TwoEdgeCutCubicSmoothing
import TruthMines.TutteFiveFlowConjecture.ThreeEdgeCutReduction
import TruthMines.TutteFiveFlowConjecture.CubicCutParity

/-!
# Tripod-and-Chord `5`-Cut Cubic Completion: Endpoint Disjointness, Bridgelessness, and Paired Flows

For any `5`-edge cut `cutEdges G S = {eₐ, e_b, e₂, e₃, e₄}` of a finite loopless cubic multigraph
`G` and any two distinct cut edges `eₐ ≠ e_b` in `cutEdges G S`, defines the `(|S| + 1)`-vertex
**tripod-and-chord cubic completion** `tripodChord G S eₐ e_b uₐ u_b` on
`ContractOutVerts S = Option {u : V // u ∈ S}` and proves:

1. `fiveCutEnd_ne_of_cyclicallyFiveConnected`: all `5` edges of any cyclic `5`-edge cut in a
   cyclically `5`-edge-connected, quasi-`4`-edge-connected loopless cubic graph of girth `≥ 5` have
   pairwise distinct `S`-endpoints.
2. `isLooplessCubic_tripodChord`: `IsLooplessCubic (tripodChord G S eₐ e_b uₐ u_b)`.
3. `isBridgeless_tripodChord`: `IsBridgeless (tripodChord G S eₐ e_b uₐ u_b)`.
4. `exists_paired_zmod5_flow_of_tripodChord`: any nowhere-zero `5`-flow on `tripodChord` lifts to a
   nowhere-zero `(ZMod 5)`-circulation `φ` on `contractOutside G S` with
   `outFromVertex (contractOutside G S) none φ eₐ' + outFromVertex (contractOutside G S) none φ e_b' = 0`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Edge type of `tripodChord G S eₐ e_b`: `some d` for edges of `contractOutside G S` other than
`{eₐ, e_b}`, and `none` for the chord between `some uₐ` and `some u_b`. -/
abbrev TripodChordEdges {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (eₐ e_b : E) : Type :=
  Option {d : ContractOutEdges G S // d.1 ≠ eₐ ∧ d.1 ≠ e_b}

/-- The `(|S| + 1)`-vertex tripod-and-chord cubic completion of `S` across a `5`-edge cut, joining
`some uₐ` to `some u_b` by a chord `none` and routing the remaining `3` cut edges to `none`. -/
def tripodChord {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (eₐ e_b : E)
    (uₐ u_b : {u : V // u ∈ S}) :
    OrientedGraph (ContractOutVerts S) (TripodChordEdges G S eₐ e_b) where
  src
    | some d => (contractOutside G S).src d.1
    | none => some uₐ
  dst
    | some d => (contractOutside G S).dst d.1
    | none => some u_b

private lemma cutEdges_compl_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    cutEdges G (Finset.univ \ S) = cutEdges G S := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- On any cyclically `5`-edge-connected, quasi-`4`-edge-connected loopless cubic graph of girth
`≥ 5`, any two distinct edges of a cycle-separating `5`-edge cut `S` have distinct endpoints in `S`. -/
lemma fiveCutEnd_ne_of_cyclicallyFiveConnected
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    (hcubic : IsLooplessCubic G)
    (hg5 : HasGirthAtLeast G 5)
    (hquasi : ∀ X : Finset V, (cutEdges G X).card ≤ 3 → X.card ≤ 1 ∨ (Finset.univ \ X).card ≤ 1)
    (hcyc5 : IsCyclicallyKEdgeConnected G 5)
    {S : Finset V} (hcycS : ContainsCycleIn G S) (hcycT : ContainsCycleIn G (Finset.univ \ S))
    (hcard5 : (cutEdges G S).card = 5)
    {eₐ e_b : E} (ha_mem : eₐ ∈ cutEdges G S) (hb_mem : e_b ∈ cutEdges G S) (hab : eₐ ≠ e_b) :
    twoCutEnd G S eₐ ≠ twoCutEnd G S e_b := by
  classical
  intro heq_u
  set u := twoCutEnd G S eₐ
  have huS : u ∈ S := (twoCutEnd_spec ha_mem).1
  have ha_inc : eₐ ∈ incidentEdges G u := (mem_incidentEdges_twoCutEnd_iff ha_mem huS).mpr rfl
  have hb_inc : e_b ∈ incidentEdges G u := (mem_incidentEdges_twoCutEnd_iff hb_mem huS).mpr heq_u
  have h5_S : 5 ≤ S.card :=
    (containsCycleIn_iff_four_le_card_of_cutEdges_eq_five hcubic hg5 hcard5).2.1 hcycS
  have hcard5_T : (cutEdges G (Finset.univ \ S)).card = 5 := by
    rw [cutEdges_compl_eq]; exact hcard5
  have h5_T : 5 ≤ (Finset.univ \ S).card :=
    (containsCycleIn_iff_four_le_card_of_cutEdges_eq_five hcubic hg5 hcard5_T).2.1 hcycT
  set S' := S.erase u
  have hcard_S' : 4 ≤ S'.card := by
    rw [Finset.card_erase_of_mem huS]; omega
  have hcard_T' : 6 ≤ (Finset.univ \ S').card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S')
    have h3 : S'.card + 1 = S.card := Finset.card_erase_add_one huS
    omega
  have hsub_u : ({eₐ, e_b} : Finset E) ⊆ incidentEdges G u := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have hcard1 : (incidentEdges G u \ {eₐ, e_b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub_u,
      card_incidentEdges_of_isLooplessCubic hcubic u, Finset.card_pair hab]
  rcases Finset.card_eq_one.mp hcard1 with ⟨g, hg_eq⟩
  have hg_mem : g ∈ incidentEdges G u \ {eₐ, e_b} := hg_eq ▸ Finset.mem_singleton_self g
  rcases Finset.mem_sdiff.mp hg_mem with ⟨hg_inc, _⟩
  have hinc_eq : incidentEdges G u = {eₐ, e_b, g} := by
    ext d
    by_cases hdab : d ∈ ({eₐ, e_b} : Finset E)
    · have h1 := hsub_u hdab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdab ⊢
      tauto
    · constructor
      · intro hd
        have hdg : d = g := Finset.mem_singleton.mp (hg_eq ▸ Finset.mem_sdiff.mpr ⟨hd, hdab⟩)
        simp [hdg]
      · intro hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdab hd
        rcases hd with rfl | rfl | rfl
        · exact ha_inc
        · exact hb_inc
        · exact hg_inc
  have hnon_inc : ∀ d : E, d ∉ incidentEdges G u → (d ∈ cutEdges G S' ↔ d ∈ cutEdges G S) := by
    intro d hd_not
    have hnd : G.dst d ≠ u := fun h =>
      hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ d, Or.inl h⟩)
    have hns : G.src d ≠ u := fun h =>
      hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ d, Or.inr h⟩)
    simp [mem_cutEdges_iff, CrossesCut, S', Finset.mem_erase, hns, hnd]
  have ha_not_S' : eₐ ∉ cutEdges G S' := by
    rw [mem_cutEdges_iff]
    rcases (twoCutEnd_spec ha_mem).2 with ⟨hs, hd_not⟩ | ⟨hd, hs_not⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact (Finset.mem_erase.mp h1).1 hs
      · exact hd_not (Finset.erase_subset u S h2)
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hs_not (Finset.erase_subset u S h1)
      · exact (Finset.mem_erase.mp h2).1 hd
  have hb_not_S' : e_b ∉ cutEdges G S' := by
    rw [mem_cutEdges_iff]
    rcases (twoCutEnd_spec hb_mem).2 with ⟨hs, hd_not⟩ | ⟨hd, hs_not⟩
    · have hsu : G.src e_b = u := hs.trans heq_u.symm
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact (Finset.mem_erase.mp h1).1 hsu
      · exact hd_not (Finset.erase_subset u S h2)
    · have hdu : G.dst e_b = u := hd.trans heq_u.symm
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hs_not (Finset.erase_subset u S h1)
      · exact (Finset.mem_erase.mp h2).1 hdu
  have hsub_S' : cutEdges G S' ⊆ insert g (cutEdges G S \ {eₐ, e_b}) := by
    intro d hd
    by_cases hdi : d ∈ incidentEdges G u
    · rw [hinc_eq] at hdi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdi
      rcases hdi with hda | hdb | hdg
      · exact False.elim (ha_not_S' (hda ▸ hd))
      · exact False.elim (hb_not_S' (hdb ▸ hd))
      · rw [hdg]; exact Finset.mem_insert_self g _
    · have hdS : d ∈ cutEdges G S := (hnon_inc d hdi).mp hd
      have hd_ne : d ∉ ({eₐ, e_b} : Finset E) := fun h => hdi (hsub_u h)
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hdS, hd_ne⟩)
  have hcard_le4 : (cutEdges G S').card ≤ 4 := by
    have h1 := Finset.card_le_card hsub_S'
    have h2 := Finset.card_insert_le g (cutEdges G S \ {eₐ, e_b})
    have hab_sub : ({eₐ, e_b} : Finset E) ⊆ cutEdges G S := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> assumption
    have h3 : (cutEdges G S \ {eₐ, e_b}).card = 3 := by
      rw [Finset.card_sdiff_of_subset hab_sub, hcard5, Finset.card_pair hab]
    omega
  by_cases hle3 : (cutEdges G S').card ≤ 3
  · rcases hquasi S' hle3 with h | h <;> omega
  · have heq4 : (cutEdges G S').card = 4 := by omega
    have hcS' : ContainsCycleIn G S' :=
      (containsCycleIn_iff_three_le_card_of_cutEdges_eq_four hcubic hg5 heq4).1.mpr (by omega)
    have heq4_T : (cutEdges G (Finset.univ \ S')).card = 4 := by
      rw [cutEdges_compl_eq]; exact heq4
    have hcT' : ContainsCycleIn G (Finset.univ \ S') :=
      (containsCycleIn_iff_three_le_card_of_cutEdges_eq_four hcubic hg5 heq4_T).1.mpr (by omega)
    have hge5 := hcyc5 S' hcS' hcT'
    omega

/-- `tripodChord G S eₐ e_b uₐ u_b` is loopless cubic whenever `G` is loopless cubic,
`cutEdges G S = {eₐ, e_b, e₂, e₃, e₄}` consists of `5` distinct edges, and `uₐ ≠ u_b` are the
`S`-endpoints of `eₐ` and `e_b`. -/
theorem isLooplessCubic_tripodChord
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) {S : Finset V}
    {eₐ e_b e₂ e₃ e₄ : E}
    (_hab : eₐ ≠ e_b) (ha2 : eₐ ≠ e₂) (ha3 : eₐ ≠ e₃) (ha4 : eₐ ≠ e₄)
    (hb2 : e_b ≠ e₂) (hb3 : e_b ≠ e₃) (hb4 : e_b ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (hcut : cutEdges G S = {eₐ, e_b, e₂, e₃, e₄})
    {uₐ u_b : {u : V // u ∈ S}}
    (hua : uₐ.1 = twoCutEnd G S eₐ) (hub : u_b.1 = twoCutEnd G S e_b)
    (hu_ne : uₐ ≠ u_b) :
    IsLooplessCubic (tripodChord G S eₐ e_b uₐ u_b) := by
  set H := tripodChord G S eₐ e_b uₐ u_b
  have ha_cut : eₐ ∈ cutEdges G S := hcut ▸ by simp
  have hb_cut : e_b ∈ cutEdges G S := hcut ▸ by simp
  refine ⟨fun x => ?_, fun w => ?_⟩
  · cases x with
    | none => simp [H, tripodChord, hu_ne]
    | some d => exact isLoopless_contractOutside hcubic.1 S d.1
  · cases w with
    | none =>
      have h2_S : G.src e₂ ∈ S ∨ G.dst e₂ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
      have h3_S : G.src e₃ ∈ S ∨ G.dst e₃ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
      have h4_S : G.src e₄ ∈ S ∨ G.dst e₄ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
      let d₂ : TripodChordEdges G S eₐ e_b := some ⟨⟨e₂, h2_S⟩, ha2.symm, hb2.symm⟩
      let d₃ : TripodChordEdges G S eₐ e_b := some ⟨⟨e₃, h3_S⟩, ha3.symm, hb3.symm⟩
      let d₄ : TripodChordEdges G S eₐ e_b := some ⟨⟨e₄, h4_S⟩, ha4.symm, hb4.symm⟩
      refine ⟨d₂, d₃, d₄,
        fun h => h23 (congrArg (fun z => z.1.1) (Option.some.inj h)),
        fun h => h24 (congrArg (fun z => z.1.1) (Option.some.inj h)),
        fun h => h34 (congrArg (fun z => z.1.1) (Option.some.inj h)), ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      cases x with
      | none => simp [H, tripodChord, d₂, d₃, d₄]
      | some d =>
        have hnone_iff :
            (H.dst (some d) = none ∨ H.src (some d) = none) ↔ d.1.1 ∈ cutEdges G S := by
          rw [mem_cutEdges_iff]
          dsimp [H, tripodChord, contractOutside, CrossesCut]
          by_cases hs : G.src d.1.1 ∈ S <;> by_cases hd : G.dst d.1.1 ∈ S
          · simp [hs, hd]
          · simp [hs, hd]
          · simp [hs, hd]
          · exact False.elim (d.1.2.elim hs hd)
        rw [hnone_iff, hcut]
        simp only [Finset.mem_insert, Finset.mem_singleton, d₂, d₃, d₄,
          Option.some.injEq, Subtype.ext_iff, d.2.1, d.2.2, false_or]
    | some u =>
      rcases hcubic.2 u.1 with ⟨c₁, c₂, c₃, hc12, hc13, hc23, hinc⟩
      have hinc_iff : ∀ e : E, e ∈ ({c₁, c₂, c₃} : Finset E) ↔ (G.dst e = u.1 ∨ G.src e = u.1) := by
        intro e; rw [← hinc, Finset.mem_filter]; simp
      have hmem_S : ∀ {d : E}, d ∈ ({c₁, c₂, c₃} : Finset E) → G.src d ∈ S ∨ G.dst d ∈ S := by
        intro d hd
        rcases (hinc_iff d).mp hd with hdst | hsrc
        · exact Or.inr (hdst.symm ▸ u.2)
        · exact Or.inl (hsrc.symm ▸ u.2)
      have ha_inc_iff : eₐ ∈ ({c₁, c₂, c₃} : Finset E) ↔ u = uₐ := by
        rw [hinc_iff, show (G.dst eₐ = u.1 ∨ G.src eₐ = u.1) ↔ eₐ ∈ incidentEdges G u.1 by
          simp [incidentEdges], mem_incidentEdges_twoCutEnd_iff ha_cut u.2, ← hua, Subtype.ext_iff]
      have hb_inc_iff : e_b ∈ ({c₁, c₂, c₃} : Finset E) ↔ u = u_b := by
        rw [hinc_iff, show (G.dst e_b = u.1 ∨ G.src e_b = u.1) ↔ e_b ∈ incidentEdges G u.1 by
          simp [incidentEdges], mem_incidentEdges_twoCutEnd_iff hb_cut u.2, ← hub, Subtype.ext_iff]
      have hsome_iff : ∀ d : {d : ContractOutEdges G S // d.1 ≠ eₐ ∧ d.1 ≠ e_b},
          (H.dst (some d) = some u ∨ H.src (some d) = some u) ↔
            d.1.1 ∈ ({c₁, c₂, c₃} : Finset E) := by
        intro d
        have hep : ∀ ep : E → V,
            (if h : ep d.1.1 ∈ S then (some ⟨ep d.1.1, h⟩ : ContractOutVerts S) else none) =
              some u ↔ ep d.1.1 = u.1 := by
          intro ep
          by_cases h : ep d.1.1 ∈ S
          · simp [h, Subtype.ext_iff]
          · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
            intro heq; exact h (heq ▸ u.2)
        dsimp [H, tripodChord, contractOutside]
        rw [hep G.dst, hep G.src, ← hinc_iff d.1.1]
      let mapEdge (c : E) (hc : c ∈ ({c₁, c₂, c₃} : Finset E)) :
          TripodChordEdges G S eₐ e_b :=
        if h : c ≠ eₐ ∧ c ≠ e_b then some ⟨⟨c, hmem_S hc⟩, h⟩ else none
      have hmap_inj_aux : ∀ {x y : E} (hx : x ∈ ({c₁, c₂, c₃} : Finset E))
          (hy : y ∈ ({c₁, c₂, c₃} : Finset E)),
          x ≠ y → mapEdge x hx ≠ mapEdge y hy := by
        intro x y hx hy hxy heq
        by_cases h1 : x ≠ eₐ ∧ x ≠ e_b <;> by_cases h2 : y ≠ eₐ ∧ y ≠ e_b
        · have heq' : (⟨⟨x, hmem_S hx⟩, h1⟩ : {d : ContractOutEdges G S // d.1 ≠ eₐ ∧ d.1 ≠ e_b}) =
              ⟨⟨y, hmem_S hy⟩, h2⟩ := by
            simpa [mapEdge, h1.1, h1.2, h2.1, h2.2] using heq
          exact hxy (congrArg (fun z => z.1.1) heq')
        · simp [mapEdge, h1.1, h1.2, h2] at heq
        · simp [mapEdge, h1, h2.1, h2.2] at heq
        · push Not at h1 h2
          by_cases hxa : x = eₐ
          · have hu_eq : u = uₐ := ha_inc_iff.mp (hxa ▸ hx)
            by_cases hya : y = eₐ
            · exact hxy (hxa.trans hya.symm)
            · exact hu_ne (hu_eq.symm.trans (hb_inc_iff.mp ((h2 hya) ▸ hy)))
          · have hu_eq : u = u_b := hb_inc_iff.mp ((h1 hxa) ▸ hx)
            by_cases hya : y = eₐ
            · exact hu_ne ((ha_inc_iff.mp (hya ▸ hy)).symm.trans hu_eq)
            · exact hxy ((h1 hxa).trans (h2 hya).symm)
      have hc1_mem : c₁ ∈ ({c₁, c₂, c₃} : Finset E) := by simp
      have hc2_mem : c₂ ∈ ({c₁, c₂, c₃} : Finset E) := by simp
      have hc3_mem : c₃ ∈ ({c₁, c₂, c₃} : Finset E) := by simp
      refine ⟨mapEdge c₁ hc1_mem, mapEdge c₂ hc2_mem, mapEdge c₃ hc3_mem,
        hmap_inj_aux hc1_mem hc2_mem hc12,
        hmap_inj_aux hc1_mem hc3_mem hc13,
        hmap_inj_aux hc2_mem hc3_mem hc23, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      cases x with
      | some d =>
        rw [hsome_iff d]
        have hmatch : ∀ {c : E} (hc : c ∈ ({c₁, c₂, c₃} : Finset E)),
            some d = mapEdge c hc ↔ d.1.1 = c := by
          intro c hc
          by_cases hh : c ≠ eₐ ∧ c ≠ e_b
          · simp [mapEdge, hh.1, hh.2, Subtype.ext_iff]
          · have hnone_eq : mapEdge c hc = none := by simp [mapEdge, hh]
            rw [hnone_eq]
            simp only [reduceCtorEq, false_iff]
            intro heq; exact hh (heq ▸ d.2)
        rw [hmatch hc1_mem, hmatch hc2_mem, hmatch hc3_mem]
        simp
      | none =>
        have hnone_inc : (H.dst none = some u ∨ H.src none = some u) ↔ (u = u_b ∨ u = uₐ) := by
          simp [H, tripodChord, eq_comm]
        have hnone_map : ∀ {c : E} (hc : c ∈ ({c₁, c₂, c₃} : Finset E)),
            (none : TripodChordEdges G S eₐ e_b) = mapEdge c hc ↔ (c = eₐ ∨ c = e_b) := by
          intro c hc
          by_cases hh : c ≠ eₐ ∧ c ≠ e_b
          · simp [mapEdge, hh.1, hh.2]
          · have hnone_eq : mapEdge c hc = none := by simp [mapEdge, hh]
            rw [hnone_eq]
            simp only [true_iff]
            push Not at hh
            by_cases hca : c = eₐ
            · exact Or.inl hca
            · exact Or.inr (hh hca)
        rw [hnone_inc, hnone_map hc1_mem, hnone_map hc2_mem, hnone_map hc3_mem]
        constructor
        · rintro (hub_eq | hua_eq)
          · have hbm : e_b ∈ ({c₁, c₂, c₃} : Finset E) := hb_inc_iff.mpr hub_eq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
            rcases hbm with h1 | h2 | h3
            · exact Or.inl (Or.inr h1.symm)
            · exact Or.inr (Or.inl (Or.inr h2.symm))
            · exact Or.inr (Or.inr (Or.inr h3.symm))
          · have ham : eₐ ∈ ({c₁, c₂, c₃} : Finset E) := ha_inc_iff.mpr hua_eq
            simp only [Finset.mem_insert, Finset.mem_singleton] at ham
            rcases ham with h1 | h2 | h3
            · exact Or.inl (Or.inl h1.symm)
            · exact Or.inr (Or.inl (Or.inl h2.symm))
            · exact Or.inr (Or.inr (Or.inl h3.symm))
        · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl))
          · exact Or.inr (ha_inc_iff.mp hc1_mem)
          · exact Or.inl (hb_inc_iff.mp hc1_mem)
          · exact Or.inr (ha_inc_iff.mp hc2_mem)
          · exact Or.inl (hb_inc_iff.mp hc2_mem)
          · exact Or.inr (ha_inc_iff.mp hc3_mem)
          · exact Or.inl (hb_inc_iff.mp hc3_mem)

/-- `tripodChord G S eₐ e_b uₐ u_b` is bridgeless whenever `G` is loopless cubic and
quasi-`4`-edge-connected, `eₐ ≠ e_b` lie in `cutEdges G S` with distinct `S`-endpoints `uₐ ≠ u_b`,
and `2 ≤ (Finset.univ \ S).card`. -/
theorem isBridgeless_tripodChord
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    (hcubic : IsLooplessCubic G)
    (hquasi : ∀ X : Finset V, (cutEdges G X).card ≤ 3 → X.card ≤ 1 ∨ (Finset.univ \ X).card ≤ 1)
    {S : Finset V} (hcompl2 : 2 ≤ (Finset.univ \ S).card)
    {eₐ e_b : E} (ha_cut : eₐ ∈ cutEdges G S) (hb_cut : e_b ∈ cutEdges G S) (hab : eₐ ≠ e_b)
    {uₐ u_b : {u : V // u ∈ S}}
    (hua : uₐ.1 = twoCutEnd G S eₐ) (hub : u_b.1 = twoCutEnd G S e_b)
    (hu_ne : uₐ ≠ u_b) :
    IsBridgeless (tripodChord G S eₐ e_b uₐ u_b) := by
  classical
  set H := tripodChord G S eₐ e_b uₐ u_b
  have hno_one_none_out :
      ∀ W : Finset (ContractOutVerts S), none ∉ W → (cutEdges H W).card ≠ 1 := by
    intro W hnone_not hcard1
    have hW_ne : W.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hcard1
      have h0 : cutEdges H ∅ = ∅ := by ext x; simp [mem_cutEdges_iff, CrossesCut]
      rw [h0] at hcard1; simp at hcard1
    let R : Finset {u : V // u ∈ S} := Finset.univ.filter (fun u => (some u : ContractOutVerts S) ∈ W)
    let X : Finset V := R.image Subtype.val
    have hX_sub_S : X ⊆ S := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
    have hmem_X_S : ∀ {v : V} (hv : v ∈ S), v ∈ X ↔ (some ⟨v, hv⟩ : ContractOutVerts S) ∈ W := by
      intro v hv
      simp only [X, R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, heq⟩ => (show u = ⟨v, hv⟩ from Subtype.ext heq) ▸ hu,
        fun h => ⟨⟨v, hv⟩, h, rfl⟩⟩
    have hX_ne : X.Nonempty := by
      rcases hW_ne with ⟨w, hw⟩
      cases w with
      | none => exact False.elim (hnone_not hw)
      | some u => exact ⟨u.1, (hmem_X_S u.2).mpr hw⟩
    have hcomplX_card : 2 ≤ (Finset.univ \ X).card :=
      le_trans hcompl2 (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hX_sub_S))
    have hGX_ge3 : 3 ≤ (cutEdges G X).card := by
      by_contra hlt3
      rcases hquasi X (by omega) with hle1 | hcle1
      · rcases hX_ne with ⟨x₀, hx₀⟩
        have hc1 : X.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr ⟨x₀, hx₀⟩)
        rcases Finset.card_eq_one.mp hc1 with ⟨y, hy_eq⟩
        have heq_inc : cutEdges G {y} = incidentEdges G y := by
          ext e
          simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_singleton, incidentEdges,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.elim (fun h1 => Or.inr h1.1) (fun h2 => Or.inl h2.2),
            fun h => h.elim
              (fun hd => Or.inr ⟨fun hs => hcubic.1 e (hs.trans hd.symm), hd⟩)
              (fun hs => Or.inl ⟨hs, fun hd => hcubic.1 e (hs.trans hd.symm)⟩)⟩
        rw [hy_eq, heq_inc, card_incidentEdges_of_isLooplessCubic hcubic y] at hlt3
        omega
      · omega
    have hep_W_iff : ∀ v : V,
        ((if hv : v ∈ S then (some ⟨v, hv⟩ : ContractOutVerts S) else none) ∈ W) ↔ v ∈ X := by
      intro v
      by_cases hv : v ∈ S
      · simp [hv, hmem_X_S hv]
      · simp only [hv, ↓reduceDIte, hnone_not, false_iff]
        exact fun hX => hv (hX_sub_S hX)
    have hcross_some : ∀ d : {d : ContractOutEdges G S // d.1 ≠ eₐ ∧ d.1 ≠ e_b},
        some d ∈ cutEdges H W ↔ d.1.1 ∈ cutEdges G X := by
      intro d
      simp only [mem_cutEdges_iff, CrossesCut, H, tripodChord, contractOutside]
      rw [hep_W_iff (G.src d.1.1), hep_W_iff (G.dst d.1.1)]
    have hG_notS : ∀ e : E, e ∈ cutEdges G X → G.src e ∈ S ∨ G.dst e ∈ S := by
      intro e he
      rcases (mem_cutEdges_iff G X e).mp he with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact Or.inl (hX_sub_S hs)
      · exact Or.inr (hX_sub_S hd)
    let toH (e : E) : TripodChordEdges G S eₐ e_b :=
      if h : (G.src e ∈ S ∨ G.dst e ∈ S) ∧ e ≠ eₐ ∧ e ≠ e_b
      then some ⟨⟨e, h.1⟩, h.2⟩ else none
    have hrest_le : (cutEdges G X \ {eₐ, e_b}).card ≤ (cutEdges H W).card := by
      refine Finset.card_le_card_of_injOn toH ?_ ?_
      · intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heX, he_notab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_notab
        have hh : (G.src e ∈ S ∨ G.dst e ∈ S) ∧ e ≠ eₐ ∧ e ≠ e_b :=
          ⟨hG_notS e heX, he_notab⟩
        have hto : toH e = some ⟨⟨e, hh.1⟩, hh.2⟩ := by simp [toH, hh.1, hh.2]
        rw [hto]
        exact (hcross_some _).mpr heX
      · intro e₁ he₁ e₂ he₂ heq
        rcases Finset.mem_sdiff.mp he₁ with ⟨he₁X, he₁_notab⟩
        rcases Finset.mem_sdiff.mp he₂ with ⟨he₂X, he₂_notab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he₁_notab he₂_notab
        have hh₁ : (G.src e₁ ∈ S ∨ G.dst e₁ ∈ S) ∧ e₁ ≠ eₐ ∧ e₁ ≠ e_b :=
          ⟨hG_notS e₁ he₁X, he₁_notab⟩
        have hh₂ : (G.src e₂ ∈ S ∨ G.dst e₂ ∈ S) ∧ e₂ ≠ eₐ ∧ e₂ ≠ e_b :=
          ⟨hG_notS e₂ he₂X, he₂_notab⟩
        have h1 : toH e₁ = some ⟨⟨e₁, hh₁.1⟩, hh₁.2⟩ := by simp [toH, hh₁.1, hh₁.2]
        have h2 : toH e₂ = some ⟨⟨e₂, hh₂.1⟩, hh₂.2⟩ := by simp [toH, hh₂.1, hh₂.2]
        rw [h1, h2] at heq
        exact congrArg (fun z => z.1.1) (Option.some.inj heq)
    have ha_X_iff : eₐ ∈ cutEdges G X ↔ some uₐ ∈ W := by
      rw [mem_cutEdges_iff, CrossesCut]
      rcases (twoCutEnd_spec ha_cut).2 with ⟨hs, hd_not⟩ | ⟨hd, hs_not⟩
      · have hd_notX : G.dst eₐ ∉ X := fun h => hd_not (hX_sub_S h)
        have hs_iff : G.src eₐ ∈ X ↔ some uₐ ∈ W := by rw [hs, ← hua, hmem_X_S uₐ.2]
        simp [hd_notX, hs_iff]
      · have hs_notX : G.src eₐ ∉ X := fun h => hs_not (hX_sub_S h)
        have hd_iff : G.dst eₐ ∈ X ↔ some uₐ ∈ W := by rw [hd, ← hua, hmem_X_S uₐ.2]
        simp [hs_notX, hd_iff]
    have hb_X_iff : e_b ∈ cutEdges G X ↔ some u_b ∈ W := by
      rw [mem_cutEdges_iff, CrossesCut]
      rcases (twoCutEnd_spec hb_cut).2 with ⟨hs, hd_not⟩ | ⟨hd, hs_not⟩
      · have hd_notX : G.dst e_b ∉ X := fun h => hd_not (hX_sub_S h)
        have hs_iff : G.src e_b ∈ X ↔ some u_b ∈ W := by rw [hs, ← hub, hmem_X_S u_b.2]
        simp [hd_notX, hs_iff]
      · have hs_notX : G.src e_b ∉ X := fun h => hs_not (hX_sub_S h)
        have hd_iff : G.dst e_b ∈ X ↔ some u_b ∈ W := by rw [hd, ← hub, hmem_X_S u_b.2]
        simp [hs_notX, hd_iff]
    by_cases habW : some uₐ ∈ W ∧ some u_b ∈ W
    · have huaX : uₐ.1 ∈ X := (hmem_X_S uₐ.2).mpr habW.1
      have hubX : u_b.1 ∈ X := (hmem_X_S u_b.2).mpr habW.2
      have hu_val_ne : uₐ.1 ≠ u_b.1 := fun h => hu_ne (Subtype.ext h)
      have hX_ge2 : 2 ≤ X.card := by
        have hsub2 : ({uₐ.1, u_b.1} : Finset V) ⊆ X := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have hc2 := Finset.card_le_card hsub2
        rwa [Finset.card_pair hu_val_ne] at hc2
      have hGX_ge4 : 4 ≤ (cutEdges G X).card := by
        by_contra hlt4
        rcases hquasi X (by omega) with h | h <;> omega
      have hle_add :
          (cutEdges G X).card ≤ (cutEdges G X \ {eₐ, e_b}).card + ({eₐ, e_b} : Finset E).card :=
        Finset.card_le_card_sdiff_add_card
      have hpair_le : ({eₐ, e_b} : Finset E).card = 2 := Finset.card_pair hab
      omega
    · have hinter_le1 : (cutEdges G X ∩ ({eₐ, e_b} : Finset E)).card ≤ 1 := by
        by_cases ha : eₐ ∈ cutEdges G X
        · have hnb : e_b ∉ cutEdges G X :=
            fun hb => habW ⟨ha_X_iff.mp ha, hb_X_iff.mp hb⟩
          have heq : cutEdges G X ∩ ({eₐ, e_b} : Finset E) = {eₐ} := by
            ext d; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h2.elim id (fun hdb => False.elim (hnb (hdb ▸ h1))),
              fun h => ⟨h.symm ▸ ha, Or.inl h⟩⟩
          rw [heq]; simp
        · have hsub : cutEdges G X ∩ ({eₐ, e_b} : Finset E) ⊆ {e_b} := by
            intro d hd
            rcases Finset.mem_inter.mp hd with ⟨h1, h2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
            exact h2.elim (fun hda => False.elim (ha (hda ▸ h1))) id
          exact le_trans (Finset.card_le_card hsub) (by simp)
      have hsdiff_add := Finset.card_sdiff_add_card_inter (cutEdges G X) ({eₐ, e_b} : Finset E)
      omega
  have hno_one : ∀ W : Finset (ContractOutVerts S), (cutEdges H W).card ≠ 1 := by
    intro W
    by_cases hnone : (none : ContractOutVerts S) ∈ W
    · have hnone_c : (none : ContractOutVerts S) ∉ Finset.univ \ W := by simp [hnone]
      rw [← cutEdges_compl_eq H W]
      exact hno_one_none_out (Finset.univ \ W) hnone_c
    · exact hno_one_none_out W hnone
  intro W d hd
  by_contra hno
  push Not at hno
  have heq : cutEdges H W = {d} := by
    ext x
    simp only [mem_cutEdges_iff, Finset.mem_singleton]
    exact ⟨fun hx => Classical.byContradiction fun hne => hno x hne hx,
      fun hxd => hxd ▸ hd⟩
  exact hno_one W (by rw [heq, Finset.card_singleton])

/-- Any nowhere-zero integer `5`-flow on `tripodChord G S eₐ e_b uₐ u_b` restricts and lifts to a
nowhere-zero `(ZMod 5)`-circulation `φ` on `contractOutside G S` pairing `eₐ` and `e_b` with
opposite outgoing boundary signs (`outFromVertex G' none φ eₐ' + outFromVertex G' none φ e_b' = 0`). -/
theorem exists_paired_zmod5_flow_of_tripodChord
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {eₐ e_b : E}
    (ha_cut : eₐ ∈ cutEdges G S) (hb_cut : e_b ∈ cutEdges G S) (hab : eₐ ≠ e_b)
    {uₐ u_b : {u : V // u ∈ S}}
    (hua : uₐ.1 = twoCutEnd G S eₐ) (hub : u_b.1 = twoCutEnd G S e_b)
    (hflow : HasNowhereZeroIntFlow (tripodChord G S eₐ e_b uₐ u_b) 5) :
    let haS : G.src eₐ ∈ S ∨ G.dst eₐ ∈ S := mem_S_or_of_mem_cutEdges ha_cut
    let hbS : G.src e_b ∈ S ∨ G.dst e_b ∈ S := mem_S_or_of_mem_cutEdges hb_cut
    ∃ φ : ContractOutEdges G S → ZMod 5,
      IsCirculation (contractOutside G S) φ ∧
      (∀ d : ContractOutEdges G S, φ d ≠ 0) ∧
      outFromVertex (contractOutside G S) none φ ⟨eₐ, haS⟩ +
        outFromVertex (contractOutside G S) none φ ⟨e_b, hbS⟩ = 0 := by
  dsimp only
  set H := tripodChord G S eₐ e_b uₐ u_b
  set G' := contractOutside G S
  rw [hasNowhereZeroIntFlow_iff_zmod H (by norm_num : 2 ≤ 5)] at hflow
  rcases hflow with ⟨ψ, hψ_circ, hψ_nz⟩
  have haS : G.src eₐ ∈ S ∨ G.dst eₐ ∈ S := mem_S_or_of_mem_cutEdges ha_cut
  have hbS : G.src e_b ∈ S ∨ G.dst e_b ∈ S := mem_S_or_of_mem_cutEdges hb_cut
  let c : ZMod 5 := ψ none
  have hc_nz : c ≠ 0 := hψ_nz none
  -- Orient `eₐ'` to carry `+c` from `some uₐ` to `none`, and `e_b'` to carry `+c` from `none` to `some u_b`:
  let φₐ : ZMod 5 := if G.src eₐ ∈ S then c else -c
  let φ_b : ZMod 5 := if G.src e_b ∈ S then -c else c
  let φ (d : ContractOutEdges G S) : ZMod 5 :=
    if h1 : d.1 = eₐ then φₐ
    else if h2 : d.1 = e_b then φ_b
    else ψ (some ⟨d, h1, h2⟩)
  have hφ_ea : φ ⟨eₐ, haS⟩ = φₐ := by simp [φ]
  have hφ_eb : φ ⟨e_b, hbS⟩ = φ_b := by simp [φ, hab.symm]
  refine ⟨φ, fun w => ?_, fun d => ?_, ?_⟩
  · -- Conservation of `φ` at every `w : ContractOutVerts S`:
    have hψ_bal :
        ∑ x : TripodChordEdges G S eₐ e_b,
          ((if H.dst x = w then ψ x else 0) - (if H.src x = w then ψ x else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hψ_circ w, sub_self]
    rw [Fintype.sum_option] at hψ_bal
    have hsplit_G' :
        ∑ d : ContractOutEdges G S,
          ((if G'.dst d = w then φ d else 0) - (if G'.src d = w then φ d else 0)) =
        ((if G'.dst ⟨eₐ, haS⟩ = w then φ ⟨eₐ, haS⟩ else 0) -
         (if G'.src ⟨eₐ, haS⟩ = w then φ ⟨eₐ, haS⟩ else 0)) +
        ((if G'.dst ⟨e_b, hbS⟩ = w then φ ⟨e_b, hbS⟩ else 0) -
         (if G'.src ⟨e_b, hbS⟩ = w then φ ⟨e_b, hbS⟩ else 0)) +
        ∑ d : {d : ContractOutEdges G S // d.1 ≠ eₐ ∧ d.1 ≠ e_b},
          ((if H.dst (some d) = w then ψ (some d) else 0) -
           (if H.src (some d) = w then ψ (some d) else 0)) := by
      let fG (d : ContractOutEdges G S) : ZMod 5 :=
        (if G'.dst d = w then φ d else 0) - (if G'.src d = w then φ d else 0)
      change ∑ d : ContractOutEdges G S, fG d = fG ⟨eₐ, haS⟩ + fG ⟨e_b, hbS⟩ + _
      have hne_ab : (⟨eₐ, haS⟩ : ContractOutEdges G S) ≠ ⟨e_b, hbS⟩ :=
        fun h => hab (congrArg Subtype.val h)
      rw [← Finset.add_sum_erase Finset.univ fG (Finset.mem_univ ⟨eₐ, haS⟩),
        ← Finset.add_sum_erase (Finset.univ.erase ⟨eₐ, haS⟩) fG
          (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ ⟨e_b, hbS⟩⟩),
        ← add_assoc]
      congr 1
      refine (Finset.sum_bij (fun (d : {d : ContractOutEdges G S // d.1 ≠ eₐ ∧ d.1 ≠ e_b}) _ => d.1)
        ?_ ?_ ?_ ?_).symm
      · intro d _
        exact Finset.mem_erase.mpr ⟨fun h => d.2.2 (congrArg Subtype.val h),
          Finset.mem_erase.mpr ⟨fun h => d.2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      · intro d₁ _ d₂ _ h; exact Subtype.ext h
      · intro d hd
        have hnb : d.1 ≠ e_b := fun h => (Finset.mem_erase.mp hd).1 (Subtype.ext h)
        have hna : d.1 ≠ eₐ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 (Subtype.ext h)
        exact ⟨⟨d, hna, hnb⟩, Finset.mem_univ _, rfl⟩
      · intro d _
        dsimp [fG, H, tripodChord, G', φ]
        simp [d.2.1, d.2.2]; rfl
    have hchord_match :
        ((if G'.dst ⟨eₐ, haS⟩ = w then φ ⟨eₐ, haS⟩ else 0) -
         (if G'.src ⟨eₐ, haS⟩ = w then φ ⟨eₐ, haS⟩ else 0)) +
        ((if G'.dst ⟨e_b, hbS⟩ = w then φ ⟨e_b, hbS⟩ else 0) -
         (if G'.src ⟨e_b, hbS⟩ = w then φ ⟨e_b, hbS⟩ else 0)) =
        (if H.dst none = w then ψ none else 0) - (if H.src none = w then ψ none else 0) := by
      rw [hφ_ea, hφ_eb]
      dsimp [H, tripodChord]
      change _ = (if some u_b = w then c else 0) - (if some uₐ = w then c else 0)
      have ha_end_S : twoCutEnd G S eₐ ∈ S := (twoCutEnd_spec ha_cut).1
      have hb_end_S : twoCutEnd G S e_b ∈ S := (twoCutEnd_spec hb_cut).1
      have ha_term :
          (if G'.dst ⟨eₐ, haS⟩ = w then φₐ else 0) - (if G'.src ⟨eₐ, haS⟩ = w then φₐ else 0) =
            (if none = w then c else 0) - (if some uₐ = w then c else 0) := by
        rcases (twoCutEnd_spec ha_cut).2 with ⟨hs, hd_not⟩ | ⟨hd, hs_not⟩
        · have hsS : G.src eₐ ∈ S := hs.symm ▸ ha_end_S
          have hsrc : G'.src ⟨eₐ, haS⟩ = some uₐ := by
            dsimp [G', contractOutside]; simp [ha_end_S, Subtype.ext_iff, hs, hua]
          have hdst : G'.dst ⟨eₐ, haS⟩ = none := by dsimp [G', contractOutside]; simp [hd_not]
          have hφa : φₐ = c := by simp [φₐ, hsS]
          rw [hsrc, hdst, hφa]
        · have hdS : G.dst eₐ ∈ S := hd.symm ▸ ha_end_S
          have hdst : G'.dst ⟨eₐ, haS⟩ = some uₐ := by
            dsimp [G', contractOutside]; simp [ha_end_S, Subtype.ext_iff, hd, hua]
          have hsrc : G'.src ⟨eₐ, haS⟩ = none := by dsimp [G', contractOutside]; simp [hs_not]
          have hφa : φₐ = -c := by simp [φₐ, hs_not]
          rw [hsrc, hdst, hφa]
          by_cases h1 : some uₐ = w <;> by_cases h2 : (none : ContractOutVerts S) = w <;>
            simp [h1, h2]
      have hb_term :
          (if G'.dst ⟨e_b, hbS⟩ = w then φ_b else 0) - (if G'.src ⟨e_b, hbS⟩ = w then φ_b else 0) =
            (if some u_b = w then c else 0) - (if none = w then c else 0) := by
        rcases (twoCutEnd_spec hb_cut).2 with ⟨hs, hd_not⟩ | ⟨hd, hs_not⟩
        · have hsS : G.src e_b ∈ S := hs.symm ▸ hb_end_S
          have hsrc : G'.src ⟨e_b, hbS⟩ = some u_b := by
            dsimp [G', contractOutside]; simp [hb_end_S, Subtype.ext_iff, hs, hub]
          have hdst : G'.dst ⟨e_b, hbS⟩ = none := by dsimp [G', contractOutside]; simp [hd_not]
          have hφb : φ_b = -c := by simp [φ_b, hsS]
          rw [hsrc, hdst, hφb]
          by_cases h1 : some u_b = w <;> by_cases h2 : (none : ContractOutVerts S) = w <;>
            simp [h1, h2]
        · have hdS : G.dst e_b ∈ S := hd.symm ▸ hb_end_S
          have hdst : G'.dst ⟨e_b, hbS⟩ = some u_b := by
            dsimp [G', contractOutside]; simp [hb_end_S, Subtype.ext_iff, hd, hub]
          have hsrc : G'.src ⟨e_b, hbS⟩ = none := by dsimp [G', contractOutside]; simp [hs_not]
          have hφb : φ_b = c := by simp [φ_b, hs_not]
          rw [hsrc, hdst, hφb]
      rw [ha_term, hb_term]; ring
    have hnet :
        ∑ d : ContractOutEdges G S,
          ((if G'.dst d = w then φ d else 0) - (if G'.src d = w then φ d else 0)) = 0 := by
      rw [hsplit_G', hchord_match]; exact hψ_bal
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hnet
    exact sub_eq_zero.mp hnet
  · -- Nowhere-zero `φ d ≠ 0`:
    dsimp [φ]
    split_ifs with h1 h2
    · dsimp [φₐ]; split_ifs <;> simp [hc_nz]
    · dsimp [φ_b]; split_ifs <;> simp [hc_nz]
    · exact hψ_nz _
  · -- Opposite outgoing boundary signs `outFromVertex G' none φ eₐ' + outFromVertex G' none φ e_b' = 0`:
    have hout_a : outFromVertex G' none φ ⟨eₐ, haS⟩ = -c := by
      rw [outFromVertex, hφ_ea]
      rcases (twoCutEnd_spec ha_cut).2 with ⟨hs, _⟩ | ⟨_, hs_not⟩
      · have hsS : G.src eₐ ∈ S := hs.symm ▸ (twoCutEnd_spec ha_cut).1
        dsimp [G', contractOutside, φₐ]; simp [hsS]
      · dsimp [G', contractOutside, φₐ]; simp [hs_not]
    have hout_b : outFromVertex G' none φ ⟨e_b, hbS⟩ = c := by
      rw [outFromVertex, hφ_eb]
      rcases (twoCutEnd_spec hb_cut).2 with ⟨hs, _⟩ | ⟨_, hs_not⟩
      · have hsS : G.src e_b ∈ S := hs.symm ▸ (twoCutEnd_spec hb_cut).1
        dsimp [G', contractOutside, φ_b]; simp [hsS]
      · dsimp [G', contractOutside, φ_b]; simp [hs_not]
    rw [hout_a, hout_b]; ring

end TruthMines.TutteFiveFlowConjecture

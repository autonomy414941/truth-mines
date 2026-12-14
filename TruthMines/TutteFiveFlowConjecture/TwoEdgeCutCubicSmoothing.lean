import TruthMines.TutteFiveFlowConjecture.GraphContraction

/-!
# Cubic-Preserving `2`-Edge-Cut Chord-Closing Reduction (`closeTwoCut`)

Proves that for any `2`-edge cut `cutEdges G S = {e₁, e₂}` (`e₁ ≠ e₂`) of a finite bridgeless
loopless cubic multigraph `G`:

1. The `S`-endpoints `u₁ = twoCutEnd G S e₁` and `u₂ = twoCutEnd G S e₂` are automatically distinct
   (`twoCutEnd_ne_of_bridgeless_cubic`), forcing `2 ≤ S.card` (and symmetrically `2 ≤ (univ \ S).card`).
2. Closing `G[S]` with a single chord `none` from `u₁` to `u₂` (`closeTwoCut`) produces a strictly
   smaller multigraph on `S.card` vertices that is both **bridgeless** (`isBridgeless_closeTwoCut`)
   and **loopless cubic** (`isLooplessCubic_closeTwoCut`).
3. Any nowhere-zero `5`-flow on `closeTwoCut` lifts to `contractOutside G S`
   (`hasNowhereZeroIntFlow_contractOutside_of_closeTwoCut`), so `5`-flows on both chord-closed sides
   glue into a nowhere-zero `5`-flow on `G` via `hasNowhereZeroIntFlow_five_of_twoEdgeCut_contractions`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- The unique endpoint inside `S` of an edge `e` crossing `S`. -/
def twoCutEnd {V E : Type} [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (e : E) : V :=
  if G.src e ∈ S then G.src e else G.dst e

lemma twoCutEnd_spec
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : E} (he : e ∈ cutEdges G S) :
    twoCutEnd G S e ∈ S ∧
    ((G.src e = twoCutEnd G S e ∧ G.dst e ∉ S) ∨
     (G.dst e = twoCutEnd G S e ∧ G.src e ∉ S)) := by
  rcases (mem_cutEdges_iff G S e).mp he with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simp [twoCutEnd, hs, hd]
  · simp [twoCutEnd, hs, hd]

lemma mem_incidentEdges_twoCutEnd_iff
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : E} (he : e ∈ cutEdges G S)
    {v : V} (hv : v ∈ S) :
    e ∈ incidentEdges G v ↔ v = twoCutEnd G S e := by
  rcases twoCutEnd_spec he with ⟨_, ⟨hs, hd_not⟩ | ⟨hd, hs_not⟩⟩
  · rw [incidentEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hs]
    constructor
    · rintro (hdv | hsv)
      · exact False.elim (hd_not (hdv ▸ hv))
      · exact hsv.symm
    · rintro rfl; exact Or.inr rfl
  · rw [incidentEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hd]
    constructor
    · rintro (hdv | hsv)
      · exact hdv.symm
      · exact False.elim (hs_not (hsv ▸ hv))
    · rintro rfl; exact Or.inl rfl

/-- On any bridgeless loopless cubic multigraph `G`, the two `S`-endpoints of a `2`-edge cut
`cutEdges G S = {e₁, e₂}` (`e₁ ≠ e₂`) are distinct. -/
lemma twoCutEnd_ne_of_bridgeless_cubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    {S : Finset V} {e₁ e₂ : E} (hne12 : e₁ ≠ e₂) (hcut : cutEdges G S = {e₁, e₂}) :
    twoCutEnd G S e₁ ≠ twoCutEnd G S e₂ := by
  intro heq_u
  set u := twoCutEnd G S e₁
  have he₁_cut : e₁ ∈ cutEdges G S := hcut ▸ by simp
  have he₂_cut : e₂ ∈ cutEdges G S := hcut ▸ by simp
  have huS : u ∈ S := (twoCutEnd_spec he₁_cut).1
  have he₁_inc : e₁ ∈ incidentEdges G u := (mem_incidentEdges_twoCutEnd_iff he₁_cut huS).mpr rfl
  have he₂_inc : e₂ ∈ incidentEdges G u := (mem_incidentEdges_twoCutEnd_iff he₂_cut huS).mpr heq_u
  have hsub_u : ({e₁, e₂} : Finset E) ⊆ incidentEdges G u := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hcard1 : (incidentEdges G u \ {e₁, e₂}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub_u,
      card_incidentEdges_of_isLooplessCubic hcubic u, Finset.card_pair hne12]
  rcases Finset.card_eq_one.mp hcard1 with ⟨g, hg_eq⟩
  have hg_mem : g ∈ incidentEdges G u \ {e₁, e₂} := hg_eq ▸ Finset.mem_singleton_self g
  rcases Finset.mem_sdiff.mp hg_mem with ⟨hg_inc, hg_not12⟩
  have hg_not_cut : ¬ CrossesCut G S g := by
    intro hc
    exact hg_not12 (hcut ▸ (mem_cutEdges_iff G S g).mpr hc)
  have hg_cross_erase : CrossesCut G (S.erase u) g := by
    rcases (Finset.mem_filter.mp hg_inc).2 with hd | hs
    · have hsS : G.src g ∈ S := by
        by_contra hns
        exact hg_not_cut (Or.inr ⟨hns, hd ▸ huS⟩)
      have hs_ne : G.src g ≠ u := fun h => hcubic.1 g (h.trans hd.symm)
      exact Or.inl ⟨Finset.mem_erase.mpr ⟨hs_ne, hsS⟩, by simp [hd]⟩
    · have hdS : G.dst g ∈ S := by
        by_contra hnd
        exact hg_not_cut (Or.inl ⟨hs ▸ huS, hnd⟩)
      have hd_ne : G.dst g ≠ u := fun h => hcubic.1 g (hs.trans h.symm)
      exact Or.inr ⟨by simp [hs], Finset.mem_erase.mpr ⟨hd_ne, hdS⟩⟩
  rcases hbr (S.erase u) g hg_cross_erase with ⟨g', hne_g, hg'_cross⟩
  by_cases hg'_inc : g' ∈ incidentEdges G u
  · have hg'_in12 : g' ∈ ({e₁, e₂} : Finset E) := by
      by_contra hnot
      have : g' ∈ ({g} : Finset E) := hg_eq ▸ Finset.mem_sdiff.mpr ⟨hg'_inc, hnot⟩
      exact hne_g (Finset.mem_singleton.mp this)
    have hno_in_erase : G.src g' ∉ S.erase u ∧ G.dst g' ∉ S.erase u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg'_in12
      rcases hg'_in12 with h1 | h2
      · rw [h1]
        rcases (twoCutEnd_spec he₁_cut).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · exact ⟨by rw [hs]; dsimp [u]; simp, fun h => hd (Finset.mem_of_mem_erase h)⟩
        · exact ⟨fun h => hs (Finset.mem_of_mem_erase h), by rw [hd]; dsimp [u]; simp⟩
      · rw [h2]
        rcases (twoCutEnd_spec he₂_cut).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · exact ⟨by rw [hs, ← heq_u]; simp, fun h => hd (Finset.mem_of_mem_erase h)⟩
        · exact ⟨fun h => hs (Finset.mem_of_mem_erase h), by rw [hd, ← heq_u]; simp⟩
    rcases hg'_cross with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact hno_in_erase.1 hs
    · exact hno_in_erase.2 hd
  · have hs_ne : G.src g' ≠ u := fun h => hg'_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
    have hd_ne : G.dst g' ≠ u := fun h => hg'_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have hcross_S : CrossesCut G S g' := by
      dsimp [CrossesCut] at hg'_cross ⊢
      simpa [Finset.mem_erase, hs_ne, hd_ne] using hg'_cross
    have hg'_in12 : g' ∈ ({e₁, e₂} : Finset E) := hcut ▸ (mem_cutEdges_iff G S g').mpr hcross_S
    exact hg'_inc (hsub_u hg'_in12)

/-- Chord-closed multigraph on `S` obtained by deleting `V \ S` and adding a single chord `none`
from `u₁` to `u₂`. -/
def closeTwoCut {V E : Type} (G : OrientedGraph V E) (S : Finset V)
    (u₁ u₂ : {v : V // v ∈ S}) :
    OrientedGraph {v : V // v ∈ S} (Option {e : E // G.src e ∈ S ∧ G.dst e ∈ S}) where
  src
    | some e => ⟨G.src e.1, e.2.1⟩
    | none => u₁
  dst
    | some e => ⟨G.dst e.1, e.2.2⟩
    | none => u₂

/-- `closeTwoCut` preserves `IsLooplessCubic` across any `2`-edge cut of a bridgeless loopless
cubic multigraph. -/
theorem isLooplessCubic_closeTwoCut
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    {S : Finset V} {e₁ e₂ : E} (hne12 : e₁ ≠ e₂) (hcut : cutEdges G S = {e₁, e₂}) :
    let he₁ : e₁ ∈ cutEdges G S := hcut ▸ by simp
    let he₂ : e₂ ∈ cutEdges G S := hcut ▸ by simp
    IsLooplessCubic (closeTwoCut G S
      ⟨twoCutEnd G S e₁, (twoCutEnd_spec he₁).1⟩
      ⟨twoCutEnd G S e₂, (twoCutEnd_spec he₂).1⟩) := by
  intro he₁ he₂
  have hu_ne_val : twoCutEnd G S e₁ ≠ twoCutEnd G S e₂ :=
    twoCutEnd_ne_of_bridgeless_cubic hbr hcubic hne12 hcut
  set u₁ : {v : V // v ∈ S} := ⟨twoCutEnd G S e₁, (twoCutEnd_spec he₁).1⟩
  set u₂ : {v : V // v ∈ S} := ⟨twoCutEnd G S e₂, (twoCutEnd_spec he₂).1⟩
  have hu_ne : u₁ ≠ u₂ := fun h => hu_ne_val (congrArg Subtype.val h)
  set H := closeTwoCut G S u₁ u₂
  refine ⟨fun e => ?_, fun v => ?_⟩
  · cases e with
    | some e₀ => exact fun h => hcubic.1 e₀.1 (congrArg Subtype.val h)
    | none => exact hu_ne
  · apply Finset.card_eq_three.mp
    change (incidentEdges H v).card = 3
    -- Partition `incidentEdges H v` into `some`-edges and `{none}` (if `v = u₁ ∨ v = u₂`)
    let intInc : Finset E := (incidentEdges G v.1).filter (fun e => G.src e ∈ S ∧ G.dst e ∈ S)
    have hint_part : incidentEdges G v.1 = intInc ∪ (incidentEdges G v.1 ∩ {e₁, e₂}) := by
      ext e
      simp only [intInc, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
      constructor
      · intro hinc
        by_cases hboth : G.src e ∈ S ∧ G.dst e ∈ S
        · exact Or.inl ⟨hinc, hboth⟩
        · right
          refine ⟨hinc, ?_⟩
          have hcross : CrossesCut G S e := by
            rcases (Finset.mem_filter.mp hinc).2 with hd | hs
            · have hdS : G.dst e ∈ S := hd ▸ v.2
              exact Or.inr ⟨fun hsS => hboth ⟨hsS, hdS⟩, hdS⟩
            · have hsS : G.src e ∈ S := hs ▸ v.2
              exact Or.inl ⟨hsS, fun hdS => hboth ⟨hsS, hdS⟩⟩
          exact hcut ▸ (mem_cutEdges_iff G S e).mpr hcross
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have hint_disj : Disjoint intInc (incidentEdges G v.1 ∩ {e₁, e₂}) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hsS, hdS⟩
      have he_cut : e ∈ cutEdges G S := hcut.symm ▸ (Finset.mem_inter.mp h2).2
      rcases (mem_cutEdges_iff G S e).mp he_cut with ⟨_, hnd⟩ | ⟨hns, _⟩
      · exact hnd hdS
      · exact hns hsS
    have hint_card_sum : 3 = intInc.card + (incidentEdges G v.1 ∩ {e₁, e₂}).card := by
      have hc := card_incidentEdges_of_isLooplessCubic hcubic v.1
      rw [← hc]
      nth_rw 1 [hint_part]
      exact Finset.card_union_of_disjoint hint_disj
    let someInc : Finset (Option {e : E // G.src e ∈ S ∧ G.dst e ∈ S}) :=
      (incidentEdges H v).filter (fun x => x.isSome = true)
    let noneInc : Finset (Option {e : E // G.src e ∈ S ∧ G.dst e ∈ S}) :=
      (incidentEdges H v).filter (fun x => x = none)
    have hH_part : incidentEdges H v = someInc ∪ noneInc := by
      ext x; cases x <;> simp [someInc, noneInc]
    have hH_disj : Disjoint someInc noneInc := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_filter.mp h2 with ⟨_, rfl⟩
      exact Bool.noConfusion (Finset.mem_filter.mp h1).2
    have hsome_card : someInc.card = intInc.card := by
      refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
      · exact (x.get (Finset.mem_filter.mp hx).2).1
      · intro x hx
        rcases x with _ | e₀
        · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx).2)
        · have hincH : some e₀ ∈ incidentEdges H v := (Finset.mem_filter.mp hx).1
          rw [incidentEdges, Finset.mem_filter] at hincH
          dsimp [H, closeTwoCut] at hincH
          simp only [Subtype.ext_iff] at hincH
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincH.2⟩, e₀.2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases x₁ with _ | a₁
        · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx₁).2)
        rcases x₂ with _ | a₂
        · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx₂).2)
        exact congrArg some (Subtype.ext heq)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨hincG, hboth⟩
        refine ⟨some ⟨e, hboth⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        rw [incidentEdges, Finset.mem_filter] at hincG ⊢
        dsimp [H, closeTwoCut]
        simp only [Subtype.ext_iff]
        exact ⟨Finset.mem_univ _, hincG.2⟩
    have hnone_eq_cut : noneInc.card = (incidentEdges G v.1 ∩ {e₁, e₂}).card := by
      have he1_iff : e₁ ∈ incidentEdges G v.1 ↔ v = u₁ := by
        rw [mem_incidentEdges_twoCutEnd_iff he₁ v.2]
        exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
      have he2_iff : e₂ ∈ incidentEdges G v.1 ↔ v = u₂ := by
        rw [mem_incidentEdges_twoCutEnd_iff he₂ v.2]
        exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
      have hnone_mem : none ∈ incidentEdges H v ↔ (v = u₂ ∨ v = u₁) := by
        simp [incidentEdges, H, closeTwoCut, eq_comm]
      by_cases hv1 : v = u₁
      · have hv2 : v ≠ u₂ := hv1 ▸ hu_ne
        have he1_in : e₁ ∈ incidentEdges G v.1 := he1_iff.mpr hv1
        have he2_out : e₂ ∉ incidentEdges G v.1 := mt he2_iff.mp hv2
        have hnone_in : none ∈ incidentEdges H v := hnone_mem.mpr (Or.inr hv1)
        have hL : noneInc = {none} := by
          ext x; simp only [noneInc, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hnone_in, h⟩⟩
        have hR : incidentEdges G v.1 ∩ {e₁, e₂} = {e₁} := by
          ext e; by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp [h1, h2, he1_in, he2_out]
        rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
      · by_cases hv2 : v = u₂
        · have he1_out : e₁ ∉ incidentEdges G v.1 := mt he1_iff.mp hv1
          have he2_in : e₂ ∈ incidentEdges G v.1 := he2_iff.mpr hv2
          have hnone_in : none ∈ incidentEdges H v := hnone_mem.mpr (Or.inl hv2)
          have hL : noneInc = {none} := by
            ext x; simp only [noneInc, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hnone_in, h⟩⟩
          have hR : incidentEdges G v.1 ∩ {e₁, e₂} = {e₂} := by
            ext e; by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp [h1, h2, he1_out, he2_in]
          rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
        · have he1_out : e₁ ∉ incidentEdges G v.1 := mt he1_iff.mp hv1
          have he2_out : e₂ ∉ incidentEdges G v.1 := mt he2_iff.mp hv2
          have hnone_out : none ∉ incidentEdges H v := by
            rw [hnone_mem]; rintro (h | h) <;> contradiction
          have hL : noneInc = ∅ := by
            ext x; simp only [noneInc, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hx hxn; exact hnone_out (hxn ▸ hx)
          have hR : incidentEdges G v.1 ∩ {e₁, e₂} = ∅ := by
            ext e; by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp [h1, h2, he1_out, he2_out]
          rw [hL, hR, Finset.card_empty, Finset.card_empty]
    rw [hH_part, Finset.card_union_of_disjoint hH_disj, hsome_card, hnone_eq_cut]
    omega

/-- `closeTwoCut` preserves `IsBridgeless` across any `2`-edge cut of a bridgeless multigraph. -/
theorem isBridgeless_closeTwoCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {S : Finset V} {e₁ e₂ : E} (_hne12 : e₁ ≠ e₂) (hcut : cutEdges G S = {e₁, e₂}) :
    let he₁ : e₁ ∈ cutEdges G S := hcut ▸ by simp
    let he₂ : e₂ ∈ cutEdges G S := hcut ▸ by simp
    IsBridgeless (closeTwoCut G S
      ⟨twoCutEnd G S e₁, (twoCutEnd_spec he₁).1⟩
      ⟨twoCutEnd G S e₂, (twoCutEnd_spec he₂).1⟩) := by
  intro he₁ he₂
  set u₁ : {v : V // v ∈ S} := ⟨twoCutEnd G S e₁, (twoCutEnd_spec he₁).1⟩
  set u₂ : {v : V // v ∈ S} := ⟨twoCutEnd G S e₂, (twoCutEnd_spec he₂).1⟩
  set H := closeTwoCut G S u₁ u₂
  -- Pass via complement if needed so `u₁ ∉ A'`, reducing to 2 clean cases (`u₂ ∉ A'` vs `u₂ ∈ A'`)!
  suffices hno_u₁ :
      ∀ (A' : Finset {v : V // v ∈ S})
        (e₀ : Option {e : E // G.src e ∈ S ∧ G.dst e ∈ S}),
        u₁ ∉ A' → CrossesCut H A' e₀ →
        ∃ e' : Option {e : E // G.src e ∈ S ∧ G.dst e ∈ S}, e' ≠ e₀ ∧ CrossesCut H A' e' by
    intro A' e₀ hcross₀
    by_cases hu₁A : u₁ ∉ A'
    · exact hno_u₁ A' e₀ hu₁A hcross₀
    · push Not at hu₁A
      let A'c := Finset.univ \ A'
      have hu₁Ac : u₁ ∉ A'c := by simp [A'c, hu₁A]
      have hiff : ∀ x, CrossesCut H A'c x ↔ CrossesCut H A' x := by
        intro x; simp only [CrossesCut, A'c, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; tauto
      rcases hno_u₁ A'c e₀ hu₁Ac ((hiff e₀).mpr hcross₀) with ⟨e', hne, hc⟩
      exact ⟨e', hne, (hiff e').mp hc⟩
  intro A' e₀ hu₁A hcross₀
  let A : Finset V := A'.image Subtype.val
  have hA_sub : A ⊆ S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
  have hmem_A : ∀ v : {v : V // v ∈ S}, v.1 ∈ A ↔ v ∈ A' := by
    intro v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, heq⟩; exact (Subtype.ext heq) ▸ hx
    · intro hv; exact ⟨v, hv, rfl⟩
  have hu₁_notA : u₁.1 ∉ A := fun h => hu₁A ((hmem_A u₁).mp h)
  have he₁_no_A : ¬ CrossesCut G A e₁ := by
    rcases (twoCutEnd_spec he₁).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
    · intro hc
      have hsA : G.src e₁ ∉ A := hs.symm ▸ hu₁_notA
      have hdA : G.dst e₁ ∉ A := fun h => hd (hA_sub h)
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> contradiction
    · intro hc
      have hdA : G.dst e₁ ∉ A := hd.symm ▸ hu₁_notA
      have hsA : G.src e₁ ∉ A := fun h => hs (hA_sub h)
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> contradiction
  by_cases hu₂A : u₂ ∈ A'
  · -- `u₁ ∉ A'` and `u₂ ∈ A'`: `none` crosses `A'` in `H`, and `e₂` crosses `A` in `G`!
    have hnone_cross : CrossesCut H A' none := Or.inr ⟨hu₁A, hu₂A⟩
    cases e₀ with
    | some a₀ => exact ⟨none, by simp, hnone_cross⟩
    | none =>
      have hu₂_inA : u₂.1 ∈ A := (hmem_A u₂).mpr hu₂A
      have he₂_cross_A : CrossesCut G A e₂ := by
        rcases (twoCutEnd_spec he₂).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · exact Or.inl ⟨hs.symm ▸ hu₂_inA, fun h => hd (hA_sub h)⟩
        · exact Or.inr ⟨fun h => hs (hA_sub h), hd.symm ▸ hu₂_inA⟩
      rcases hbr A e₂ he₂_cross_A with ⟨g, hne_g2, hg_cross_A⟩
      have hg_ne1 : g ≠ e₁ := fun h => he₁_no_A (h ▸ hg_cross_A)
      have hg_both_S : G.src g ∈ S ∧ G.dst g ∈ S := by
        by_contra hnb
        have hcross_S : CrossesCut G S g := by
          rcases hg_cross_A with ⟨hsA, _⟩ | ⟨_, hdA⟩
          · exact Or.inl ⟨hA_sub hsA, fun hdS => hnb ⟨hA_sub hsA, hdS⟩⟩
          · exact Or.inr ⟨fun hsS => hnb ⟨hsS, hA_sub hdA⟩, hA_sub hdA⟩
        have : g ∈ ({e₁, e₂} : Finset E) := hcut ▸ (mem_cutEdges_iff G S g).mpr hcross_S
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      refine ⟨some ⟨g, hg_both_S⟩, by simp, ?_⟩
      dsimp [CrossesCut, H, closeTwoCut]
      rw [← hmem_A ⟨G.src g, hg_both_S.1⟩, ← hmem_A ⟨G.dst g, hg_both_S.2⟩]
      exact hg_cross_A
  · -- `u₁ ∉ A'` and `u₂ ∉ A'`: neither `none` (in `H`) nor `e₁, e₂` (in `G`) crosses `A'` / `A`!
    cases e₀ with
    | none =>
      rcases hcross₀ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact False.elim (hu₁A h1)
      · exact False.elim (hu₂A h2)
    | some a₀ =>
      have hu₂_notA : u₂.1 ∉ A := fun h => hu₂A ((hmem_A u₂).mp h)
      have he₂_no_A : ¬ CrossesCut G A e₂ := by
        rcases (twoCutEnd_spec he₂).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · intro hc
          have hsA : G.src e₂ ∉ A := hs.symm ▸ hu₂_notA
          have hdA : G.dst e₂ ∉ A := fun h => hd (hA_sub h)
          rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> contradiction
        · intro hc
          have hdA : G.dst e₂ ∉ A := hd.symm ▸ hu₂_notA
          have hsA : G.src e₂ ∉ A := fun h => hs (hA_sub h)
          rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> contradiction
      have ha₀_cross_A : CrossesCut G A a₀.1 := by
        dsimp [CrossesCut, H, closeTwoCut] at hcross₀
        rw [← hmem_A ⟨G.src a₀.1, a₀.2.1⟩, ← hmem_A ⟨G.dst a₀.1, a₀.2.2⟩] at hcross₀
        exact hcross₀
      rcases hbr A a₀.1 ha₀_cross_A with ⟨g, hne_ga, hg_cross_A⟩
      have hg_both_S : G.src g ∈ S ∧ G.dst g ∈ S := by
        by_contra hnb
        have hcross_S : CrossesCut G S g := by
          rcases hg_cross_A with ⟨hsA, _⟩ | ⟨_, hdA⟩
          · exact Or.inl ⟨hA_sub hsA, fun hdS => hnb ⟨hA_sub hsA, hdS⟩⟩
          · exact Or.inr ⟨fun hsS => hnb ⟨hsS, hA_sub hdA⟩, hA_sub hdA⟩
        have : g ∈ ({e₁, e₂} : Finset E) := hcut ▸ (mem_cutEdges_iff G S g).mpr hcross_S
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact he₁_no_A hg_cross_A
        · exact he₂_no_A hg_cross_A
      refine ⟨some ⟨g, hg_both_S⟩, fun h => hne_ga (congrArg (fun x => x.1) (Option.some.inj h)), ?_⟩
      dsimp [CrossesCut, H, closeTwoCut]
      rw [← hmem_A ⟨G.src g, hg_both_S.1⟩, ← hmem_A ⟨G.dst g, hg_both_S.2⟩]
      exact hg_cross_A

/-- Any nowhere-zero `5`-flow on `closeTwoCut G S u₁ u₂` induces a nowhere-zero `5`-flow on
`contractOutside G S` by routing the chord flow `φ none` through `u₁ → none → u₂` along `{e₁, e₂}`. -/
theorem hasNowhereZeroIntFlow_contractOutside_of_closeTwoCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e₁ e₂ : E}
    (hne12 : e₁ ≠ e₂) (hcut : cutEdges G S = {e₁, e₂})
    (hflow :
      let he₁ : e₁ ∈ cutEdges G S := hcut ▸ by simp
      let he₂ : e₂ ∈ cutEdges G S := hcut ▸ by simp
      HasNowhereZeroIntFlow (closeTwoCut G S
        ⟨twoCutEnd G S e₁, (twoCutEnd_spec he₁).1⟩
        ⟨twoCutEnd G S e₂, (twoCutEnd_spec he₂).1⟩) 5) :
    HasNowhereZeroIntFlow (contractOutside G S) 5 := by
  have he₁ : e₁ ∈ cutEdges G S := hcut ▸ by simp
  have he₂ : e₂ ∈ cutEdges G S := hcut ▸ by simp
  set u₁ : {v : V // v ∈ S} := ⟨twoCutEnd G S e₁, (twoCutEnd_spec he₁).1⟩
  set u₂ : {v : V // v ∈ S} := ⟨twoCutEnd G S e₂, (twoCutEnd_spec he₂).1⟩
  set H := closeTwoCut G S u₁ u₂
  set G' := contractOutside G S
  change HasNowhereZeroIntFlow H 5 at hflow
  rw [hasNowhereZeroIntFlow_iff_zmod H (by norm_num : 2 ≤ 5)] at hflow
  rw [hasNowhereZeroIntFlow_iff_zmod G' (by norm_num : 2 ≤ 5)]
  rcases hflow with ⟨φ, hφ_circ, hφ_nz⟩
  set a := φ none
  have ha_nz : a ≠ 0 := hφ_nz none
  -- Classify every `e : ContractOutEdges G S`: either both endpoints lie in `S`, or `e.1 ∈ {e₁, e₂}`!
  have hclass : ∀ e : ContractOutEdges G S,
      (G.src e.1 ∈ S ∧ G.dst e.1 ∈ S) ∨ e.1 = e₁ ∨ e.1 = e₂ := by
    intro e
    by_cases hboth : G.src e.1 ∈ S ∧ G.dst e.1 ∈ S
    · exact Or.inl hboth
    · right
      have hcross : CrossesCut G S e.1 := by
        rcases e.2 with hs | hd
        · exact Or.inl ⟨hs, fun hd => hboth ⟨hs, hd⟩⟩
        · exact Or.inr ⟨fun hs => hboth ⟨hs, hd⟩, hd⟩
      have hm : e.1 ∈ ({e₁, e₂} : Finset E) := hcut ▸ (mem_cutEdges_iff G S e.1).mpr hcross
      simpa using hm
  -- Route `+a` from `u₁ → none` along `e₁`, and `+a` from `none → u₂` along `e₂`
  let ψ : ContractOutEdges G S → ZMod 5 := fun e =>
    if h : G.src e.1 ∈ S ∧ G.dst e.1 ∈ S then φ (some ⟨e.1, h⟩)
    else if e.1 = e₁ then (if G.src e₁ ∈ S then a else -a)
    else (if G.src e₂ ∈ S then -a else a)
  have he₁_not_both : ¬ (G.src e₁ ∈ S ∧ G.dst e₁ ∈ S) := by
    rcases (mem_cutEdges_iff G S e₁).mp he₁ with ⟨_, hnd⟩ | ⟨hns, _⟩
    · exact fun h => hnd h.2
    · exact fun h => hns h.1
  have he₂_not_both : ¬ (G.src e₂ ∈ S ∧ G.dst e₂ ∈ S) := by
    rcases (mem_cutEdges_iff G S e₂).mp he₂ with ⟨_, hnd⟩ | ⟨hns, _⟩
    · exact fun h => hnd h.2
    · exact fun h => hns h.1
  have he₁_S : G.src e₁ ∈ S ∨ G.dst e₁ ∈ S := by
    rcases (mem_cutEdges_iff G S e₁).mp he₁ with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact Or.inl hs
    · exact Or.inr hd
  have he₂_S : G.src e₂ ∈ S ∨ G.dst e₂ ∈ S := by
    rcases (mem_cutEdges_iff G S e₂).mp he₂ with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact Or.inl hs
    · exact Or.inr hd
  let e₁' : ContractOutEdges G S := ⟨e₁, he₁_S⟩
  let e₂' : ContractOutEdges G S := ⟨e₂, he₂_S⟩
  have hne12' : e₁' ≠ e₂' := fun h => hne12 (congrArg Subtype.val h)
  refine ⟨ψ, fun w => ?_, fun e => ?_⟩
  · -- Check circulation conservation via pointwise comparison of `(dst = w) - (src = w)`!
    have hbal :
        ∑ e : ContractOutEdges G S,
          ((if G'.dst e = w then ψ e else 0) - (if G'.src e = w then ψ e else 0)) = 0 := by
      cases w with
      | none =>
        -- Only `e₁'` (`+a` into `none`) and `e₂'` (`-a` out of `none`) touch `none`!
        have hterm_none : ∀ e : ContractOutEdges G S,
            (if G'.dst e = none then ψ e else 0) - (if G'.src e = none then ψ e else 0) =
              (if e = e₁' then a else 0) + (if e = e₂' then -a else 0) := by
          intro e
          rcases hclass e with ⟨hsS, hdS⟩ | h1 | h2
          · have hne1 : e ≠ e₁' := fun h => he₁_not_both (by
              have := congrArg Subtype.val h; dsimp [e₁'] at this; rw [← this]; exact ⟨hsS, hdS⟩)
            have hne2 : e ≠ e₂' := fun h => he₂_not_both (by
              have := congrArg Subtype.val h; dsimp [e₂'] at this; rw [← this]; exact ⟨hsS, hdS⟩)
            dsimp [G', contractOutside]
            simp [hsS, hdS, hne1, hne2]
          · have he_eq : e = e₁' := Subtype.ext h1
            subst he_eq
            rcases (mem_cutEdges_iff G S e₁).mp he₁ with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · dsimp [G', contractOutside, ψ, e₁', e₂']
              simp [Subtype.ext_iff, hs, hd, hne12]
            · dsimp [G', contractOutside, ψ, e₁', e₂']
              simp [Subtype.ext_iff, hs, hd, hne12]
          · have he_eq : e = e₂' := Subtype.ext h2
            subst he_eq
            rcases (mem_cutEdges_iff G S e₂).mp he₂ with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · dsimp [G', contractOutside, ψ, e₁', e₂']
              simp [Subtype.ext_iff, hne12.symm, hs, hd]
            · dsimp [G', contractOutside, ψ, e₁', e₂']
              simp [Subtype.ext_iff, hne12.symm, hs, hd]
        rw [Finset.sum_congr rfl (fun e _ => hterm_none e), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact add_neg_cancel a
      | some v =>
        -- Compare against `hφ_circ v` on `H = closeTwoCut G S u₁ u₂`!
        have hH_zero :
            ∑ x : Option {e : E // G.src e ∈ S ∧ G.dst e ∈ S},
              ((if H.dst x = v then φ x else 0) - (if H.src x = v then φ x else 0)) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hφ_circ v, sub_self]
        rw [Fintype.sum_option] at hH_zero
        -- `none` in `H` contributes `(if u₂ = v then a else 0) - (if u₁ = v then a else 0)`!
        have hnone_H :
            (if H.dst none = v then φ none else 0) - (if H.src none = v then φ none else 0) =
              (if u₂ = v then a else 0) - (if u₁ = v then a else 0) := rfl
        -- Split `∑ e : ContractOutEdges G S` into `e₁'`, `e₂'`, and internal `S`-edges!
        have hterm_some : ∀ e : ContractOutEdges G S,
            (if G'.dst e = some v then ψ e else 0) - (if G'.src e = some v then ψ e else 0) =
              (if h : G.src e.1 ∈ S ∧ G.dst e.1 ∈ S then
                (if H.dst (some ⟨e.1, h⟩) = v then φ (some ⟨e.1, h⟩) else 0) -
                (if H.src (some ⟨e.1, h⟩) = v then φ (some ⟨e.1, h⟩) else 0)
               else 0) +
              (if e = e₁' then -(if u₁ = v then a else 0) else 0) +
              (if e = e₂' then (if u₂ = v then a else 0) else 0) := by
          intro e
          rcases hclass e with ⟨hsS, hdS⟩ | h1 | h2
          · have hne1 : e ≠ e₁' := fun h => he₁_not_both (by
              have := congrArg Subtype.val h; dsimp [e₁'] at this; rw [← this]; exact ⟨hsS, hdS⟩)
            have hne2 : e ≠ e₂' := fun h => he₂_not_both (by
              have := congrArg Subtype.val h; dsimp [e₂'] at this; rw [← this]; exact ⟨hsS, hdS⟩)
            dsimp [G', contractOutside, H, closeTwoCut, ψ]
            simp [hsS, hdS, hne1, hne2]
            rfl
          · have he_eq : e = e₁' := Subtype.ext h1
            subst he_eq
            rcases (twoCutEnd_spec he₁).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
            · have huv : G.src e₁ = v.1 ↔ u₁ = v := by
                rw [hs]; exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
              dsimp [G', contractOutside, ψ, e₁', e₂']
              by_cases h : u₁ = v
              · have hsv : G.src e₁ = v.1 := huv.mpr h
                simp [hd, Subtype.ext_iff, hne12, hsv, h, v.2]
              · have hsv : G.src e₁ ≠ v.1 := mt huv.mp h
                have hsS : G.src e₁ ∈ S := hs.symm ▸ u₁.2
                simp [hsS, hd, Subtype.ext_iff, hne12, hsv, h]
            · have huv : G.dst e₁ = v.1 ↔ u₁ = v := by
                rw [hd]; exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
              dsimp [G', contractOutside, ψ, e₁', e₂']
              by_cases h : u₁ = v
              · have hdv : G.dst e₁ = v.1 := huv.mpr h
                simp [hs, Subtype.ext_iff, hne12, hdv, h, v.2]
              · have hdv : G.dst e₁ ≠ v.1 := mt huv.mp h
                have hdS : G.dst e₁ ∈ S := hd.symm ▸ u₁.2
                simp [hs, hdS, Subtype.ext_iff, hne12, hdv, h]
          · have he_eq : e = e₂' := Subtype.ext h2
            subst he_eq
            rcases (twoCutEnd_spec he₂).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
            · have huv : G.src e₂ = v.1 ↔ u₂ = v := by
                rw [hs]; exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
              dsimp [G', contractOutside, ψ, e₁', e₂']
              by_cases h : u₂ = v
              · have hsv : G.src e₂ = v.1 := huv.mpr h
                simp [hd, Subtype.ext_iff, hne12.symm, hsv, h, v.2]
              · have hsv : G.src e₂ ≠ v.1 := mt huv.mp h
                have hsS : G.src e₂ ∈ S := hs.symm ▸ u₂.2
                simp [hsS, hd, Subtype.ext_iff, hne12.symm, hsv, h]
            · have huv : G.dst e₂ = v.1 ↔ u₂ = v := by
                rw [hd]; exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
              dsimp [G', contractOutside, ψ, e₁', e₂']
              by_cases h : u₂ = v
              · have hdv : G.dst e₂ = v.1 := huv.mpr h
                simp [hs, Subtype.ext_iff, hne12.symm, hdv, h, v.2]
              · have hdv : G.dst e₂ ≠ v.1 := mt huv.mp h
                have hdS : G.dst e₂ ∈ S := hd.symm ▸ u₂.2
                simp [hs, hdS, Subtype.ext_iff, hne12.symm, hdv, h]
        let g : E → ZMod 5 := fun e =>
          if h : G.src e ∈ S ∧ G.dst e ∈ S then
            (if H.dst (some ⟨e, h⟩) = v then φ (some ⟨e, h⟩) else 0) -
            (if H.src (some ⟨e, h⟩) = v then φ (some ⟨e, h⟩) else 0)
          else 0
        have hint_sum :
            (∑ e : ContractOutEdges G S, g e.1) =
            ∑ e₀ : {e : E // G.src e ∈ S ∧ G.dst e ∈ S},
              ((if H.dst (some e₀) = v then φ (some e₀) else 0) -
               (if H.src (some e₀) = v then φ (some e₀) else 0)) := by
          have hL : (∑ e : ContractOutEdges G S, g e.1) = ∑ e : E, g e := by
            rw [← Finset.sum_filter_of_ne (p := fun e : E => G.src e ∈ S ∨ G.dst e ∈ S)]
            · exact (Finset.sum_subtype _
                (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g).symm
            · intro e _ hgnz
              by_cases hb : G.src e ∈ S ∧ G.dst e ∈ S
              · exact Or.inl hb.1
              · exact False.elim (hgnz (by simp [g, hb]))
          have hR :
              (∑ e₀ : {e : E // G.src e ∈ S ∧ G.dst e ∈ S},
                ((if H.dst (some e₀) = v then φ (some e₀) else 0) -
                 (if H.src (some e₀) = v then φ (some e₀) else 0))) =
              ∑ e : E, g e := by
            have hR1 :
                (∑ e₀ : {e : E // G.src e ∈ S ∧ G.dst e ∈ S},
                  ((if H.dst (some e₀) = v then φ (some e₀) else 0) -
                   (if H.src (some e₀) = v then φ (some e₀) else 0))) =
                ∑ e₀ : {e : E // G.src e ∈ S ∧ G.dst e ∈ S}, g e₀.1 := by
              refine Finset.sum_congr rfl fun e₀ _ => ?_
              dsimp [g]; simp [e₀.2]
            rw [hR1, ← Finset.sum_filter_of_ne (p := fun e : E => G.src e ∈ S ∧ G.dst e ∈ S)]
            · exact (Finset.sum_subtype _
                (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g).symm
            · intro e _ hgnz
              by_contra hb
              exact hgnz (by simp [g, hb])
          exact hL.trans hR.symm
        change ∑ e : ContractOutEdges G S,
          ((if G'.dst e = some v then ψ e else 0) - (if G'.src e = some v then ψ e else 0)) = 0
        have hsum_split :
            (∑ e : ContractOutEdges G S,
              ((if G'.dst e = some v then ψ e else 0) - (if G'.src e = some v then ψ e else 0))) =
            (∑ e : ContractOutEdges G S, g e.1) +
              (-(if u₁ = v then a else 0)) + (if u₂ = v then a else 0) := by
          simp_rw [hterm_some]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, g]
        rw [hsum_split, hint_sum]
        rw [hnone_H] at hH_zero
        calc
          (∑ e₀ : {e : E // G.src e ∈ S ∧ G.dst e ∈ S},
              ((if H.dst (some e₀) = v then φ (some e₀) else 0) -
               (if H.src (some e₀) = v then φ (some e₀) else 0))) +
            -(if u₁ = v then a else 0) + (if u₂ = v then a else 0)
            = ((if u₂ = v then a else 0) - (if u₁ = v then a else 0)) +
              ∑ e₀ : {e : E // G.src e ∈ S ∧ G.dst e ∈ S},
                ((if H.dst (some e₀) = v then φ (some e₀) else 0) -
                 (if H.src (some e₀) = v then φ (some e₀) else 0)) := by ring
          _ = 0 := hH_zero
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hbal
    exact sub_eq_zero.mp hbal
  · dsimp [ψ]
    split_ifs with h1 h2 h3 h4
    · exact hφ_nz (some ⟨e.1, h1⟩)
    · exact ha_nz
    · exact neg_ne_zero.mpr ha_nz
    · exact neg_ne_zero.mpr ha_nz
    · exact ha_nz

end TruthMines.TutteFiveFlowConjecture

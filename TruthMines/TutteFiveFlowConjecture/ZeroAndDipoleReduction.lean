import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs
import TruthMines.TutteFiveFlowConjecture.ZModFlowEquiv

/-!
# Cubic `0`-Edge-Cut Component Splitting and `3`-Edge-Connected Dipole Simplicity

1. **`0`-Edge-Cut Induced Cubic Decomposition (`inducedSubgraph`, `hasNowhereZeroIntFlow_five_of_cutEdges_empty`)**:
   if `cutEdges G S = ∅` for nonempty proper `S ⊂ V` in a bridgeless loopless cubic multigraph `G`,
   both `inducedSubgraph G S` and `inducedSubgraph G (Finset.univ \ S)` are strictly smaller
   bridgeless loopless cubic multigraphs whose `5`-flows combine into a `5`-flow on `G`.
2. **`3`-Edge-Connected Cubic Simplicity (`hasGirthAtLeast_three_of_threeEdgeConnected_cubic_no_fiveFlow`)**:
   every `3`-edge-connected loopless cubic multigraph with `¬ HasNowhereZeroIntFlow G 5` satisfies
   `HasGirthAtLeast G 3` (no self-loops and no parallel edges): any parallel edge pair `{u, v}` forces
   `(cutEdges G {u, v}).card ≤ 2`, hence `V = {u, v}` (the `3`-bond dipole, which admits an explicit
   nowhere-zero `5`-flow).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Part 1: `0`-Edge-Cut Induced Cubic Decomposition -/

/-- Induced subgraph of `G` on `S ⊆ V`, retaining edges with both endpoints in `S`. -/
def inducedSubgraph {V E : Type} (G : OrientedGraph V E) (S : Finset V) :
    OrientedGraph {v : V // v ∈ S} {e : E // G.src e ∈ S ∧ G.dst e ∈ S} where
  src e := ⟨G.src e.1, e.2.1⟩
  dst e := ⟨G.dst e.1, e.2.2⟩

lemma card_inducedVerts_lt {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
    (hcompl : (Finset.univ \ S).Nonempty) :
    Fintype.card {v : V // v ∈ S} < Fintype.card V := by
  rw [Fintype.card_coe]
  have hpos : 0 < (Finset.univ \ S).card := Finset.card_pos.mpr hcompl
  have hpart : S.card + (Finset.univ \ S).card = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [add_comm] using h
  omega

lemma isBridgeless_inducedSubgraph_of_cutEdges_empty
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) {S : Finset V}
    (hempty : cutEdges G S = ∅) :
    IsBridgeless (inducedSubgraph G S) := by
  have hno_cross : ∀ e : E, ¬ CrossesCut G S e := by
    intro e hc
    have : e ∈ cutEdges G S := (mem_cutEdges_iff G S e).mpr hc
    rw [hempty] at this
    exact Finset.notMem_empty e this
  intro A' e₀ hcross₀
  let A : Finset V := A'.image Subtype.val
  have hmem_A : ∀ v : {v : V // v ∈ S}, v.1 ∈ A ↔ v ∈ A' := by
    intro v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, heq⟩
      exact (Subtype.ext heq) ▸ hx
    · intro hv
      exact ⟨v, hv, rfl⟩
  have hcross_A : CrossesCut G A e₀.1 := by
    dsimp [CrossesCut, inducedSubgraph] at hcross₀
    rw [← hmem_A ⟨G.src e₀.1, e₀.2.1⟩, ← hmem_A ⟨G.dst e₀.1, e₀.2.2⟩] at hcross₀
    exact hcross₀
  rcases hbr A e₀.1 hcross_A with ⟨e₁, hne₁, hcross₁⟩
  have he₁_S : G.src e₁ ∈ S ∧ G.dst e₁ ∈ S := by
    have hA_sub : A ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact u.2
    rcases hcross₁ with ⟨hsA, _⟩ | ⟨_, hdA⟩
    · have hsS := hA_sub hsA
      exact ⟨hsS, by by_contra hdS; exact hno_cross e₁ (Or.inl ⟨hsS, hdS⟩)⟩
    · have hdS := hA_sub hdA
      exact ⟨by by_contra hsS; exact hno_cross e₁ (Or.inr ⟨hsS, hdS⟩), hdS⟩
  refine ⟨⟨e₁, he₁_S⟩, fun h => hne₁ (congrArg Subtype.val h), ?_⟩
  dsimp [CrossesCut, inducedSubgraph]
  rw [← hmem_A ⟨G.src e₁, he₁_S.1⟩, ← hmem_A ⟨G.dst e₁, he₁_S.2⟩]
  exact hcross₁

lemma isLooplessCubic_inducedSubgraph_of_cutEdges_empty
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) {S : Finset V}
    (hempty : cutEdges G S = ∅) :
    IsLooplessCubic (inducedSubgraph G S) := by
  have hno_cross : ∀ e : E, ¬ CrossesCut G S e := by
    intro e hc
    have : e ∈ cutEdges G S := (mem_cutEdges_iff G S e).mpr hc
    rw [hempty] at this
    exact Finset.notMem_empty e this
  have hboth_S : ∀ {e : E}, (G.src e ∈ S ∨ G.dst e ∈ S) → G.src e ∈ S ∧ G.dst e ∈ S := by
    rintro e (hs | hd)
    · exact ⟨hs, by by_contra hd; exact hno_cross e (Or.inl ⟨hs, hd⟩)⟩
    · exact ⟨by by_contra hs; exact hno_cross e (Or.inr ⟨hs, hd⟩), hd⟩
  refine ⟨fun e h => hcubic.1 e.1 (congrArg Subtype.val h), fun u => ?_⟩
  rcases hcubic.2 u.1 with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
  have hm : ∀ {e : E}, e ∈ ({e₁, e₂, e₃} : Finset E) → G.src e ∈ S ∧ G.dst e ∈ S := by
    intro e he
    have hf : e ∈ Finset.univ.filter (fun e => G.dst e = u.1 ∨ G.src e = u.1) := hinc ▸ he
    rcases (Finset.mem_filter.mp hf).2 with hd | hs
    · exact hboth_S (Or.inr (hd.symm ▸ u.2))
    · exact hboth_S (Or.inl (hs.symm ▸ u.2))
  refine ⟨⟨e₁, hm (by simp)⟩, ⟨e₂, hm (by simp)⟩, ⟨e₃, hm (by simp)⟩,
    fun h => h12 (congrArg Subtype.val h),
    fun h => h13 (congrArg Subtype.val h),
    fun h => h23 (congrArg Subtype.val h), ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, inducedSubgraph, Subtype.ext_iff,
    Finset.mem_insert, Finset.mem_singleton]
  have horig : (G.dst e.1 = u.1 ∨ G.src e.1 = u.1) ↔ e.1 ∈ ({e₁, e₂, e₃} : Finset E) := by
    rw [← hinc, Finset.mem_filter]
    simp
  simpa using horig

private lemma inducedSubgraph_sum_ep
    {V E A : Type} [Fintype E] [DecidableEq V] [AddCommMonoid A]
    (G : OrientedGraph V E) (T : Finset V)
    (hboth : ∀ {e : E}, G.src e ∈ T ∨ G.dst e ∈ T → G.src e ∈ T ∧ G.dst e ∈ T)
    (Ψ : E → A) (ψ : {e : E // G.src e ∈ T ∧ G.dst e ∈ T} → A)
    (hagree : ∀ e : {e : E // G.src e ∈ T ∧ G.dst e ∈ T}, Ψ e.1 = ψ e)
    {v : V} (hv : v ∈ T) :
    (∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), Ψ e =
     ∑ e ∈ Finset.univ.filter (fun e => (inducedSubgraph G T).dst e = ⟨v, hv⟩), ψ e) ∧
    (∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), Ψ e =
     ∑ e ∈ Finset.univ.filter (fun e => (inducedSubgraph G T).src e = ⟨v, hv⟩), ψ e) := by
  constructor
  · refine (Finset.sum_bij (fun e _ => e.1)
      (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
      (fun e he => ?_) (fun e _ => (hagree e).symm)).symm
    · rw [Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_univ _, congrArg Subtype.val he.2⟩
    · rw [Finset.mem_filter] at he
      have heT := hboth (Or.inr (he.2.symm ▸ hv))
      exact ⟨⟨e, heT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he.2⟩, rfl⟩
  · refine (Finset.sum_bij (fun e _ => e.1)
      (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
      (fun e he => ?_) (fun e _ => (hagree e).symm)).symm
    · rw [Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_univ _, congrArg Subtype.val he.2⟩
    · rw [Finset.mem_filter] at he
      have heT := hboth (Or.inl (he.2.symm ▸ hv))
      exact ⟨⟨e, heT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he.2⟩, rfl⟩

/-- **`0`-Edge-Cut Flow Union Theorem**: if `cutEdges G S = ∅` and both `inducedSubgraph G S` and
`inducedSubgraph G (Finset.univ \ S)` admit nowhere-zero `5`-flows, then `G` admits a nowhere-zero
`5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_cutEdges_empty
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} (hempty : cutEdges G S = ∅)
    (h1 : HasNowhereZeroIntFlow (inducedSubgraph G S) 5)
    (h2 : HasNowhereZeroIntFlow (inducedSubgraph G (Finset.univ \ S)) 5) :
    HasNowhereZeroIntFlow G 5 := by
  let Sc : Finset V := Finset.univ \ S
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  rw [hasNowhereZeroIntFlow_iff_zmod (inducedSubgraph G S) (by norm_num : 2 ≤ 5)] at h1
  rw [hasNowhereZeroIntFlow_iff_zmod (inducedSubgraph G Sc) (by norm_num : 2 ≤ 5)] at h2
  rcases h1 with ⟨φ₁, hφ₁_circ, hφ₁_nz⟩
  rcases h2 with ⟨φ₂, hφ₂_circ, hφ₂_nz⟩
  have hno_cross : ∀ e : E, ¬ CrossesCut G S e := by
    intro e hc
    have : e ∈ cutEdges G S := (mem_cutEdges_iff G S e).mpr hc
    rw [hempty] at this
    exact Finset.notMem_empty e this
  have hboth_S : ∀ {e : E}, G.src e ∈ S ∨ G.dst e ∈ S → G.src e ∈ S ∧ G.dst e ∈ S := by
    rintro e (hs | hd)
    · exact ⟨hs, by by_contra hd; exact hno_cross e (Or.inl ⟨hs, hd⟩)⟩
    · exact ⟨by by_contra hs; exact hno_cross e (Or.inr ⟨hs, hd⟩), hd⟩
  have hboth_Sc : ∀ {e : E}, G.src e ∈ Sc ∨ G.dst e ∈ Sc → G.src e ∈ Sc ∧ G.dst e ∈ Sc := by
    rintro e (hs | hd)
    · have hsS : G.src e ∉ S := (Finset.mem_sdiff.mp hs).2
      have hdS : G.dst e ∉ S := fun hd => hno_cross e (Or.inr ⟨hsS, hd⟩)
      exact ⟨hs, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdS⟩⟩
    · have hdS : G.dst e ∉ S := (Finset.mem_sdiff.mp hd).2
      have hsS : G.src e ∉ S := fun hs => hno_cross e (Or.inl ⟨hs, hdS⟩)
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsS⟩, hd⟩
  have hsplit : ∀ e : E, (G.src e ∈ S ∧ G.dst e ∈ S) ∨ (G.src e ∈ Sc ∧ G.dst e ∈ Sc) := by
    intro e
    by_cases hs : G.src e ∈ S
    · exact Or.inl (hboth_S (Or.inl hs))
    · exact Or.inr (hboth_Sc (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩)))
  let φ : E → ZMod 5 := fun e =>
    if h : G.src e ∈ S ∧ G.dst e ∈ S then φ₁ ⟨e, h⟩
    else φ₂ ⟨e, (hsplit e).resolve_left h⟩
  have hagree₁ : ∀ e : {e : E // G.src e ∈ S ∧ G.dst e ∈ S}, φ e.1 = φ₁ e := fun e => by
    dsimp [φ]; simp [e.2]
  have hagree₂ : ∀ e : {e : E // G.src e ∈ Sc ∧ G.dst e ∈ Sc}, φ e.1 = φ₂ e := fun e => by
    have hnotS : ¬ (G.src e.1 ∈ S ∧ G.dst e.1 ∈ S) := fun h => (Finset.mem_sdiff.mp e.2.1).2 h.1
    dsimp [φ]; simp [hnotS]
  refine ⟨φ, fun v => ?_, fun e => ?_⟩
  · by_cases hv : v ∈ S
    · rcases inducedSubgraph_sum_ep G S hboth_S φ φ₁ hagree₁ hv with ⟨hd, hs⟩
      rw [hd, hs]
      exact hφ₁_circ ⟨v, hv⟩
    · have hvSc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rcases inducedSubgraph_sum_ep G Sc hboth_Sc φ φ₂ hagree₂ hvSc with ⟨hd, hs⟩
      rw [hd, hs]
      exact hφ₂_circ ⟨v, hvSc⟩
  · by_cases h : G.src e ∈ S ∧ G.dst e ∈ S
    · dsimp [φ]; simp [h, hφ₁_nz]
    · dsimp [φ]; simp [h, hφ₂_nz]

/-! ### Part 2: `3`-Edge-Connected Loopless Cubic Graphs without `5`-Flows Are Simple -/

/-- **`3`-Edge-Connected Cubic Simplicity (`HasGirthAtLeast G 3`)**:
every `3`-edge-connected loopless cubic multigraph `G` satisfying `¬ HasNowhereZeroIntFlow G 5`
has no self-loops (`m = 1`) and no parallel edges (`m = 2`). -/
theorem hasGirthAtLeast_three_of_threeEdgeConnected_cubic_no_fiveFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hconn3 : ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (cutEdges G S).card)
    (hnot5 : ¬ HasNowhereZeroIntFlow G 5) :
    HasGirthAtLeast G 3 := by
  intro m hm1 hm3 htrail
  rcases htrail with ⟨_, v, cEdge, he_inj, hcycle⟩
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl
  · -- `m = 1`: self-loop contradicts `hcubic.1`
    have h01 : (0 : ZMod 1) + 1 = 0 := by decide
    rcases hcycle 0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [h01] at hd; exact hcubic.1 (cEdge 0) (hs.trans hd.symm)
    · rw [h01] at hs; exact hcubic.1 (cEdge 0) (hs.trans hd.symm)
  · -- `m = 2`: parallel edge pair `{p₀, p₁}` between `u = v 0` and `w = v 1`
    set u := v 0
    set w := v 1
    set p₀ := cEdge 0
    set p₁ := cEdge 1
    have hp_ne : p₀ ≠ p₁ := fun h => (by decide : (0 : ZMod 2) ≠ 1) (he_inj h)
    have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hp₀_ep : (G.src p₀ = u ∧ G.dst p₀ = w) ∨ (G.src p₀ = w ∧ G.dst p₀ = u) := by
      simpa [p₀, u, w, h01] using hcycle 0
    have hp₁_ep : (G.src p₁ = w ∧ G.dst p₁ = u) ∨ (G.src p₁ = u ∧ G.dst p₁ = w) := by
      simpa [p₁, u, w, h11] using hcycle 1
    have huw_ne : u ≠ w := by
      intro heq
      rcases hp₀_ep with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact hcubic.1 p₀ (hs.trans (heq.trans hd.symm))
      · exact hcubic.1 p₀ (hs.trans (heq.symm.trans hd.symm))
    have hp_in_S : ∀ e ∈ ({p₀, p₁} : Finset E), G.src e ∈ ({u, w} : Finset V) ∧ G.dst e ∈ ({u, w} : Finset V) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rcases hp₀_ep with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd]
      · rcases hp₁_ep with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd]
    have hp_inc_u : ({p₀, p₁} : Finset E) ⊆ incidentEdges G u := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [incidentEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases he with rfl | rfl
      · rcases hp₀_ep with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact Or.inr hs
        · exact Or.inl hd
      · rcases hp₁_ep with ⟨_, hd⟩ | ⟨hs, _⟩
        · exact Or.inl hd
        · exact Or.inr hs
    have hp_inc_w : ({p₀, p₁} : Finset E) ⊆ incidentEdges G w := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [incidentEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases he with rfl | rfl
      · rcases hp₀_ep with ⟨_, hd⟩ | ⟨hs, _⟩
        · exact Or.inl hd
        · exact Or.inr hs
      · rcases hp₁_ep with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact Or.inr hs
        · exact Or.inl hd
    -- `cutEdges G {u, w} ⊆ (incidentEdges G u \ {p₀, p₁}) ∪ (incidentEdges G w \ {p₀, p₁})` has card ≤ 2!
    have hcut_sub : cutEdges G {u, w} ⊆
        (incidentEdges G u \ {p₀, p₁}) ∪ (incidentEdges G w \ {p₀, p₁}) := by
      intro e he
      have hnot_p : e ∉ ({p₀, p₁} : Finset E) := by
        intro hp
        rcases hp_in_S e hp with ⟨hs, hd⟩
        rcases (mem_cutEdges_iff G {u, w} e).mp he with ⟨_, hd'⟩ | ⟨hs', _⟩
        · exact hd' hd
        · exact hs' hs
      have hin_uw : G.src e ∈ ({u, w} : Finset V) ∨ G.dst e ∈ ({u, w} : Finset V) := by
        rcases (mem_cutEdges_iff G {u, w} e).mp he with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact Or.inl hs
        · exact Or.inr hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin_uw
      rcases hin_uw with (hs | hs) | (hd | hd)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs⟩, hnot_p⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs⟩, hnot_p⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hd⟩, hnot_p⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hd⟩, hnot_p⟩)
    have hcut_le2 : (cutEdges G {u, w}).card ≤ 2 := by
      have hc1 : (incidentEdges G u \ {p₀, p₁}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hp_inc_u,
          card_incidentEdges_of_isLooplessCubic hcubic u, Finset.card_pair hp_ne]
      have hc2 : (incidentEdges G w \ {p₀, p₁}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hp_inc_w,
          card_incidentEdges_of_isLooplessCubic hcubic w, Finset.card_pair hp_ne]
      calc
        (cutEdges G {u, w}).card
          ≤ ((incidentEdges G u \ {p₀, p₁}) ∪ (incidentEdges G w \ {p₀, p₁})).card :=
            Finset.card_le_card hcut_sub
        _ ≤ (incidentEdges G u \ {p₀, p₁}).card + (incidentEdges G w \ {p₀, p₁}).card :=
            Finset.card_union_le _ _
        _ = 2 := by omega
    -- `3`-edge-connectivity forces `Finset.univ \ {u, w} = ∅`, i.e., `Finset.univ = {u, w}`!
    have huniv_eq : (Finset.univ : Finset V) = {u, w} := by
      by_contra hne_univ
      have hnemp_c : (Finset.univ \ ({u, w} : Finset V)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hne_univ
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) (Finset.subset_univ _)
      have hge3 := hconn3 {u, w} (by simp) hnemp_c
      omega
    -- On `V = {u, w}`, `incidentEdges G u = Finset.univ` has cardinality `3`, so `G` is the 3-bond dipole!
    have hmem_uw : ∀ y : V, y = u ∨ y = w := by
      intro y
      have hy : y ∈ ({u, w} : Finset V) := huniv_eq ▸ Finset.mem_univ y
      simpa using hy
    have hall_ep : ∀ e : E,
        (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u) := by
      intro e
      rcases hmem_uw (G.src e) with hs | hs <;> rcases hmem_uw (G.dst e) with hd | hd
      · exact False.elim (hcubic.1 e (hs.trans hd.symm))
      · exact Or.inl ⟨hs, hd⟩
      · exact Or.inr ⟨hs, hd⟩
      · exact False.elim (hcubic.1 e (hs.trans hd.symm))
    rcases hcubic.2 u with ⟨e₁, e₂, e₃, h12, h13, h23, hinc_u⟩
    have huniv_E : (Finset.univ : Finset E) = {e₁, e₂, e₃} := by
      rw [← hinc_u]
      ext e
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
      rcases hall_ep e with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact Or.inr hs
      · exact Or.inl hd
    -- Explicit nowhere-zero `(ZMod 5)`-flow on `{e₁, e₂, e₃}` (`+1, +1, -2` from `u` to `w`)!
    apply hnot5
    rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
    let dir (e : E) : ZMod 5 := if G.src e = u then 1 else -1
    let val (e : E) : ZMod 5 := if e = e₁ then 1 else if e = e₂ then 1 else -2
    let φ (e : E) : ZMod 5 := dir e * val e
    refine ⟨φ, fun x => ?_, fun e => ?_⟩
    · have hx : x = u ∨ x = w := hmem_uw x
      have hterm_u : ∀ e : E,
          (if G.dst e = u then φ e else 0) - (if G.src e = u then φ e else 0) = -val e := by
        intro e
        rcases hall_ep e with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · simp [φ, dir, hs, hd, huw_ne.symm]
        · simp [φ, dir, hs, hd, huw_ne.symm]
      have hterm_w : ∀ e : E,
          (if G.dst e = w then φ e else 0) - (if G.src e = w then φ e else 0) = val e := by
        intro e
        rcases hall_ep e with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · simp [φ, dir, hs, hd, huw_ne]
        · simp [φ, dir, hs, hd, huw_ne, huw_ne.symm]
      have hdiff_zero :
          (∑ e ∈ Finset.univ.filter (fun e => G.dst e = x), φ e) -
          (∑ e ∈ Finset.univ.filter (fun e => G.src e = x), φ e) = 0 := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        have hv1 : val e₁ = 1 := by simp [val]
        have hv2 : val e₂ = 1 := by simp [val, h12.symm]
        have hv3 : val e₃ = -2 := by simp [val, h13.symm, h23.symm]
        rcases hx with rfl | rfl
        · rw [Finset.sum_congr rfl (fun e _ => hterm_u e), huniv_E,
            Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton, hv1, hv2, hv3]
          decide
        · rw [Finset.sum_congr rfl (fun e _ => hterm_w e), huniv_E,
            Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton]
          simp only [↓reduceIte, h12.symm, h13.symm, h23.symm]
          decide
      exact sub_eq_zero.mp hdiff_zero
    · have hdir_nz : dir e ≠ 0 := by dsimp [dir]; split_ifs <;> decide
      have hval_nz : val e ≠ 0 := by dsimp [val]; split_ifs <;> decide
      have hmul_nz : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
      exact hmul_nz (dir e) (val e) hdir_nz hval_nz

end TruthMines.TutteFiveFlowConjecture

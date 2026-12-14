import Mathlib.Data.Fintype.Sum
import TruthMines.TutteFiveFlowConjecture.FourCycleStructure

/-!
# Horizontal `4`-Cycle Smoothing Multigraph: Cubic and Bridgeless Preservation

Given `D : FourCycleData G` on a finite loopless cubic graph `G` of girth `≥ 4`, defines the
`(|V| - 4)`-vertex smoothed multigraph `D.smoothGraph` obtained by deleting the `4`-cycle
`C = univ.image D.v` and adding the two horizontal edges `(D.extNbr 0, D.extNbr 1)` and
`(D.extNbr 2, D.extNbr 3)`. Proves:

1. `D.card_remVerts_lt`: `Fintype.card {u : V // u ∈ D.remVerts} < Fintype.card V`.
2. `D.isLooplessCubic_smoothGraph`: `IsLooplessCubic D.smoothGraph`.
3. `D.isBridgeless_smoothGraph`: if `G` is bridgeless and quasi-`4`-edge-connected
   (`(cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (univ \ S).card ≤ 1`), then `IsBridgeless D.smoothGraph`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

namespace FourCycleData

/-- The `4`-vertex cycle set `C = univ.image D.v`. -/
def cycleVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G) : Finset V :=
  Finset.univ.image D.v

/-- Complement vertex set `T = univ \ D.cycleVerts` (`|T| = |V| - 4`). -/
def remVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G) : Finset V :=
  Finset.univ \ D.cycleVerts

/-- External neighbor `D.extNbr i` viewed in `{u : V // u ∈ D.remVerts}`. -/
def wSub {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G) (i : ZMod 4) :
    {u : V // u ∈ D.remVerts} :=
  ⟨D.extNbr i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, D.extNbr_notMem i⟩⟩

lemma card_remVerts_lt {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G) :
    Fintype.card {u : V // u ∈ D.remVerts} < Fintype.card V := by
  rw [Fintype.card_coe]
  have hmem0 : D.v 0 ∈ D.cycleVerts := Finset.mem_image_of_mem D.v (Finset.mem_univ 0)
  have hpos : 0 < D.cycleVerts.card := Finset.card_pos.mpr ⟨D.v 0, hmem0⟩
  have hpart : D.remVerts.card + D.cycleVerts.card = Fintype.card V := by
    dsimp [remVerts]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  omega

/-- Horizontal `4`-cycle smoothing multigraph on `D.remVerts`, retaining internal `D.remVerts` edges
as `Sum.inl e` and adding `Sum.inr false = (w 0 → w 1)` and `Sum.inr true = (w 2 → w 3)`. -/
def smoothGraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G) :
    OrientedGraph {u : V // u ∈ D.remVerts}
      ({e : E // G.src e ∈ D.remVerts ∧ G.dst e ∈ D.remVerts} ⊕ Bool) where
  src
    | Sum.inl e => ⟨G.src e.1, e.2.1⟩
    | Sum.inr false => D.wSub 0
    | Sum.inr true => D.wSub 2
  dst
    | Sum.inl e => ⟨G.dst e.1, e.2.2⟩
    | Sum.inr false => D.wSub 1
    | Sum.inr true => D.wSub 3

lemma cEdge_ne_spoke {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G) (j i : ZMod 4) :
    D.cEdge j ≠ D.spoke i := by
  intro heq
  have hdC : G.src (D.cEdge j) ∈ D.cycleVerts ∧ G.dst (D.cEdge j) ∈ D.cycleVerts := by
    rcases D.cEdge_ep j with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
      exact ⟨hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _),
        hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _)⟩
  rw [heq] at hdC
  rcases D.spoke_ep i with ⟨_, hd⟩ | ⟨_, hs⟩
  · exact D.extNbr_notMem i (hd ▸ hdC.2)
  · exact D.extNbr_notMem i (hs ▸ hdC.1)

/-- `D.smoothGraph` is loopless cubic whenever `G` is loopless cubic. -/
theorem isLooplessCubic_smoothGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G) (hcubic : IsLooplessCubic G) :
    IsLooplessCubic D.smoothGraph := by
  set T := D.remVerts
  set H := D.smoothGraph
  refine ⟨fun x => ?_, fun u => ?_⟩
  · cases x with
    | inl e => exact fun h => hcubic.1 e.1 (congrArg Subtype.val h)
    | inr b =>
      cases b
      · intro h
        have h01 : (0 : ZMod 4) + 1 = 1 := by decide
        exact D.extNbr_adj_ne 0 (h01 ▸ congrArg Subtype.val h)
      · intro h
        have h23 : (2 : ZMod 4) + 1 = 3 := by decide
        exact D.extNbr_adj_ne 2 (h23 ▸ congrArg Subtype.val h)
  · apply Finset.card_eq_three.mp
    change (incidentEdges H u).card = 3
    have hu_notC : u.1 ∉ D.cycleVerts := (Finset.mem_sdiff.mp u.2).2
    have hu_ne_v : ∀ j : ZMod 4, D.v j ≠ u.1 :=
      fun j h => hu_notC (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ j))
    have hcEdge_not_inc : ∀ j : ZMod 4, D.cEdge j ∉ incidentEdges G u.1 := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with hd | hs <;>
        rcases D.cEdge_ep j with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
      · exact hu_ne_v (j + 1) (hd'.symm.trans hd)
      · exact hu_ne_v j (hd'.symm.trans hd)
      · exact hu_ne_v j (hs'.symm.trans hs)
      · exact hu_ne_v (j + 1) (hs'.symm.trans hs)
    have hspoke_inc_iff : ∀ i : ZMod 4, D.spoke i ∈ incidentEdges G u.1 ↔ D.extNbr i = u.1 := by
      intro i
      rw [incidentEdges, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rcases D.spoke_ep i with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · rw [hs, hd]
        exact ⟨fun h => h.resolve_right (hu_ne_v i), Or.inl⟩
      · rw [hd, hs]
        exact ⟨fun h => h.resolve_left (hu_ne_v i), Or.inr⟩
    let intInc : Finset E := (incidentEdges G u.1).filter (fun e => G.src e ∈ T ∧ G.dst e ∈ T)
    let spkIdx : Finset (ZMod 4) := Finset.univ.filter (fun i => D.extNbr i = u.1)
    have hG_part : incidentEdges G u.1 = intInc ∪ spkIdx.image D.spoke := by
      ext e
      simp only [intInc, spkIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hinc
        rcases D.edge_trichotomy e with hboth | ⟨j, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inl ⟨hinc, hboth⟩
        · exact False.elim (hcEdge_not_inc j hinc)
        · exact Or.inr ⟨i, (hspoke_inc_iff i).mp hinc, rfl⟩
      · rintro (⟨hinc, _⟩ | ⟨i, hi, rfl⟩)
        · exact hinc
        · exact (hspoke_inc_iff i).mpr hi
    have hG_disj : Disjoint intInc (spkIdx.image D.spoke) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hsT, hdT⟩
      rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
      · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ i))
      · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ i))
    have hG_sum : 3 = intInc.card + spkIdx.card := by
      have hc := card_incidentEdges_of_isLooplessCubic hcubic u.1
      rw [← hc, hG_part, Finset.card_union_of_disjoint hG_disj,
        Finset.card_image_of_injective _ D.spoke_inj]
    -- Partition `incidentEdges H u` into `Sum.inl` and `Sum.inr`
    let inlSet := (incidentEdges H u).filter (fun x => Sum.isLeft x = true)
    let inrSet := (incidentEdges H u).filter (fun x => Sum.isRight x = true)
    have hH_part : incidentEdges H u = inlSet ∪ inrSet := by
      ext x; cases x <;> simp [inlSet, inrSet]
    have hH_disj : Disjoint inlSet inrSet := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      cases x
      · exact Bool.noConfusion (Finset.mem_filter.mp h2).2
      · exact Bool.noConfusion (Finset.mem_filter.mp h1).2
    have hinl_card : inlSet.card = intInc.card := by
      refine (Finset.card_bij (fun (e : E) (he : e ∈ intInc) =>
          (Sum.inl ⟨e, (Finset.mem_filter.mp he).2⟩ :
            {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Bool))
        (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun x hx => ?_)).symm
      · rcases Finset.mem_filter.mp he with ⟨hinc, hboth⟩
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        rw [incidentEdges, Finset.mem_filter] at hinc ⊢
        dsimp [H, smoothGraph]
        simp only [Subtype.ext_iff]
        exact ⟨Finset.mem_univ _, hinc.2⟩
      · exact congrArg Subtype.val (Sum.inl.inj h)
      · rcases x with e₀ | b
        · have hincH := (Finset.mem_filter.mp hx).1
          rw [incidentEdges, Finset.mem_filter] at hincH
          dsimp [H, smoothGraph] at hincH
          simp only [Subtype.ext_iff] at hincH
          exact ⟨e₀.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincH.2⟩, e₀.2⟩, rfl⟩
        · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx).2)
    have hinr_card : inrSet.card = spkIdx.card := by
      have hinr_eq : inrSet = ((Finset.univ : Finset Bool).filter (fun b =>
          if b = false then (D.extNbr 1 = u.1 ∨ D.extNbr 0 = u.1)
          else (D.extNbr 3 = u.1 ∨ D.extNbr 2 = u.1))).image Sum.inr := by
        ext x
        simp only [inrSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        cases x with
        | inl e₀ => simp
        | inr b =>
          simp only [Sum.isRight_inr, and_true, Sum.inr.injEq, exists_eq_right]
          cases b <;>
          · dsimp [incidentEdges, H, smoothGraph, wSub]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
      rw [hinr_eq, Finset.card_image_of_injective _ Sum.inr_injective]
      have hbool_univ : (Finset.univ : Finset Bool) = {false, true} := by decide
      have hz4_univ : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      have h01_ne : D.extNbr 0 ≠ D.extNbr 1 := by
        have h : (0 : ZMod 4) + 1 = 1 := by decide
        exact h ▸ D.extNbr_adj_ne 0
      have h23_ne : D.extNbr 2 ≠ D.extNbr 3 := by
        have h : (2 : ZMod 4) + 1 = 3 := by decide
        exact h ▸ D.extNbr_adj_ne 2
      have hnot_both01 : ¬ (D.extNbr 0 = u.1 ∧ D.extNbr 1 = u.1) :=
        fun ⟨h0, h1⟩ => h01_ne (h0.trans h1.symm)
      have hnot_both23 : ¬ (D.extNbr 2 = u.1 ∧ D.extNbr 3 = u.1) :=
        fun ⟨h2, h3⟩ => h23_ne (h2.trans h3.symm)
      rw [Finset.card_filter, hbool_univ, Finset.sum_pair (by decide : false ≠ true)]
      dsimp only [spkIdx]
      rw [Finset.card_filter, hz4_univ,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      by_cases h0 : D.extNbr 0 = u.1 <;>
      by_cases h1 : D.extNbr 1 = u.1 <;>
      by_cases h2 : D.extNbr 2 = u.1 <;>
      by_cases h3 : D.extNbr 3 = u.1 <;>
      (try exact False.elim (hnot_both01 ⟨h0, h1⟩)) <;>
      (try exact False.elim (hnot_both23 ⟨h2, h3⟩)) <;>
      simp [h0, h1, h2, h3]
    rw [hH_part, Finset.card_union_of_disjoint hH_disj, hinl_card, hinr_card]
    omega

private lemma fourCycle_smoothing_cut_cases :
    ∀ (m0 m1 m2 m3 : Bool),
      (b2n (m0 != m1) + b2n (m2 != m3) = 1 →
        (b2n (false != m0) + b2n (false != m1) + b2n (false != m2) + b2n (false != m3) = 1) ∨
        (b2n (true != m0) + b2n (true != m1) + b2n (true != m2) + b2n (true != m3) = 1)) ∧
      (b2n (m0 != m1) + b2n (m2 != m3) = 0 →
        (b2n (false != m0) + b2n (false != m1) + b2n (false != m2) + b2n (false != m3) = 0) ∨
        (b2n (true != m0) + b2n (true != m1) + b2n (true != m2) + b2n (true != m3) = 0) ∨
        (b2n (true != m0) + b2n (true != m1) + b2n (false != m2) + b2n (false != m3) = 0) ∨
        (b2n (false != m0) + b2n (false != m1) + b2n (true != m2) + b2n (true != m3) = 0)) := by
  decide

/-- `D.smoothGraph` is bridgeless whenever `G` is bridgeless and quasi-`4`-edge-connected. -/
theorem isBridgeless_smoothGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FourCycleData G)
    (hbr : IsBridgeless G)
    (hquasi4 : ∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) :
    IsBridgeless D.smoothGraph := by
  classical
  set T := D.remVerts
  set H := D.smoothGraph
  have hno_bridge_G : ∀ S : Finset V, (cutEdges G S).card ≠ 1 := by
    intro S h1
    rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
    have hc₀ : CrossesCut G S e₀ := (mem_cutEdges_iff G S e₀).mp (he₀ ▸ Finset.mem_singleton_self e₀)
    rcases hbr S e₀ hc₀ with ⟨e', hne, hc'⟩
    have hm' : e' ∈ ({e₀} : Finset E) := he₀ ▸ (mem_cutEdges_iff G S e').mpr hc'
    exact hne (Finset.mem_singleton.mp hm')
  suffices hno_one : ∀ A' : Finset {u : V // u ∈ T}, (cutEdges H A').card ≠ 1 by
    intro A' e₀ hc₀
    have he₀_mem : e₀ ∈ cutEdges H A' := (mem_cutEdges_iff H A' e₀).mpr hc₀
    have hge1 : 1 ≤ (cutEdges H A').card := Finset.card_pos.mpr ⟨e₀, he₀_mem⟩
    have hne1 := hno_one A'
    have hgt1 : 1 < (cutEdges H A').card := by omega
    rcases Finset.exists_mem_ne hgt1 e₀ with ⟨e', he'_mem, hne'⟩
    exact ⟨e', hne', (mem_cutEdges_iff H A' e').mp he'_mem⟩
  intro A' hcard1
  let A : Finset V := A'.image Subtype.val
  have hA_sub : A ⊆ T := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
  have hmem_A : ∀ u : {u : V // u ∈ T}, u.1 ∈ A ↔ u ∈ A' := by
    intro u; rw [Finset.mem_image]
    exact ⟨fun ⟨x, hx, heq⟩ => (Subtype.ext heq) ▸ hx, fun hu => ⟨u, hu, rfl⟩⟩
  have hv_notA : ∀ j : ZMod 4, D.v j ∉ A := by
    intro j hj
    exact (Finset.mem_sdiff.mp (hA_sub hj)).2 (Finset.mem_image_of_mem D.v (Finset.mem_univ j))
  let IntCut : Finset E := Finset.univ.filter
    (fun e : E => (G.src e ∈ T ∧ G.dst e ∈ T) ∧ CrossesCut G A e)
  set t := IntCut.card
  let m : ZMod 4 → Bool := fun i => decide (D.extNbr i ∈ A)
  -- Express `(cutEdges H A').card = t + b2n (m 0 != m 1) + b2n (m 2 != m 3)`
  have hH_cut_card : (cutEdges H A').card = t + (b2n (m 0 != m 1) + b2n (m 2 != m 3)) := by
    let inlCut := (cutEdges H A').filter (fun x => Sum.isLeft x = true)
    let inrCut := (cutEdges H A').filter (fun x => Sum.isRight x = true)
    have hpart : cutEdges H A' = inlCut ∪ inrCut := by
      ext x; cases x <;> simp [inlCut, inrCut]
    have hdisj : Disjoint inlCut inrCut := by
      rw [Finset.disjoint_left]
      intro x h1 h2; cases x
      · exact Bool.noConfusion (Finset.mem_filter.mp h2).2
      · exact Bool.noConfusion (Finset.mem_filter.mp h1).2
    have hinl : inlCut.card = t := by
      refine (Finset.card_bij (fun (e : E) (he : e ∈ IntCut) =>
          (Sum.inl ⟨e, (Finset.mem_filter.mp he).2.1⟩ :
            {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Bool))
        (fun e he => ?_) (fun e₁ _ e₂ _ h => congrArg Subtype.val (Sum.inl.inj h))
        (fun x hx => ?_)).symm
      · rcases Finset.mem_filter.mp he with ⟨_, hboth, hcross⟩
        refine Finset.mem_filter.mpr ⟨(mem_cutEdges_iff H A' _).mpr ?_, rfl⟩
        dsimp [CrossesCut, H, smoothGraph]
        rw [← hmem_A ⟨G.src e, hboth.1⟩, ← hmem_A ⟨G.dst e, hboth.2⟩]
        exact hcross
      · rcases x with e₀ | b
        · have hcH := (mem_cutEdges_iff H A' _).mp (Finset.mem_filter.mp hx).1
          dsimp [CrossesCut, H, smoothGraph] at hcH
          rw [← hmem_A ⟨G.src e₀.1, e₀.2.1⟩, ← hmem_A ⟨G.dst e₀.1, e₀.2.2⟩] at hcH
          exact ⟨e₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀.2, hcH⟩, rfl⟩
        · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx).2)
    have hinr : inrCut.card = b2n (m 0 != m 1) + b2n (m 2 != m 3) := by
      have hinr_eq : inrCut = ((Finset.univ : Finset Bool).filter (fun b =>
          if b = false then (m 0 != m 1) = true else (m 2 != m 3) = true)).image Sum.inr := by
        ext x
        simp only [inrCut, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          mem_cutEdges_iff]
        cases x with
        | inl _ => simp
        | inr b =>
          cases b
          · simp only [Sum.isRight_inr, and_true, Sum.inr.injEq, exists_eq_right, ↓reduceIte]
            dsimp [CrossesCut, H, smoothGraph]
            rw [← hmem_A (D.wSub 0), ← hmem_A (D.wSub 1)]
            dsimp [wSub, m]
            by_cases h0 : D.extNbr 0 ∈ A <;> by_cases h1 : D.extNbr 1 ∈ A <;> simp [h0, h1]
          · simp only [Sum.isRight_inr, and_true, Sum.inr.injEq, exists_eq_right,
              Bool.true_eq_false, ↓reduceIte]
            dsimp [CrossesCut, H, smoothGraph]
            rw [← hmem_A (D.wSub 2), ← hmem_A (D.wSub 3)]
            dsimp [wSub, m]
            by_cases h2 : D.extNbr 2 ∈ A <;> by_cases h3 : D.extNbr 3 ∈ A <;> simp [h2, h3]
      rw [hinr_eq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_filter]
      have hbu : (Finset.univ : Finset Bool) = {false, true} := by decide
      rw [hbu, Finset.sum_pair (by decide : false ≠ true)]
      dsimp [b2n]
    rw [hpart, Finset.card_union_of_disjoint hdisj, hinl, hinr]
  -- Exact cut-cardinality formula in `G` for `S_c c := A ∪ {v j | c j = true}`!
  let S_c (c : ZMod 4 → Bool) : Finset V :=
    A ∪ (Finset.univ.filter (fun j : ZMod 4 => c j = true)).image D.v
  have hmem_Sc_T : ∀ (c : ZMod 4 → Bool) {x : V}, x ∈ T → (x ∈ S_c c ↔ x ∈ A) := by
    intro c x hxT
    simp only [S_c, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine or_iff_left ?_
    rintro ⟨j, _, rfl⟩
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_image_of_mem D.v (Finset.mem_univ j))
  have hmem_Sc_v : ∀ (c : ZMod 4 → Bool) (j : ZMod 4), D.v j ∈ S_c c ↔ c j = true := by
    intro c j
    simp only [S_c, Finset.mem_union, hv_notA j, false_or, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hij⟩; exact D.v_inj hij ▸ hi
    · intro hj; exact ⟨j, hj, rfl⟩
  have hG_cut_card : ∀ c : ZMod 4 → Bool,
      (cutEdges G (S_c c)).card =
        t +
        (b2n (c 0 != c 1) + b2n (c 1 != c 2) + b2n (c 2 != c 3) + b2n (c 3 != c 0)) +
        (b2n (c 0 != m 0) + b2n (c 1 != m 1) + b2n (c 2 != m 2) + b2n (c 3 != m 3)) := by
    intro c
    let cSet : Finset E :=
      (Finset.univ.filter (fun j : ZMod 4 => (c j != c (j + 1)) = true)).image D.cEdge
    let spSet : Finset E :=
      (Finset.univ.filter (fun i : ZMod 4 => (c i != m i) = true)).image D.spoke
    have hcut_eq : cutEdges G (S_c c) = IntCut ∪ (cSet ∪ spSet) := by
      ext e
      simp only [mem_cutEdges_iff, IntCut, cSet, spSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      rcases D.edge_trichotomy e with ⟨hsT, hdT⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
      · have hnc : ∀ j : ZMod 4, D.cEdge j ≠ e := by
          intro j hj; rw [← hj] at hsT
          rcases D.cEdge_ep j with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
            exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
        have hns : ∀ i : ZMod 4, D.spoke i ≠ e := by
          intro i hi; rw [← hi] at hsT hdT
          rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
          · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
          · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
        have hcr_iff : CrossesCut G (S_c c) e ↔ CrossesCut G A e := by
          dsimp [CrossesCut]; rw [hmem_Sc_T c hsT, hmem_Sc_T c hdT]
        have hbothT : G.src e ∈ T ∧ G.dst e ∈ T := ⟨hsT, hdT⟩
        simp [hcr_iff, hbothT, hnc, hns]
      · have hnT : ¬ (G.src (D.cEdge j) ∈ T ∧ G.dst (D.cEdge j) ∈ T) := by
          intro ⟨hsT, _⟩
          rcases D.cEdge_ep j with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
            exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
        have hns : ∀ i : ZMod 4, D.spoke i ≠ D.cEdge j := fun i h => D.cEdge_ne_spoke j i h.symm
        have hcr_iff : CrossesCut G (S_c c) (D.cEdge j) ↔ (c j != c (j + 1)) = true := by
          dsimp [CrossesCut]
          rcases D.cEdge_ep j with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [hs, hd, hmem_Sc_v c j, hmem_Sc_v c (j + 1)]
            cases (c j) <;> cases (c (j + 1)) <;> simp
          · rw [hs, hd, hmem_Sc_v c (j + 1), hmem_Sc_v c j]
            cases (c j) <;> cases (c (j + 1)) <;> simp
        simp [hnT, hns, hcr_iff, D.cEdge_inj.eq_iff]
      · have hnT : ¬ (G.src (D.spoke i) ∈ T ∧ G.dst (D.spoke i) ∈ T) := by
          intro ⟨hsT, hdT⟩
          rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
          · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
          · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
        have hnc : ∀ j : ZMod 4, D.cEdge j ≠ D.spoke i := fun j => D.cEdge_ne_spoke j i
        have hwT : D.extNbr i ∈ T := (D.wSub i).2
        have hcr_iff : CrossesCut G (S_c c) (D.spoke i) ↔ (c i != m i) = true := by
          dsimp [CrossesCut]
          rcases D.spoke_ep i with ⟨hs, hd⟩ | ⟨hd, hs⟩
          · rw [hs, hd, hmem_Sc_v c i, hmem_Sc_T c hwT]
            dsimp [m]; by_cases hwA : D.extNbr i ∈ A <;> cases (c i) <;> simp [hwA]
          · rw [hs, hd, hmem_Sc_v c i, hmem_Sc_T c hwT]
            dsimp [m]; by_cases hwA : D.extNbr i ∈ A <;> cases (c i) <;> simp [hwA]
        simp [hnT, hnc, hcr_iff, D.spoke_inj.eq_iff]
    have hdisj_c_sp : Disjoint cSet spSet := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
      exact D.cEdge_ne_spoke j i hi.symm
    have hdisj_int : Disjoint IntCut (cSet ∪ spSet) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨⟨hsT, hdT⟩, _⟩
      rcases Finset.mem_union.mp h2 with hc | hs
      · rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
        rcases D.cEdge_ep j with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
          exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
      · rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
        rcases D.spoke_ep i with ⟨hs', _⟩ | ⟨hd', _⟩
        · exact (Finset.mem_sdiff.mp hsT).2 (hs' ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
        · exact (Finset.mem_sdiff.mp hdT).2 (hd' ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
    have hz4_u : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have hc_card : cSet.card =
        b2n (c 0 != c 1) + b2n (c 1 != c 2) + b2n (c 2 != c 3) + b2n (c 3 != c 0) := by
      rw [Finset.card_image_of_injective _ D.cEdge_inj, Finset.card_filter, hz4_u,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h01 : (0 : ZMod 4) + 1 = 1 := by decide
      have h12 : (1 : ZMod 4) + 1 = 2 := by decide
      have h23 : (2 : ZMod 4) + 1 = 3 := by decide
      have h30 : (3 : ZMod 4) + 1 = 0 := by decide
      rw [h01, h12, h23, h30]
      dsimp [b2n]
      cases (c 0 != c 1) <;> cases (c 1 != c 2) <;> cases (c 2 != c 3) <;> cases (c 3 != c 0) <;> omega
    have hsp_card : spSet.card =
        b2n (c 0 != m 0) + b2n (c 1 != m 1) + b2n (c 2 != m 2) + b2n (c 3 != m 3) := by
      rw [Finset.card_image_of_injective _ D.spoke_inj, Finset.card_filter, hz4_u,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp [b2n]
      cases (c 0 != m 0) <;> cases (c 1 != m 1) <;> cases (c 2 != m 2) <;> cases (c 3 != m 3) <;> omega
    rw [hcut_eq, Finset.card_union_of_disjoint hdisj_int,
      Finset.card_union_of_disjoint hdisj_c_sp, hc_card, hsp_card, ← add_assoc]
  -- Now finish `hcard1 : (cutEdges H A').card = 1`!
  rw [hH_cut_card] at hcard1
  rcases fourCycle_smoothing_cut_cases (m 0) (m 1) (m 2) (m 3) with ⟨hcase1, hcase0⟩
  by_cases ht0 : t = 0
  · have hbm : b2n (m 0 != m 1) + b2n (m 2 != m 3) = 1 := by omega
    rcases hcase1 hbm with hf | htr
    · exact hno_bridge_G (S_c (fun _ => false)) (by rw [hG_cut_card]; dsimp [b2n] at *; omega)
    · exact hno_bridge_G (S_c (fun _ => true)) (by rw [hG_cut_card]; dsimp [b2n] at *; omega)
  · have ht1 : t = 1 ∧ b2n (m 0 != m 1) + b2n (m 2 != m 3) = 0 := by omega
    rcases hcase0 ht1.2 with hf | htr | h01_mask | h23_mask
    · exact hno_bridge_G (S_c (fun _ => false)) (by rw [hG_cut_card]; dsimp [b2n] at *; omega)
    · exact hno_bridge_G (S_c (fun _ => true)) (by rw [hG_cut_card]; dsimp [b2n] at *; omega)
    · -- `c = (true, true, false, false)` gives a `3`-cut with `{v 0, v 1}` inside and `{v 2, v 3}` outside!
      let c₀₁ : ZMod 4 → Bool := fun j => decide (j = 0 ∨ j = 1)
      have hc_vals : c₀₁ 0 = true ∧ c₀₁ 1 = true ∧ c₀₁ 2 = false ∧ c₀₁ 3 = false := by decide
      have hcut3 : (cutEdges G (S_c c₀₁)).card ≤ 3 := by
        rw [hG_cut_card, hc_vals.1, hc_vals.2.1, hc_vals.2.2.1, hc_vals.2.2.2]
        dsimp [b2n] at *; omega
      have hge2_in : 2 ≤ (S_c c₀₁).card :=
        Finset.one_lt_card.mpr ⟨D.v 0, (hmem_Sc_v c₀₁ 0).mpr hc_vals.1,
          D.v 1, (hmem_Sc_v c₀₁ 1).mpr hc_vals.2.1,
          fun h => (by decide : (0 : ZMod 4) ≠ 1) (D.v_inj h)⟩
      have hge2_out : 2 ≤ (Finset.univ \ S_c c₀₁).card :=
        Finset.one_lt_card.mpr
          ⟨D.v 2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hmem_Sc_v, hc_vals.2.2.1]; decide⟩,
           D.v 3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hmem_Sc_v, hc_vals.2.2.2]; decide⟩,
           fun h => (by decide : (2 : ZMod 4) ≠ 3) (D.v_inj h)⟩
      rcases hquasi4 (S_c c₀₁) hcut3 with hle1 | hle1 <;> omega
    · -- `c = (false, false, true, true)` gives a `3`-cut with `{v 2, v 3}` inside and `{v 0, v 1}` outside!
      let c₂₃ : ZMod 4 → Bool := fun j => decide (j = 2 ∨ j = 3)
      have hc_vals : c₂₃ 0 = false ∧ c₂₃ 1 = false ∧ c₂₃ 2 = true ∧ c₂₃ 3 = true := by decide
      have hcut3 : (cutEdges G (S_c c₂₃)).card ≤ 3 := by
        rw [hG_cut_card, hc_vals.1, hc_vals.2.1, hc_vals.2.2.1, hc_vals.2.2.2]
        dsimp [b2n] at *; omega
      have hge2_in : 2 ≤ (S_c c₂₃).card :=
        Finset.one_lt_card.mpr ⟨D.v 2, (hmem_Sc_v c₂₃ 2).mpr hc_vals.2.2.1,
          D.v 3, (hmem_Sc_v c₂₃ 3).mpr hc_vals.2.2.2,
          fun h => (by decide : (2 : ZMod 4) ≠ 3) (D.v_inj h)⟩
      have hge2_out : 2 ≤ (Finset.univ \ S_c c₂₃).card :=
        Finset.one_lt_card.mpr
          ⟨D.v 0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hmem_Sc_v, hc_vals.1]; decide⟩,
           D.v 1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hmem_Sc_v, hc_vals.2.1]; decide⟩,
           fun h => (by decide : (0 : ZMod 4) ≠ 1) (D.v_inj h)⟩
      rcases hquasi4 (S_c c₂₃) hcut3 with hle1 | hle1 <;> omega

end FourCycleData

end TruthMines.TutteFiveFlowConjecture

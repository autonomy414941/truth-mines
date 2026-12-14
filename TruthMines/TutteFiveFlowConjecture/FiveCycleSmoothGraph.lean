import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import TruthMines.TutteFiveFlowConjecture.FiveCycleStructure

/-!
# `5`-Cycle Tripod-and-Chord Suppression Multigraph: Cubic and Bridgeless Preservation

Given `D : FiveCycleData G` on a finite loopless cubic graph `G` of girth `≥ 5`, defines the
`(|V| - 4)`-vertex suppressed cubic multigraph `D.suppressGraph` on vertex type
`Option {u : V // u ∈ D.remVerts}` obtained by deleting the `5`-cycle `C = univ.image D.v`,
introducing one new cubic vertex `none` joined to `D.extNbr 0, D.extNbr 1, D.extNbr 2`, and adding
the chord `(D.extNbr 3, D.extNbr 4)`. Proves:

1. `D.card_suppressVerts_lt`: `Fintype.card (Option {u : V // u ∈ D.remVerts}) < Fintype.card V`.
2. `D.isLooplessCubic_suppressGraph`: `IsLooplessCubic D.suppressGraph`.
3. `D.isBridgeless_suppressGraph`: if `G` is bridgeless and quasi-`4`-edge-connected, then
   `IsBridgeless D.suppressGraph`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

namespace FiveCycleData

/-- The `5`-vertex cycle set `C = univ.image D.v`. -/
def cycleVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) : Finset V :=
  Finset.univ.image D.v

/-- Complement vertex set `T = univ \ D.cycleVerts` (`|T| = |V| - 5`). -/
def remVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) : Finset V :=
  Finset.univ \ D.cycleVerts

/-- External neighbor `D.extNbr i` viewed in `{u : V // u ∈ D.remVerts}`. -/
def wSub {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) (i : ZMod 5) :
    {u : V // u ∈ D.remVerts} :=
  ⟨D.extNbr i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, D.extNbr_notMem i⟩⟩

lemma card_cycleVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) :
    D.cycleVerts.card = 5 := by
  dsimp [cycleVerts]
  rw [Finset.card_image_of_injective _ D.v_inj, Finset.card_univ, ZMod.card]

lemma card_suppressVerts_lt {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) :
    Fintype.card (Option {u : V // u ∈ D.remVerts}) < Fintype.card V := by
  rw [Fintype.card_option, Fintype.card_coe]
  have hpart : D.remVerts.card + D.cycleVerts.card = Fintype.card V := by
    dsimp [remVerts]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hc5 := D.card_cycleVerts
  omega

/-- `5`-cycle tripod-and-chord suppression multigraph on `Option {u : V // u ∈ D.remVerts}`,
retaining internal `D.remVerts` edges as `Sum.inl e` and adding:
- `Sum.inr 0`: `none → some (w 0)`
- `Sum.inr 1`: `none → some (w 1)`
- `Sum.inr 2`: `none → some (w 2)`
- `Sum.inr 3`: `some (w 3) → some (w 4)`. -/
def suppressGraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) :
    OrientedGraph (Option {u : V // u ∈ D.remVerts})
      ({e : E // G.src e ∈ D.remVerts ∧ G.dst e ∈ D.remVerts} ⊕ Fin 4) where
  src
    | Sum.inl e => some ⟨G.src e.1, e.2.1⟩
    | Sum.inr ⟨0, _⟩ => none
    | Sum.inr ⟨1, _⟩ => none
    | Sum.inr ⟨2, _⟩ => none
    | Sum.inr ⟨3, _⟩ => some (D.wSub 3)
  dst
    | Sum.inl e => some ⟨G.dst e.1, e.2.2⟩
    | Sum.inr ⟨0, _⟩ => some (D.wSub 0)
    | Sum.inr ⟨1, _⟩ => some (D.wSub 1)
    | Sum.inr ⟨2, _⟩ => some (D.wSub 2)
    | Sum.inr ⟨3, _⟩ => some (D.wSub 4)

lemma cEdge_ne_spoke {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) (j i : ZMod 5) :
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
/-- `D.suppressGraph` is loopless cubic whenever `G` is loopless cubic. -/
theorem isLooplessCubic_suppressGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G) (hcubic : IsLooplessCubic G) :
    IsLooplessCubic D.suppressGraph := by
  set T := D.remVerts
  set H := D.suppressGraph
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  refine ⟨fun x => ?_, fun z => ?_⟩
  · cases x with
    | inl e =>
      intro h
      exact hcubic.1 e.1 (congrArg Subtype.val (Option.some.inj h))
    | inr k =>
      rcases hfin4 k with rfl | rfl | rfl | rfl
      · intro h; simp [H, suppressGraph] at h
      · intro h; simp [H, suppressGraph] at h
      · intro h; simp [H, suppressGraph] at h
      · intro h
        have h34 : (3 : ZMod 5) ≠ 4 := by decide
        exact h34 (D.extNbr_inj (congrArg Subtype.val (Option.some.inj h)))
  · apply Finset.card_eq_three.mp
    change (incidentEdges H z).card = 3
    cases z with
    | none =>
      have hnone_eq : incidentEdges H none = {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
        ext x
        simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        cases x with
        | inl e => simp [H, suppressGraph]
        | inr k =>
          rcases hfin4 k with rfl | rfl | rfl | rfl <;>
            simp [H, suppressGraph]
      rw [hnone_eq, Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    | some u =>
      have hu_notC : u.1 ∉ D.cycleVerts := (Finset.mem_sdiff.mp u.2).2
      have hu_ne_v : ∀ j : ZMod 5, D.v j ≠ u.1 :=
        fun j h => hu_notC (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ j))
      have hcEdge_not_inc : ∀ j : ZMod 5, D.cEdge j ∉ incidentEdges G u.1 := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with hd | hs <;>
          rcases D.cEdge_ep j with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
        · exact hu_ne_v (j + 1) (hd'.symm.trans hd)
        · exact hu_ne_v j (hd'.symm.trans hd)
        · exact hu_ne_v j (hs'.symm.trans hs)
        · exact hu_ne_v (j + 1) (hs'.symm.trans hs)
      have hspoke_inc_iff : ∀ i : ZMod 5, D.spoke i ∈ incidentEdges G u.1 ↔ D.extNbr i = u.1 := by
        intro i
        rw [incidentEdges, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        rcases D.spoke_ep i with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · rw [hs, hd]; exact ⟨fun h => h.resolve_right (hu_ne_v i), Or.inl⟩
        · rw [hd, hs]; exact ⟨fun h => h.resolve_left (hu_ne_v i), Or.inr⟩
      let intInc : Finset E := (incidentEdges G u.1).filter (fun e => G.src e ∈ T ∧ G.dst e ∈ T)
      let spkIdx : Finset (ZMod 5) := Finset.univ.filter (fun i => D.extNbr i = u.1)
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
      let inlSet := (incidentEdges H (some u)).filter (fun x => Sum.isLeft x = true)
      let inrSet := (incidentEdges H (some u)).filter (fun x => Sum.isRight x = true)
      have hH_part : incidentEdges H (some u) = inlSet ∪ inrSet := by
        ext x; cases x <;> simp [inlSet, inrSet]
      have hH_disj : Disjoint inlSet inrSet := by
        rw [Finset.disjoint_left]
        intro x h1 h2; cases x
        · exact Bool.noConfusion (Finset.mem_filter.mp h2).2
        · exact Bool.noConfusion (Finset.mem_filter.mp h1).2
      have hinl_card : inlSet.card = intInc.card := by
        refine (Finset.card_bij (fun (e : E) (he : e ∈ intInc) =>
            (Sum.inl ⟨e, (Finset.mem_filter.mp he).2⟩ :
              {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Fin 4))
          (fun e he => ?_) (fun e₁ _ e₂ _ h => congrArg Subtype.val (Sum.inl.inj h))
          (fun x hx => ?_)).symm
        · rcases Finset.mem_filter.mp he with ⟨hinc, hboth⟩
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          rw [incidentEdges, Finset.mem_filter] at hinc ⊢
          dsimp [H, suppressGraph]
          simp only [Option.some.injEq, Subtype.ext_iff]
          exact ⟨Finset.mem_univ _, hinc.2⟩
        · rcases x with e₀ | k
          · have hincH := (Finset.mem_filter.mp hx).1
            rw [incidentEdges, Finset.mem_filter] at hincH
            dsimp [H, suppressGraph] at hincH
            simp only [Option.some.injEq, Subtype.ext_iff] at hincH
            exact ⟨e₀.1, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincH.2⟩, e₀.2⟩, rfl⟩
          · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx).2)
      have hinr_card : inrSet.card = spkIdx.card := by
        let pFin : Fin 4 → Prop := fun k =>
          if k = 0 then D.extNbr 0 = u.1
          else if k = 1 then D.extNbr 1 = u.1
          else if k = 2 then D.extNbr 2 = u.1
          else (D.extNbr 4 = u.1 ∨ D.extNbr 3 = u.1)
        have hinr_eq : inrSet = ((Finset.univ : Finset (Fin 4)).filter pFin).image Sum.inr := by
          ext x
          simp only [inrSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          cases x with
          | inl _ => simp
          | inr k =>
            simp only [Sum.isRight_inr, and_true, Sum.inr.injEq, exists_eq_right]
            rcases hfin4 k with rfl | rfl | rfl | rfl <;>
            · dsimp [incidentEdges, H, suppressGraph, wSub, pFin]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq,
                Subtype.ext_iff, reduceCtorEq, or_false]
        rw [hinr_eq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_filter]
        have hf4_u : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        have hz5_u : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
        have hnot_both34 : ¬ (D.extNbr 3 = u.1 ∧ D.extNbr 4 = u.1) :=
          fun ⟨h3, h4⟩ => (by decide : (3 : ZMod 5) ≠ 4) (D.extNbr_inj (h3.trans h4.symm))
        rw [hf4_u, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        dsimp only [spkIdx, pFin]
        rw [Finset.card_filter, hz5_u,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        by_cases h0 : D.extNbr 0 = u.1 <;>
        by_cases h1 : D.extNbr 1 = u.1 <;>
        by_cases h2 : D.extNbr 2 = u.1 <;>
        by_cases h3 : D.extNbr 3 = u.1 <;>
        by_cases h4 : D.extNbr 4 = u.1 <;>
        (try exact False.elim (hnot_both34 ⟨h3, h4⟩)) <;>
        simp [h0, h1, h2, h3, h4]
      rw [hH_part, Finset.card_union_of_disjoint hH_disj, hinl_card, hinr_card]
      omega
/-- `D.suppressGraph` is bridgeless whenever `G` is bridgeless and quasi-`4`-edge-connected. -/
theorem isBridgeless_suppressGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G)
    (hbr : IsBridgeless G)
    (hquasi4 : ∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) :
    IsBridgeless D.suppressGraph := by
  classical
  set T := D.remVerts
  set H := D.suppressGraph
  have hno_bridge_G : ∀ S : Finset V, (cutEdges G S).card ≠ 1 := by
    intro S h1
    rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
    have hc₀ : CrossesCut G S e₀ := (mem_cutEdges_iff G S e₀).mp (he₀ ▸ Finset.mem_singleton_self e₀)
    rcases hbr S e₀ hc₀ with ⟨e', hne, hc'⟩
    have hm' : e' ∈ ({e₀} : Finset E) := he₀ ▸ (mem_cutEdges_iff G S e').mpr hc'
    exact hne (Finset.mem_singleton.mp hm')
  have hno_one_none_out :
      ∀ A' : Finset (Option {u : V // u ∈ T}), none ∉ A' → (cutEdges H A').card ≠ 1 := by
    intro A' hnone_out hcard1
    let R' : Finset {u : V // u ∈ T} := Finset.univ.filter (fun u => some u ∈ A')
    let A : Finset V := R'.image Subtype.val
    have hA_sub : A ⊆ T := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
    have hmem_A : ∀ u : {u : V // u ∈ T}, u.1 ∈ A ↔ some u ∈ A' := by
      intro u
      simp only [A, R', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, heq⟩ => (Subtype.ext heq) ▸ hx, fun hu => ⟨u, hu, rfl⟩⟩
    have hv_notA : ∀ j : ZMod 5, D.v j ∉ A := by
      intro j hj
      exact (Finset.mem_sdiff.mp (hA_sub hj)).2 (Finset.mem_image_of_mem D.v (Finset.mem_univ j))
    let IntCut : Finset E := Finset.univ.filter
      (fun e : E => (G.src e ∈ T ∧ G.dst e ∈ T) ∧ CrossesCut G A e)
    set t := IntCut.card
    let m : ZMod 5 → Bool := fun i => decide (D.extNbr i ∈ A)
    have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    -- 1. Count `(cutEdges H A').card = t + b2n (m 0) + b2n (m 1) + b2n (m 2) + b2n (m 3 != m 4)`
    have hH_cut :
        (cutEdges H A').card =
          t + (b2n (m 0) + b2n (m 1) + b2n (m 2) + b2n (m 3 != m 4)) := by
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
              {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Fin 4))
          (fun e he => ?_) (fun e₁ _ e₂ _ h => congrArg Subtype.val (Sum.inl.inj h))
          (fun x hx => ?_)).symm
        · rcases Finset.mem_filter.mp he with ⟨_, hboth, hcross⟩
          refine Finset.mem_filter.mpr ⟨(mem_cutEdges_iff H A' _).mpr ?_, rfl⟩
          dsimp [CrossesCut, H, suppressGraph]
          rw [← hmem_A ⟨G.src e, hboth.1⟩, ← hmem_A ⟨G.dst e, hboth.2⟩]
          exact hcross
        · rcases x with e₀ | k
          · have hcH := (mem_cutEdges_iff H A' _).mp (Finset.mem_filter.mp hx).1
            dsimp [CrossesCut, H, suppressGraph] at hcH
            rw [← hmem_A ⟨G.src e₀.1, e₀.2.1⟩, ← hmem_A ⟨G.dst e₀.1, e₀.2.2⟩] at hcH
            exact ⟨e₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀.2, hcH⟩, rfl⟩
          · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx).2)
      let pCut : Fin 4 → Bool := fun k =>
        if k = 0 then m 0 else if k = 1 then m 1 else if k = 2 then m 2 else (m 3 != m 4)
      have hinr : inrCut.card = b2n (m 0) + b2n (m 1) + b2n (m 2) + b2n (m 3 != m 4) := by
        have hinr_eq : inrCut =
            ((Finset.univ : Finset (Fin 4)).filter (fun k => pCut k = true)).image Sum.inr := by
          ext x
          simp only [inrCut, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            mem_cutEdges_iff]
          cases x with
          | inl _ => simp
          | inr k =>
            simp only [Sum.isRight_inr, and_true, Sum.inr.injEq, exists_eq_right]
            rcases hfin4 k with rfl | rfl | rfl | rfl
            · dsimp [CrossesCut, H, suppressGraph, pCut]
              rw [← hmem_A (D.wSub 0)]; dsimp [wSub, m]
              by_cases h0 : D.extNbr 0 ∈ A <;> simp [hnone_out, h0]
            · dsimp [CrossesCut, H, suppressGraph, pCut]
              rw [← hmem_A (D.wSub 1)]; dsimp [wSub, m]
              by_cases h1 : D.extNbr 1 ∈ A <;> simp [hnone_out, h1]
            · dsimp [CrossesCut, H, suppressGraph, pCut]
              rw [← hmem_A (D.wSub 2)]; dsimp [wSub, m]
              by_cases h2 : D.extNbr 2 ∈ A <;> simp [hnone_out, h2]
            · dsimp [CrossesCut, H, suppressGraph, pCut]
              rw [← hmem_A (D.wSub 3), ← hmem_A (D.wSub 4)]; dsimp [wSub, m]
              by_cases h3 : D.extNbr 3 ∈ A <;> by_cases h4 : D.extNbr 4 ∈ A <;> simp [h3, h4]
        rw [hinr_eq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_filter]
        have hf4_u : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        rw [hf4_u, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        dsimp [pCut, b2n]
        omega
      rw [hpart, Finset.card_union_of_disjoint hdisj, hinl, hinr]
    -- 2. Count `(cutEdges G A).card = t + b2n (m 0) + b2n (m 1) + b2n (m 2) + b2n (m 3) + b2n (m 4)`
    have hG_cut :
        (cutEdges G A).card =
          t + (b2n (m 0) + b2n (m 1) + b2n (m 2) + b2n (m 3) + b2n (m 4)) := by
      let spSet : Finset E :=
        (Finset.univ.filter (fun i : ZMod 5 => m i = true)).image D.spoke
      have hcut_eq : cutEdges G A = IntCut ∪ spSet := by
        ext e
        simp only [mem_cutEdges_iff, IntCut, spSet, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image]
        rcases D.edge_trichotomy e with ⟨hsT, hdT⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
        · have hns : ∀ i : ZMod 5, D.spoke i ≠ e := by
            intro i hi; rw [← hi] at hsT hdT
            rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
            · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
            · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
          have hbothT : G.src e ∈ T ∧ G.dst e ∈ T := ⟨hsT, hdT⟩
          simp [hbothT, hns]
        · have hnT : ¬ (G.src (D.cEdge j) ∈ T ∧ G.dst (D.cEdge j) ∈ T) := by
            intro ⟨hsT, _⟩
            rcases D.cEdge_ep j with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
              exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
          have hns : ∀ i : ZMod 5, D.spoke i ≠ D.cEdge j := fun i h => D.cEdge_ne_spoke j i h.symm
          have hncr : ¬ CrossesCut G A (D.cEdge j) := by
            dsimp [CrossesCut]
            rcases D.cEdge_ep j with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
              simp [hs, hd, hv_notA]
          simp [hnT, hns, hncr]
        · have hnT : ¬ (G.src (D.spoke i) ∈ T ∧ G.dst (D.spoke i) ∈ T) := by
            intro ⟨hsT, hdT⟩
            rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
            · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
            · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
          have hcr_iff : CrossesCut G A (D.spoke i) ↔ m i = true := by
            dsimp [CrossesCut, m]
            rcases D.spoke_ep i with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;>
            · rw [hs, hd]
              by_cases hwA : D.extNbr i ∈ A <;> simp [hv_notA i, hwA]
          simp [hnT, hcr_iff, D.spoke_inj.eq_iff]
      have hdisj_int_sp : Disjoint IntCut spSet := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rcases (Finset.mem_filter.mp h1).2.1 with ⟨hsT, hdT⟩
        rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
        rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
        · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
        · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
      rw [hcut_eq, Finset.card_union_of_disjoint hdisj_int_sp]
      change t + spSet.card = _
      dsimp only [spSet]
      rw [Finset.card_image_of_injective _ D.spoke_inj, Finset.card_filter]
      have hz5_u : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
      rw [hz5_u, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp [b2n]
      omega
    -- 3. Case-split on `(m 3, m 4)`!
    by_cases hboth34 : m 3 = true ∧ m 4 = true
    · rcases hboth34 with ⟨hm3, hm4⟩
      have hGA3 : (cutEdges G A).card ≤ 3 := by
        rw [hH_cut, hm3, hm4] at hcard1
        rw [hG_cut, hm3, hm4]
        dsimp [b2n] at hcard1 ⊢
        omega
      have hw3_A : D.extNbr 3 ∈ A := of_decide_eq_true hm3
      have hw4_A : D.extNbr 4 ∈ A := of_decide_eq_true hm4
      have hw34_ne : D.extNbr 3 ≠ D.extNbr 4 :=
        fun h => (by decide : (3 : ZMod 5) ≠ 4) (D.extNbr_inj h)
      have hcardA_ge2 : 2 ≤ A.card := by
        have hsub : ({D.extNbr 3, D.extNbr 4} : Finset V) ⊆ A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc2 : ({D.extNbr 3, D.extNbr 4} : Finset V).card = 2 := Finset.card_pair hw34_ne
        rw [← hc2]
        exact Finset.card_le_card hsub
      have hcardComp_ge5 : 5 ≤ (Finset.univ \ A).card := by
        have hsub : D.cycleVerts ⊆ Finset.univ \ A := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notA j⟩
        rw [← D.card_cycleVerts]
        exact Finset.card_le_card hsub
      rcases hquasi4 A hGA3 with hle1 | hle1 <;> omega
    · have hb34_eq : b2n (m 3) + b2n (m 4) = b2n (m 3 != m 4) := by
        cases h3 : m 3 <;> cases h4 : m 4
        · rfl
        · rfl
        · rfl
        · exact False.elim (hboth34 ⟨h3, h4⟩)
      have hGA1 : (cutEdges G A).card = 1 := by
        rw [hG_cut]; rw [hH_cut] at hcard1; omega
      exact hno_bridge_G A hGA1
  suffices hno_one : ∀ A' : Finset (Option {u : V // u ∈ T}), (cutEdges H A').card ≠ 1 by
    intro A' e₀ hc₀
    have he₀_mem : e₀ ∈ cutEdges H A' := (mem_cutEdges_iff H A' e₀).mpr hc₀
    have hge1 : 1 ≤ (cutEdges H A').card := Finset.card_pos.mpr ⟨e₀, he₀_mem⟩
    have hgt1 : 1 < (cutEdges H A').card := by
      have hne1 := hno_one A'; omega
    rcases Finset.exists_mem_ne hgt1 e₀ with ⟨e', he'_mem, hne'⟩
    exact ⟨e', hne', (mem_cutEdges_iff H A' e').mp he'_mem⟩
  intro A'
  by_cases hnone : none ∈ A'
  · have hsym : cutEdges H (Finset.univ \ A') = cutEdges H A' := by
      ext x
      simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← hsym]
    exact hno_one_none_out (Finset.univ \ A') (by simp [hnone])
  · exact hno_one_none_out A' hnone

end FiveCycleData

end TruthMines.TutteFiveFlowConjecture

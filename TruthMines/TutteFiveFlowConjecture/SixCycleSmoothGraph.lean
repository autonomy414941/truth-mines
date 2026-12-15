import Mathlib.Data.Fintype.Sum
import TruthMines.TutteFiveFlowConjecture.SixCycleStructure

/-!
# `6`-Cycle `3`-Chord Smoothing Multigraph: Cubic and Bridgeless Preservation

Given `D : SixCycleData G` on a finite loopless cubic graph `G` of girth `≥ 6`, defines the
`(|V| - 6)`-vertex smoothed cubic multigraph `D.smoothGraph` on vertex type
`{u : V // u ∈ D.remVerts}` obtained by deleting the `6`-cycle `C = univ.image D.v` and adding
three pairwise-disjoint chords `(D.extNbr 0, D.extNbr 1)`, `(D.extNbr 2, D.extNbr 3)`, and
`(D.extNbr 4, D.extNbr 5)`. Proves:

1. `D.card_remVerts_lt`: `Fintype.card {u : V // u ∈ D.remVerts} < Fintype.card V`.
2. `D.isLooplessCubic_smoothGraph`: `IsLooplessCubic D.smoothGraph`.
3. `D.isBridgeless_smoothGraph`: if `G` is bridgeless and quasi-`4`-edge-connected, then
   `IsBridgeless D.smoothGraph`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma b2n_or_of_not_and (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    b2n (a || b) = b2n a + b2n b := by
  cases a <;> cases b <;> simp [b2n] at h ⊢

private lemma sixCycle_chord_bridge_cases :
    ∀ (m0 m1 m2 m3 m4 m5 : Bool),
      b2n m0 + b2n m1 + b2n m2 + b2n m3 + b2n m4 + b2n m5 ≤ 3 →
      ((b2n (m0 != m1) + b2n (m2 != m3) + b2n (m4 != m5) = 0 →
          b2n m0 + b2n m1 + b2n m2 + b2n m3 + b2n m4 + b2n m5 = 0 ∨
          b2n m0 + b2n m1 + b2n m2 + b2n m3 + b2n m4 + b2n m5 = 2) ∧
       (b2n (m0 != m1) + b2n (m2 != m3) + b2n (m4 != m5) = 1 →
          b2n m0 + b2n m1 + b2n m2 + b2n m3 + b2n m4 + b2n m5 = 1 ∨
          b2n m0 + b2n m1 + b2n m2 + b2n m3 + b2n m4 + b2n m5 = 3)) := by
  decide

namespace SixCycleData

/-- The `6`-vertex cycle set `C = univ.image D.v`. -/
def cycleVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G) : Finset V :=
  Finset.univ.image D.v

/-- Complement vertex set `T = univ \ D.cycleVerts` (`|T| = |V| - 6`). -/
def remVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G) : Finset V :=
  Finset.univ \ D.cycleVerts

/-- External neighbor `D.extNbr i` viewed in `{u : V // u ∈ D.remVerts}`. -/
def wSub {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G) (i : ZMod 6) :
    {u : V // u ∈ D.remVerts} :=
  ⟨D.extNbr i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, D.extNbr_notMem i⟩⟩

lemma card_cycleVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G) :
    D.cycleVerts.card = 6 := by
  dsimp [cycleVerts]
  rw [Finset.card_image_of_injective _ D.v_inj, Finset.card_univ, ZMod.card]

lemma card_remVerts_lt {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G) :
    Fintype.card {u : V // u ∈ D.remVerts} < Fintype.card V := by
  rw [Fintype.card_coe]
  have hpart : D.remVerts.card + D.cycleVerts.card = Fintype.card V := by
    dsimp [remVerts]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hc6 := D.card_cycleVerts
  omega

/-- `6`-cycle `3`-chord smoothing multigraph on `{u : V // u ∈ D.remVerts}`, retaining internal
`D.remVerts` edges as `Sum.inl e` and adding:
- `Sum.inr 0`: `w 0 → w 1`
- `Sum.inr 1`: `w 2 → w 3`
- `Sum.inr 2`: `w 4 → w 5`. -/
def smoothGraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G) :
    OrientedGraph {u : V // u ∈ D.remVerts}
      ({e : E // G.src e ∈ D.remVerts ∧ G.dst e ∈ D.remVerts} ⊕ Fin 3) where
  src
    | Sum.inl e => ⟨G.src e.1, e.2.1⟩
    | Sum.inr ⟨0, _⟩ => D.wSub 0
    | Sum.inr ⟨1, _⟩ => D.wSub 2
    | Sum.inr ⟨2, _⟩ => D.wSub 4
  dst
    | Sum.inl e => ⟨G.dst e.1, e.2.2⟩
    | Sum.inr ⟨0, _⟩ => D.wSub 1
    | Sum.inr ⟨1, _⟩ => D.wSub 3
    | Sum.inr ⟨2, _⟩ => D.wSub 5

lemma cEdge_ne_spoke {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G) (j i : ZMod 6) :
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
    {G : OrientedGraph V E} (D : SixCycleData G) (hcubic : IsLooplessCubic G) :
    IsLooplessCubic D.smoothGraph := by
  set T := D.remVerts
  set H := D.smoothGraph
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  refine ⟨fun x => ?_, fun u => ?_⟩
  · cases x with
    | inl e => exact fun h => hcubic.1 e.1 (congrArg Subtype.val h)
    | inr k =>
      rcases hfin3 k with rfl | rfl | rfl
      · exact fun h => (by decide : (0 : ZMod 6) ≠ 1) (D.extNbr_inj (congrArg Subtype.val h))
      · exact fun h => (by decide : (2 : ZMod 6) ≠ 3) (D.extNbr_inj (congrArg Subtype.val h))
      · exact fun h => (by decide : (4 : ZMod 6) ≠ 5) (D.extNbr_inj (congrArg Subtype.val h))
  · apply Finset.card_eq_three.mp
    change (incidentEdges H u).card = 3
    have hu_notC : u.1 ∉ D.cycleVerts := (Finset.mem_sdiff.mp u.2).2
    have hu_ne_v : ∀ j : ZMod 6, D.v j ≠ u.1 :=
      fun j h => hu_notC (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ j))
    have hcEdge_not_inc : ∀ j : ZMod 6, D.cEdge j ∉ incidentEdges G u.1 := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with hd | hs <;>
        rcases D.cEdge_ep j with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
      · exact hu_ne_v (j + 1) (hd'.symm.trans hd)
      · exact hu_ne_v j (hd'.symm.trans hd)
      · exact hu_ne_v j (hs'.symm.trans hs)
      · exact hu_ne_v (j + 1) (hs'.symm.trans hs)
    have hspoke_inc_iff : ∀ i : ZMod 6, D.spoke i ∈ incidentEdges G u.1 ↔ D.extNbr i = u.1 := by
      intro i
      rw [incidentEdges, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rcases D.spoke_ep i with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · rw [hs, hd]; exact ⟨fun h => h.resolve_right (hu_ne_v i), Or.inl⟩
      · rw [hd, hs]; exact ⟨fun h => h.resolve_left (hu_ne_v i), Or.inr⟩
    let intInc : Finset E := (incidentEdges G u.1).filter (fun e => G.src e ∈ T ∧ G.dst e ∈ T)
    let spkIdx : Finset (ZMod 6) := Finset.univ.filter (fun i => D.extNbr i = u.1)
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
    let inlSet := (incidentEdges H u).filter (fun x => Sum.isLeft x = true)
    let inrSet := (incidentEdges H u).filter (fun x => Sum.isRight x = true)
    have hH_part : incidentEdges H u = inlSet ∪ inrSet := by
      ext x; cases x <;> simp [inlSet, inrSet]
    have hH_disj : Disjoint inlSet inrSet := by
      rw [Finset.disjoint_left]
      intro x h1 h2; cases x
      · exact Bool.noConfusion (Finset.mem_filter.mp h2).2
      · exact Bool.noConfusion (Finset.mem_filter.mp h1).2
    have hinl_card : inlSet.card = intInc.card := by
      refine (Finset.card_bij (fun (e : E) (he : e ∈ intInc) =>
          (Sum.inl ⟨e, (Finset.mem_filter.mp he).2⟩ :
            {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Fin 3))
        (fun e he => ?_) (fun e₁ _ e₂ _ h => congrArg Subtype.val (Sum.inl.inj h))
        (fun x hx => ?_)).symm
      · rcases Finset.mem_filter.mp he with ⟨hinc, hboth⟩
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        rw [incidentEdges, Finset.mem_filter] at hinc ⊢
        dsimp [H, smoothGraph]
        simp only [Subtype.ext_iff]
        exact ⟨Finset.mem_univ _, hinc.2⟩
      · rcases x with e₀ | k
        · have hincH := (Finset.mem_filter.mp hx).1
          rw [incidentEdges, Finset.mem_filter] at hincH
          dsimp [H, smoothGraph] at hincH
          simp only [Subtype.ext_iff] at hincH
          exact ⟨e₀.1, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincH.2⟩, e₀.2⟩, rfl⟩
        · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx).2)
    have hinr_card : inrSet.card = spkIdx.card := by
      let m : ZMod 6 → Bool := fun i => decide (D.extNbr i = u.1)
      let pFin : Fin 3 → Bool := fun k =>
        if k = 0 then (m 1 || m 0)
        else if k = 1 then (m 3 || m 2)
        else (m 5 || m 4)
      have hinr_eq : inrSet =
          ((Finset.univ : Finset (Fin 3)).filter (fun k => pFin k = true)).image Sum.inr := by
        ext x
        simp only [inrSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        cases x with
        | inl _ => simp
        | inr k =>
          simp only [Sum.isRight_inr, and_true, Sum.inr.injEq, exists_eq_right]
          rcases hfin3 k with rfl | rfl | rfl <;>
          · dsimp [incidentEdges, H, smoothGraph, wSub, pFin, m]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff,
              Bool.or_eq_true, decide_eq_true_eq]
      rw [hinr_eq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_filter]
      have hf3_u : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      have hz6_u : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
      rw [hf3_u, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [spkIdx]
      have hspk_m : (Finset.univ.filter (fun i : ZMod 6 => D.extNbr i = u.1)) =
          Finset.univ.filter (fun i : ZMod 6 => m i = true) := by
        ext i; simp [m]
      rw [hspk_m, Finset.card_filter, hz6_u,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have hnot01 : ¬ (m 1 = true ∧ m 0 = true) := by
        simp only [m, decide_eq_true_eq]
        exact fun ⟨h1, h0⟩ => (by decide : (1 : ZMod 6) ≠ 0) (D.extNbr_inj (h1.trans h0.symm))
      have hnot23 : ¬ (m 3 = true ∧ m 2 = true) := by
        simp only [m, decide_eq_true_eq]
        exact fun ⟨h3, h2⟩ => (by decide : (3 : ZMod 6) ≠ 2) (D.extNbr_inj (h3.trans h2.symm))
      have hnot45 : ¬ (m 5 = true ∧ m 4 = true) := by
        simp only [m, decide_eq_true_eq]
        exact fun ⟨h5, h4⟩ => (by decide : (5 : ZMod 6) ≠ 4) (D.extNbr_inj (h5.trans h4.symm))
      have hb01 := b2n_or_of_not_and (m 1) (m 0) hnot01
      have hb23 := b2n_or_of_not_and (m 3) (m 2) hnot23
      have hb45 := b2n_or_of_not_and (m 5) (m 4) hnot45
      dsimp [pFin, b2n] at hb01 hb23 hb45 ⊢
      omega
    rw [hH_part, Finset.card_union_of_disjoint hH_disj, hinl_card, hinr_card]
    omega

/-- `D.smoothGraph` is bridgeless whenever `G` is bridgeless and quasi-`4`-edge-connected. -/
theorem isBridgeless_smoothGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G)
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
  have hno_one_le3 :
      ∀ A' : Finset {u : V // u ∈ T},
        ((Finset.univ : Finset (ZMod 6)).filter (fun i => D.wSub i ∈ A')).card ≤ 3 →
        (cutEdges H A').card ≠ 1 := by
    intro A' hspk_le3 hcard1
    let A : Finset V := A'.image Subtype.val
    have hA_sub : A ⊆ T := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
    have hmem_A : ∀ u : {u : V // u ∈ T}, u.1 ∈ A ↔ u ∈ A' := by
      intro u; rw [Finset.mem_image]
      exact ⟨fun ⟨x, hx, heq⟩ => (Subtype.ext heq) ▸ hx, fun hu => ⟨u, hu, rfl⟩⟩
    have hv_notA : ∀ j : ZMod 6, D.v j ∉ A := by
      intro j hj
      exact (Finset.mem_sdiff.mp (hA_sub hj)).2 (Finset.mem_image_of_mem D.v (Finset.mem_univ j))
    let IntCut : Finset E := Finset.univ.filter
      (fun e : E => (G.src e ∈ T ∧ G.dst e ∈ T) ∧ CrossesCut G A e)
    set t := IntCut.card
    let m : ZMod 6 → Bool := fun i => decide (D.extNbr i ∈ A)
    have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have hH_cut :
        (cutEdges H A').card =
          t + (b2n (m 0 != m 1) + b2n (m 2 != m 3) + b2n (m 4 != m 5)) := by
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
              {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Fin 3))
          (fun e he => ?_) (fun e₁ _ e₂ _ h => congrArg Subtype.val (Sum.inl.inj h))
          (fun x hx => ?_)).symm
        · rcases Finset.mem_filter.mp he with ⟨_, hboth, hcross⟩
          refine Finset.mem_filter.mpr ⟨(mem_cutEdges_iff H A' _).mpr ?_, rfl⟩
          dsimp [CrossesCut, H, smoothGraph]
          rw [← hmem_A ⟨G.src e, hboth.1⟩, ← hmem_A ⟨G.dst e, hboth.2⟩]
          exact hcross
        · rcases x with e₀ | k
          · have hcH := (mem_cutEdges_iff H A' _).mp (Finset.mem_filter.mp hx).1
            dsimp [CrossesCut, H, smoothGraph] at hcH
            rw [← hmem_A ⟨G.src e₀.1, e₀.2.1⟩, ← hmem_A ⟨G.dst e₀.1, e₀.2.2⟩] at hcH
            exact ⟨e₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀.2, hcH⟩, rfl⟩
          · exact False.elim (Bool.noConfusion (Finset.mem_filter.mp hx).2)
      let pCut : Fin 3 → Bool := fun k =>
        if k = 0 then (m 0 != m 1) else if k = 1 then (m 2 != m 3) else (m 4 != m 5)
      have hinr : inrCut.card = b2n (m 0 != m 1) + b2n (m 2 != m 3) + b2n (m 4 != m 5) := by
        have hinr_eq : inrCut =
            ((Finset.univ : Finset (Fin 3)).filter (fun k => pCut k = true)).image Sum.inr := by
          ext x
          simp only [inrCut, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            mem_cutEdges_iff]
          cases x with
          | inl _ => simp
          | inr k =>
            simp only [Sum.isRight_inr, and_true, Sum.inr.injEq, exists_eq_right]
            rcases hfin3 k with rfl | rfl | rfl
            · dsimp [CrossesCut, H, smoothGraph, pCut]
              rw [← hmem_A (D.wSub 0), ← hmem_A (D.wSub 1)]; dsimp [wSub, m]
              by_cases h0 : D.extNbr 0 ∈ A <;> by_cases h1 : D.extNbr 1 ∈ A <;> simp [h0, h1]
            · dsimp [CrossesCut, H, smoothGraph, pCut]
              rw [← hmem_A (D.wSub 2), ← hmem_A (D.wSub 3)]; dsimp [wSub, m]
              by_cases h2 : D.extNbr 2 ∈ A <;> by_cases h3 : D.extNbr 3 ∈ A <;> simp [h2, h3]
            · dsimp [CrossesCut, H, smoothGraph, pCut]
              rw [← hmem_A (D.wSub 4), ← hmem_A (D.wSub 5)]; dsimp [wSub, m]
              by_cases h4 : D.extNbr 4 ∈ A <;> by_cases h5 : D.extNbr 5 ∈ A <;> simp [h4, h5]
        rw [hinr_eq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_filter]
        have hf3_u : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hf3_u, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        dsimp [pCut, b2n]
        omega
      rw [hpart, Finset.card_union_of_disjoint hdisj, hinl, hinr]
    let spkIdx : Finset (ZMod 6) := Finset.univ.filter (fun i : ZMod 6 => m i = true)
    have hspk_eq : spkIdx = Finset.univ.filter (fun i : ZMod 6 => D.wSub i ∈ A') := by
      ext i
      simp only [spkIdx, Finset.mem_filter, Finset.mem_univ, true_and, m, decide_eq_true_eq]
      exact hmem_A (D.wSub i)
    have hspk_sum :
        spkIdx.card = b2n (m 0) + b2n (m 1) + b2n (m 2) + b2n (m 3) + b2n (m 4) + b2n (m 5) := by
      dsimp only [spkIdx]
      rw [Finset.card_filter]
      have hz6_u : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
      rw [hz6_u,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp [b2n]; omega
    have hG_cut : (cutEdges G A).card = t + spkIdx.card := by
      let spSet : Finset E := spkIdx.image D.spoke
      have hcut_eq : cutEdges G A = IntCut ∪ spSet := by
        ext e
        simp only [mem_cutEdges_iff, IntCut, spSet, spkIdx, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image]
        rcases D.edge_trichotomy e with ⟨hsT, hdT⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
        · have hns : ∀ i : ZMod 6, D.spoke i ≠ e := by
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
          have hns : ∀ i : ZMod 6, D.spoke i ≠ D.cEdge j := fun i h => D.cEdge_ne_spoke j i h.symm
          have hncr : ¬ CrossesCut G A (D.cEdge j) := by
            dsimp [CrossesCut]
            rcases D.cEdge_ep j with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd, hv_notA]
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
      rw [hcut_eq, Finset.card_union_of_disjoint hdisj_int_sp,
        Finset.card_image_of_injective _ D.spoke_inj]
    have hs_le3 :
        b2n (m 0) + b2n (m 1) + b2n (m 2) + b2n (m 3) + b2n (m 4) + b2n (m 5) ≤ 3 := by
      rw [← hspk_sum, hspk_eq]; exact hspk_le3
    have hcases := sixCycle_chord_bridge_cases (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) hs_le3
    have hc_compl : D.cycleVerts ⊆ Finset.univ \ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notA j⟩
    have hcompl_ge6 : 6 ≤ (Finset.univ \ A).card := by
      have h := Finset.card_le_card hc_compl
      rwa [D.card_cycleVerts] at h
    have hA_ge_spk : spkIdx.card ≤ A.card := by
      have hsub : spkIdx.image D.extNbr ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hmi : m i = true := (Finset.mem_filter.mp hi).2
        simpa [m] using hmi
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ D.extNbr_inj] at hle
    have htc : (t = 1 ∧ b2n (m 0 != m 1) + b2n (m 2 != m 3) + b2n (m 4 != m 5) = 0) ∨
        (t = 0 ∧ b2n (m 0 != m 1) + b2n (m 2 != m 3) + b2n (m 4 != m 5) = 1) := by
      omega
    rcases htc with ⟨ht1, hc0⟩ | ⟨ht0, hc1⟩
    · rcases hcases.1 hc0 with hs0 | hs2
      · exact hno_bridge_G A (by omega)
      · have hq := hquasi4 A (by omega)
        omega
    · rcases hcases.2 hc1 with hs1 | hs3
      · exact hno_bridge_G A (by omega)
      · have hq := hquasi4 A (by omega)
        omega
  suffices hno_one : ∀ A' : Finset {u : V // u ∈ T}, (cutEdges H A').card ≠ 1 by
    intro A' e₀ hc₀
    have he₀_mem : e₀ ∈ cutEdges H A' := (mem_cutEdges_iff H A' e₀).mpr hc₀
    have hge1 : 1 ≤ (cutEdges H A').card := Finset.card_pos.mpr ⟨e₀, he₀_mem⟩
    have hne1 := hno_one A'
    rcases Finset.exists_mem_ne (by omega : 1 < (cutEdges H A').card) e₀ with ⟨e', he'_mem, hne'⟩
    exact ⟨e', hne', (mem_cutEdges_iff H A' e').mp he'_mem⟩
  intro A' h1
  let P := (Finset.univ : Finset (ZMod 6)).filter (fun i => D.wSub i ∈ A')
  let Pc := (Finset.univ : Finset (ZMod 6)).filter (fun i => D.wSub i ∈ Finset.univ \ A')
  have hsum6 : P.card + Pc.card = 6 := by
    have hunion : P ∪ Pc = Finset.univ := by
      ext i; by_cases hi : D.wSub i ∈ A' <;> simp [P, Pc, hi]
    have hdisj : Disjoint P Pc := by
      rw [Finset.disjoint_left]
      intro i hP hPc
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hPc).2).2 (Finset.mem_filter.mp hP).2
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ZMod.card] at hc
    omega
  by_cases hle : P.card ≤ 3
  · exact hno_one_le3 A' hle h1
  · have hle_c : Pc.card ≤ 3 := by omega
    have h1_c : (cutEdges H (Finset.univ \ A')).card = 1 := by
      have hsymm : cutEdges H (Finset.univ \ A') = cutEdges H A' := by
        ext e
        rw [mem_cutEdges_iff, mem_cutEdges_iff]
        dsimp only [CrossesCut]
        have hs : H.src e ∈ Finset.univ \ A' ↔ H.src e ∉ A' := by simp
        have hd : H.dst e ∈ Finset.univ \ A' ↔ H.dst e ∉ A' := by simp
        rw [hs, hd]
        by_cases ha : H.src e ∈ A' <;> by_cases hb : H.dst e ∈ A' <;> simp [ha, hb]
      rw [hsymm]; exact h1
    exact hno_one_le3 (Finset.univ \ A') hle_c h1_c

end SixCycleData

end TruthMines.TutteFiveFlowConjecture

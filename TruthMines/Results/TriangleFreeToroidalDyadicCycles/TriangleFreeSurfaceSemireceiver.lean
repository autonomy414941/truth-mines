module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCollarInjective

/-!
# The actual third face at the far endpoint of a pentagon spoke

When all five neighbors of a clean pentagon are hexagons and the far
endpoint of a spoke is cubic, its third face shares two consecutive
edges with those hexagons. Proper intersection restricts the contacts
of the remaining exterior path to the eight allowed collar labels.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem cubic_face_vertex_meeting_has_shared_edge {d e : G.Dart} (hC : R.IsCubicFace d)
    (hDiff : ¬ R.faceStep.SameCycle d e) {v : V}
    (hD : R.faceHasVertex d v) (hE : R.faceHasVertex e v) :
    ∃ x : G.Dart, R.faceStep.SameCycle d x ∧ R.faceStep.SameCycle e x.symm := by
  obtain ⟨a, hA, ha⟩ := hD
  obtain ⟨b, hB, hb⟩ := hE
  have hSame := R.orbitOnTail a b (ha.trans hb.symm)
  rcases R.three_dart_rotation (hC a hA) hSame with rfl | hab | hba
  · exact False.elim (hDiff (hA.trans hB.symm))
  · have h := R.faceDart_sameCycle 1 a.symm
    change R.faceStep.SameCycle a.symm (R.faceStep a.symm) at h
    rw [R.faceStep_symm, hab] at h
    exact ⟨a, hA, hB.trans h.symm⟩
  · have h := R.faceDart_sameCycle 1 b.symm
    change R.faceStep.SameCycle b.symm (R.faceStep b.symm) at h
    rw [R.faceStep_symm, hba] at h
    exact ⟨b.symm, hA.trans h.symm, by simpa only [SimpleGraph.Dart.symm_symm] using hB⟩

theorem spoked_face_vertex_cover (d : G.Dart) (B : SpokedBoundary R d)
    (hMin : 3 ≤ R.faceSize d.symm) {v : V} (h : R.faceHasVertex d.symm v) :
    v = d.fst ∨ v = d.snd ∨ ∃ i : ℕ, i ≤ B.outer.length ∧ B.outer.getVert i = v := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨i, hi⟩ := R.exists_faceDart_of_sameCycle (by omega) he
  have hPos := i.isLt
  have hV := (congrArg (fun e : G.Dart => e.fst) hi).trans hv
  by_cases h0 : i.val = 0
  · right; left
    simpa only [h0, faceDart, dart_symm_tail] using hV.symm
  by_cases h1 : i.val = 1
  · left
    simpa only [h1, R.faceDart_one_fst, dart_symm_head] using hV.symm
  have hL := B.length_eq
  have hk : i.val - 2 ≤ B.outer.length := by omega
  right; right
  refine ⟨i.val - 2, hk, ?_⟩
  rw [B.getVert_eq hk, show 2 + (i.val - 2) = i.val by omega]
  exact hV

private theorem ring_exterior_site_cover :
    ∀ u : Fin 20, (∃ j, pentInnerLabel j = u) ∨
      (∃ k, ringArcLabel 0 k = u) ∨ (∃ k, ringArcLabel 4 k = u) ∨ FiveHexSites u := by
  simp only [FiveHexSites]
  decide

private theorem ring_vertex_five :
    ∀ (j : Fin 5) (k : Fin 4), ringArcLabel j k = 5 → j = 0 ∨ j = 4 := by decide

def semiNeighborFaceLengths : Fin 4 → ℕ := ![5, 6, 7, 9]

theorem clean_pentagon_short_semireceiver_has_dyadic [Fintype V] [DecidableRel G.Adj]
    (hR : R.IsPolyhedral) (d : G.Dart) (hLen : R.faceSize d = 5) (hC : R.IsCubicFace d)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3)
    (hHex : ∀ j : Fin 5, R.faceSize (R.pentagonDart d j).symm = 6)
    (hDegree : G.degree (R.spoke d).snd = 3) (i : Fin 4)
    (hF : R.faceSize (R.next (R.spoke d).symm).symm = semiNeighborFaceLengths i) :
    HasShortDyadicCycle G := by
  classical
  by_cases h₄ : HasCycleLength G 4
  · exact Or.inl h₄
  by_cases h₈ : HasCycleLength G 8
  · exact Or.inr (Or.inl h₈)
  let B := R.spokedFamily hR d hLen hC (fun j => R.faceSize_at_least_three _ hMin)
  let f := R.pentChart d B
  let s := R.spoke d
  let b := R.next s.symm
  let c := R.next b
  let e := b.symm
  let d₄ := R.pentagonDart d 4
  let n := R.faceSize e
  have hB (j : Fin 5) : (B j).outer.length = 3 := by rw [(B j).length_eq, hHex j]
  have hInj := R.actual_five_hex_collar_injective hR d hLen hC hNo3 h₄ h₈ B hB
  have hEdge : ∀ u v, pentagonRingEdge true u v = true → G.Adj (f u) (f v) :=
    R.pentChart_adj d hLen true B (fun j _ => hB j)
  have hF' : n = semiNeighborFaceLengths i := hF
  have hRange : ∀ j : Fin 4, 5 ≤ semiNeighborFaceLengths j := by decide
  have hn : 5 ≤ n := hF'.symm ▸ hRange i
  have hD4 : R.faceStep d₄ = d := (R.pentagonDart_step d hLen 4).symm
  have hP : Function.minimalPeriod (⇑R.next) s.symm = 3 := (R.next_period_eq_degree _).trans hDegree
  have hNext : R.next c = s.symm := by
    have hh := Function.isPeriodicPt_minimalPeriod (⇑R.next) s.symm
    rw [hP] at hh
    exact hh
  have hCstep : R.faceStep c.symm = s.symm := hNext
  have hBstep : R.faceStep e = c := rfl
  have hEpoint : e.snd = s.snd := R.preservesTail s.symm
  have hb2 : R.faceDart 2 d.symm = b := rfl
  have hA0 : R.faceStep.SameCycle d.symm b := hb2 ▸ R.faceDart_sameCycle 2 d.symm
  have hA4len : R.faceSize d₄.symm = 6 := hHex 4
  have hCmin : Function.minimalPeriod (⇑R.next) d₄.symm = 3 := by
    have hv := (R.isCubicFace_iff_degrees d).1 hC d.fst (R.faceContains_dart_tail d)
    have hEq : d₄.symm.fst = d.fst := (R.faceStep_fst d₄).symm.trans (congrArg (fun a : G.Dart => a.fst) hD4)
    rwa [R.next_period_eq_degree, hEq]
  have hTstep : R.faceStep s.symm = d₄.symm := by
    have hh := R.opposite_face_uses_next_spoke hCmin
    rwa [hD4] at hh
  have ht5 : R.faceDart 5 d₄.symm = s.symm := by
    apply R.faceStep.injective
    change R.faceDart 1 (R.faceDart 5 d₄.symm) = R.faceStep s.symm
    rw [R.faceDart_add, hTstep]
    simpa only [hA4len] using R.faceDart_close d₄.symm
  have hc4 : R.faceDart 4 d₄.symm = c.symm := by
    apply R.faceStep.injective
    change R.faceDart 1 (R.faceDart 4 d₄.symm) = R.faceStep c.symm
    rw [R.faceDart_add, hCstep]
    exact ht5
  have hA4 : R.faceStep.SameCycle d₄.symm c.symm := hc4 ▸ R.faceDart_sameCycle 4 d₄.symm
  have hB0 : (B 0).outer.getVert 1 = b.snd := by
    have hp : 1 ≤ (B 0).outer.length := by rw [hB]; decide
    rw [(B 0).getVert_eq hp]
    exact R.faceStep_fst b
  have hB4 : (B 4).outer.getVert 2 = c.snd := by
    have hp : 2 ≤ (B 4).outer.length := by rw [hB]; decide
    rw [(B 4).getVert_eq hp]
    exact congrArg (fun a : G.Dart => a.fst) hc4
  have hFive : f 5 = s.snd := R.pentChart_rim_start d B 0
  have hSix : f 6 = e.fst := (R.pentChart_rim d B 0 1).trans hB0
  have hNineteen : f 19 = c.snd := (R.pentChart_rim d B 4 2).trans hB4
  have hEb : R.faceStep.SameCycle e c := hBstep ▸ R.faceDart_sameCycle 1 e
  have hDiff₀ : ¬ R.faceStep.SameCycle e d.symm := by
    intro h
    have hLen0 : R.faceSize d.symm = 6 := hHex 0
    exact R.face_step_other_side_distinct hR b (by rw [← R.faceSize_sameCycle hA0, hLen0]; decide)
      (hA0.symm.trans h.symm)
  have hDiff₄ : ¬ R.faceStep.SameCycle e d₄.symm := by
    intro h
    exact R.face_step_other_side_distinct hR c (by rw [← R.faceSize_sameCycle hEb]; omega)
      (hEb.symm.trans (h.trans hA4))
  have hsV : R.faceHasVertex e s.snd := hEpoint ▸ R.faceContains_dart_head e
  have hsOuter : s.snd ∈ (B 0).outer.support := (B 0).outer.start_mem_support
  have hOff (j : Fin 5) : s.snd ≠ (R.pentagonDart d j).fst := by
    intro he
    exact R.pentagon_outer_avoids_centers hR d hLen B 0 j (he ▸ hsOuter)
  have hOpp (j : Fin 5) : ¬ R.faceStep.SameCycle e (R.pentagonDart d j).symm := by
    by_cases h0 : j = 0
    · subst j; exact hDiff₀
    by_cases h4 : j = 4
    · simpa only [h4] using hDiff₄
    intro h
    rcases R.spoked_face_vertex_cover (R.pentagonDart d j) (B j)
      (by rw [hHex]; decide) ((R.faceHasVertex_congr h).1 hsV) with hA | hA | ⟨k, hk, hA⟩
    · exact hOff j hA
    · exact hOff (j + 1) (hA.trans (by rw [R.pentagonDart_step d hLen, R.faceStep_fst]))
    · have hk' : k < 4 := by rw [hB] at hk; omega
      let kin : Fin 4 := ⟨k, hk'⟩
      have hw := R.ringArcLabel_image d hLen B j (hB j) kin
      have he := hInj ((hw.trans hA).trans hFive.symm)
      exact (ring_vertex_five j kin he).elim h0 h4
  have hDiffP : ¬ R.faceStep.SameCycle d e := by
    intro h
    have hsP := (R.faceHasVertex_congr h).2 hsV
    have hV := (B 0).mem_face hsOuter
    rcases R.face_meet_only_at_spoke d hR (R.face_step_other_side_distinct hR d (by omega))
      (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _) hsP hV with h0 | h1
    · exact (B 0).avoids_first (h0 ▸ hsOuter)
    · exact (B 0).avoids_second (h1 ▸ hsOuter)
  have hCenter (j : Fin 5) : ¬ R.faceHasVertex e (R.pentagonDart d j).fst := by
    intro h
    have hInner : R.faceHasVertex d (R.pentagonDart d j).fst :=
      ⟨_, R.faceDart_sameCycle j.val d, rfl⟩
    obtain ⟨x, hx, ht⟩ := R.cubic_face_vertex_meeting_has_shared_edge hC hDiffP hInner h
    obtain ⟨k, hk⟩ := R.exists_faceDart_of_sameCycle (by omega) hx
    let j' := k.cast hLen
    have hEq : R.pentagonDart d j' = x := hk
    exact hOpp j' (hEq.symm ▸ ht)
  let q := R.faceInterval e 2 (n - 2)
  have hStart : (R.faceDart 2 e).fst = c.snd := R.faceStep_fst c
  have hEnd : (R.faceDart (2 + (n - 2)) e).fst = e.fst := by
    rw [show 2 + (n - 2) = n by omega, R.faceDart_close]
  let p := (q.copy (hStart.trans hNineteen.symm) (hEnd.trans hSix.symm)).reverse
  have hp : p.IsPath := (SimpleGraph.Walk.IsPath.mk' (by
    simpa only [SimpleGraph.Walk.support_copy] using
      (R.faceInterval_isPath hR e 2 (n - 2) (by omega)).support_nodup)).reverse
  have hplen : p.length = n - 2 := by simp only [p, q, SimpleGraph.Walk.length_reverse,
    SimpleGraph.Walk.length_copy, R.faceInterval_length]
  have hAllow : HasAllowedContacts f p FiveHexSites := by
    intro k hk hK u hU
    have hV := p.getVert_mem_support k
    have hQ : p.getVert k ∈ q.support := by
      simpa only [p, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_copy, List.mem_reverse] using hV
    have hEF := R.faceInterval_mem_face e 2 (n - 2) hQ
    have hNoCenter : p.getVert k ≠ s.snd := by
      dsimp only [q] at hQ
      rw [R.faceInterval_support, List.mem_ofFn] at hQ
      obtain ⟨l, hl⟩ := hQ
      intro h
      have hl' := l.isLt
      have hOne : (R.faceDart 1 e).fst = s.snd := (R.faceDart_one_fst e).trans hEpoint
      have he := R.faceIndex_eq_of_vertex_eq hR e (show 2 + l.val < n by
        have hq_notend : l.val ≠ n - 2 := by
          intro hend
          rw [hend, hEnd] at hl
          exact e.adj.ne (hl.trans (h.trans hEpoint.symm))
        omega) (show 1 < n by omega) ((hl.trans h).trans hOne.symm)
      omega
    rcases ring_exterior_site_cover u with ⟨j, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | hS
    · change p.getVert k = R.pentChart d B _ at hU
      rw [R.pentChart_inner] at hU
      exact False.elim (hCenter j (hU ▸ hEF))
    · change p.getVert k = R.pentChart d B _ at hU
      rw [R.ringArcLabel_image d hLen B 0 (hB 0)] at hU
      have hHF := (B 0).mem_face ((B 0).outer.getVert_mem_support l.val)
      have hRoot := R.face_meet_only_at_spoke e hR hDiff₀
        (Equiv.Perm.SameCycle.refl _ _) hA0 hEF (hU.symm ▸ hHF)
      rcases hRoot with h1 | h2
      · have heq : p.getVert k = p.getVert 0 := h1.trans (hSix.symm.trans p.getVert_zero.symm)
        have hNa := hp.getVert_injOn hK.le (Nat.zero_le _) heq
        omega
      · exact False.elim (hNoCenter (h2.trans hEpoint))
    · change p.getVert k = R.pentChart d B _ at hU
      rw [R.ringArcLabel_image d hLen B 4 (hB 4)] at hU
      have hHF := (B 4).mem_face ((B 4).outer.getVert_mem_support l.val)
      have hRoot := R.face_meet_only_at_spoke c hR hDiff₄ hEb hA4 hEF (hU.symm ▸ hHF)
      rcases hRoot with h1 | h2
      · exact False.elim (hNoCenter (h1.trans ((R.preservesTail b).trans hEpoint)))
      · have hp' : p.length ∈ {k | k ≤ p.length} := Nat.le_refl _
        have heq : p.getVert k = p.getVert p.length := h2.trans (hNineteen.symm.trans p.getVert_length.symm)
        have hNa := hp.getVert_injOn hK.le hp' heq
        omega
    · exact hS
  have hAllowRev : HasAllowedContacts f p.reverse FiveHexSites := by
    intro k hk hkp u hu
    rw [SimpleGraph.Walk.getVert_reverse] at hu
    have hKP : k < p.length := by simpa only [SimpleGraph.Walk.length_reverse] using hkp
    exact hAllow _ (by omega) (by omega) _ hu
  have he : semiNeighborFaceLengths i - 2 = semiNeighborArcLengths i :=
    (by decide : ∀ i : Fin 4, semiNeighborFaceLengths i - 2 = semiNeighborArcLengths i) i
  exact all_hex_short_semineighbor_forces_dyadic f hInj hEdge p hp hAllow hAllowRev i
    (hplen.trans (congrArg (fun n : ℕ => n - 2) hF' |>.trans he))

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

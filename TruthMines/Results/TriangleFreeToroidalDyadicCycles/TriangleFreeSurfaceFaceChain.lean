module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceOrbitCounts

/-!
# A chain of two heptagons and a hexagon

If the two exterior faces have disjoint vertex sets, the four outer arcs
give a cycle of length sixteen. At a cubic vertex any two distinct
incident faces share an edge, so a chain of these lengths must close.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

private theorem no_start_in_tail_of_path {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h q =>
    have hn := hp.support_nodup
    change (_ :: q.support).Nodup at hn
    exact (List.nodup_cons.1 hn).1

theorem four_arc_boundary {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (q : G.Walk b c) (r : G.Walk c d) (s : G.Walk d a)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) (hs : s.IsPath)
    (hpq : ∀ x ∈ p.support, x ∈ q.support → x = b)
    (hqr : ∀ x ∈ q.support, x ∈ r.support → x = c)
    (hrs : ∀ x ∈ r.support, x ∈ s.support → x = d)
    (hsp : ∀ x ∈ s.support, x ∈ p.support → x = a)
    (hpr : p.support.Disjoint r.support) (hqs : q.support.Disjoint s.support)
    (hLen : 3 ≤ p.length + q.length + r.length + s.length) :
    HasCycleLength G (p.length + q.length + r.length + s.length) := by
  have hSep : p.support.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro v hvp hvq
    have hv := hpq v hvp (List.mem_of_mem_tail hvq)
    exact no_start_in_tail_of_path q hq (hv ▸ hvq)
  have hPQ := (SimpleGraph.Walk.isPath_append p q).2 ⟨hp, hq.tail, hSep⟩
  have hPQr : ∀ x ∈ (p.append q).support, x ∈ r.support → x = c := by
    intro v hv hr'
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
    rcases hv with h | h
    · exact False.elim (List.disjoint_left.1 hpr h hr')
    · exact hqr _ (List.mem_of_mem_tail h) hr'
  have hsPQ : ∀ x ∈ s.support, x ∈ (p.append q).support → x = a := by
    intro v hv hs'
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hs'
    rcases hs' with h | h
    · exact hsp _ hv h
    · exact False.elim (List.disjoint_left.1 hqs (List.mem_of_mem_tail h) hv)
  obtain ⟨w, hw, hwL⟩ := three_arc_boundary (p.append q) r s hPQ hr hs hPQr hrs hsPQ
    (by rwa [SimpleGraph.Walk.length_append])
  exact ⟨a, w, hw, hwL.trans (by rw [SimpleGraph.Walk.length_append])⟩

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def FaceTouches (d e : G.Dart) : Prop :=
  ∃ b : G.Dart, R.faceStep.SameCycle d b ∧ R.faceStep.SameCycle e b.symm

theorem faceTouches_symm {d e : G.Dart} (h : R.FaceTouches d e) : R.FaceTouches e d := by
  obtain ⟨b, h₁, h₂⟩ := h
  exact ⟨b.symm, h₂, by rwa [SimpleGraph.Dart.symm_symm]⟩

theorem three_face_chain_outer_cycle {x y : G.Dart} (hR : R.IsPolyhedral)
    (hM : R.faceStep.SameCycle x y) (hA : 3 ≤ R.faceSize x)
    (hB : 3 ≤ R.faceSize x.symm) (hC : 3 ≤ R.faceSize y.symm)
    (hDisj : ∀ v, R.faceHasVertex x.symm v → ¬ R.faceHasVertex y.symm v) :
    HasCycleLength G (R.faceSize x + R.faceSize x.symm + R.faceSize y.symm - 4) := by
  have hx1 : R.faceHasVertex x.symm x.snd := R.faceContains_dart_tail x.symm
  have hx0 : R.faceHasVertex x.symm x.fst := R.faceContains_dart_head x.symm
  have hy1 : R.faceHasVertex y.symm y.snd := R.faceContains_dart_tail y.symm
  have hy0 : R.faceHasVertex y.symm y.fst := R.faceContains_dart_head y.symm
  have hApart : DartsApart x y :=
    ⟨fun h => hDisj _ hx0 (h.symm ▸ hy0), fun h => hDisj _ hx0 (h.symm ▸ hy1),
      fun h => hDisj _ hx1 (h.symm ▸ hy0), fun h => hDisj _ hx1 (h.symm ▸ hy1)⟩
  obtain ⟨A⟩ := R.exists_splitFace hR hApart hM (by omega)
  let p := (R.edgeComplement x.symm (by omega)).copy (dart_symm_head x) (dart_symm_tail x)
  let r := (R.edgeComplement y.symm (by omega)).copy (dart_symm_head y) (dart_symm_tail y)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp only [p, SimpleGraph.Walk.support_copy]
    exact (R.edgeComplement_isPath hR x.symm (by omega)).support_nodup)
  have hr : r.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp only [r, SimpleGraph.Walk.support_copy]
    exact (R.edgeComplement_isPath hR y.symm (by omega)).support_nodup)
  have hPFace {v : V} (hv : v ∈ p.support) : R.faceHasVertex x.symm v := by
    simp only [p, SimpleGraph.Walk.support_copy] at hv
    exact R.edgeComplement_mem_face _ _ hv
  have hRFace {v : V} (hv : v ∈ r.support) : R.faceHasVertex y.symm v := by
    simp only [r, SimpleGraph.Walk.support_copy] at hv
    exact R.edgeComplement_mem_face _ _ hv
  have hsX := R.face_step_other_side_distinct hR x hA
  have hz := R.faceSize_sameCycle hM
  have hsY : ¬ R.faceStep.SameCycle x y.symm := fun h =>
    R.face_step_other_side_distinct hR y (by omega) (hM.symm.trans h)
  have hMeetX {v : V} (h₁ : R.faceHasVertex x v) (h₂ : R.faceHasVertex x.symm v) :
      v = x.fst ∨ v = x.snd :=
    R.face_meet_only_at_spoke x hR hsX (Equiv.Perm.SameCycle.refl _ _)
      (Equiv.Perm.SameCycle.refl _ _) h₁ h₂
  have hMeetY {v : V} (h₁ : R.faceHasVertex x v) (h₂ : R.faceHasVertex y.symm v) :
      v = y.fst ∨ v = y.snd :=
    R.face_meet_only_at_spoke y hR hsY hM (Equiv.Perm.SameCycle.refl _ _) h₁ h₂
  have hpq : ∀ v ∈ p.support, v ∈ A.upper.support → v = x.snd := by
    intro v hv hw
    rcases hMeetX (A.up_face hw) (hPFace hv) with rfl | rfl
    · exact False.elim (List.disjoint_left.1 A.support_disjoint hw A.lower.end_mem_support)
    · rfl
  have hqr : ∀ v ∈ A.upper.support, v ∈ r.support → v = y.fst := by
    intro v hv hw
    rcases hMeetY (A.up_face hv) (hRFace hw) with rfl | rfl
    · rfl
    · exact False.elim (List.disjoint_left.1 A.support_disjoint hv A.lower.start_mem_support)
  have hrs : ∀ v ∈ r.support, v ∈ A.lower.support → v = y.snd := by
    intro v hv hw
    rcases hMeetY (A.lo_face hw) (hRFace hv) with rfl | rfl
    · exact False.elim (List.disjoint_left.1 A.support_disjoint A.upper.end_mem_support hw)
    · rfl
  have hsp : ∀ v ∈ A.lower.support, v ∈ p.support → v = x.fst := by
    intro v hv hw
    rcases hMeetX (A.lo_face hv) (hPFace hw) with rfl | rfl
    · rfl
    · exact False.elim (List.disjoint_left.1 A.support_disjoint A.upper.start_mem_support hv)
  have hpr : p.support.Disjoint r.support :=
    List.disjoint_left.2 (fun _ hv hw => hDisj _ (hPFace hv) (hRFace hw))
  have hpLen : p.length = R.faceSize x.symm - 1 := by
    simp only [p, SimpleGraph.Walk.length_copy, R.edgeComplement_length]
  have hrLen : r.length = R.faceSize y.symm - 1 := by
    simp only [r, SimpleGraph.Walk.length_copy, R.edgeComplement_length]
  have hALen := A.lengths
  have hLen : p.length + A.upper.length + r.length + A.lower.length =
      R.faceSize x + R.faceSize x.symm + R.faceSize y.symm - 4 := by omega
  rw [← hLen]
  exact four_arc_boundary p A.upper r A.lower hp A.up_path hr A.lo_path hpq hqr hrs hsp
    hpr A.support_disjoint (by omega)

section Finite

variable [Fintype V] [DecidableRel G.Adj]

theorem intersecting_cubic_faces_touch {d e : G.Dart} (hCubic : ∀ v, G.degree v = 3)
    (hDistinct : ¬ R.faceStep.SameCycle d e) {v : V}
    (hD : R.faceHasVertex d v) (hE : R.faceHasVertex e v) : R.FaceTouches d e := by
  obtain ⟨a, hA, ha⟩ := hD
  obtain ⟨b, hB, hb⟩ := hE
  have hDarts : R.next.SameCycle a b := R.orbitOnTail a b (ha.trans hb.symm)
  have hdeg := (R.next_period_eq_degree a).trans (hCubic a.fst)
  rcases R.three_dart_rotation hdeg hDarts with rfl | h | h
  · exact False.elim (hDistinct (hA.trans hB.symm))
  · have hC := R.faceDart_sameCycle 1 a.symm
    change R.faceStep.SameCycle a.symm (R.faceStep a.symm) at hC
    rw [R.faceStep_symm, h] at hC
    exact ⟨a, hA, hB.trans hC.symm⟩
  · have hC := R.faceDart_sameCycle 1 b.symm
    change R.faceStep.SameCycle b.symm (R.faceStep b.symm) at hC
    rw [R.faceStep_symm, h] at hC
    exact ⟨b.symm, hA.trans hC.symm, by rwa [SimpleGraph.Dart.symm_symm]⟩

theorem cubic_face_chain_forces_touch {x y : G.Dart} (hR : R.IsPolyhedral)
    (hCubic : ∀ v, G.degree v = 3) (hNo16 : ¬ HasCycleLength G 16)
    (hM : R.faceStep.SameCycle x y) (hA : 3 ≤ R.faceSize x)
    (hB : 3 ≤ R.faceSize x.symm) (hC : 3 ≤ R.faceSize y.symm)
    (hDiff : ¬ R.faceStep.SameCycle x.symm y.symm)
    (hLength : R.faceSize x + R.faceSize x.symm + R.faceSize y.symm = 20) :
    R.FaceTouches x.symm y.symm := by
  by_contra hNoTouch
  have hDisj (v) (h₁ : R.faceHasVertex x.symm v) (h₂ : R.faceHasVertex y.symm v) : False :=
    hNoTouch (R.intersecting_cubic_faces_touch hCubic hDiff h₁ h₂)
  apply hNo16
  simpa only [hLength] using R.three_face_chain_outer_cycle hR hM hA hB hC hDisj

end Finite
end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

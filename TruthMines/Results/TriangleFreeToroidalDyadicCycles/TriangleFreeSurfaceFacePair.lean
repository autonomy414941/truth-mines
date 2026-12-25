module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceArcs

/-!
# Joining two properly incident face boundaries

Deleting their common edge gives two simple paths with disjoint interiors.
In particular two pentagons give an eight-cycle, and a hexagon adjoining
a dodecagon gives a sixteen-cycle.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

private theorem start_not_on_path_tail {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (h : p.IsPath) : a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons e q =>
    have hn := h.support_nodup
    change (_ :: q.support).Nodup at hn
    exact (List.nodup_cons.mp hn).1

theorem two_arc_boundary {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (q : G.Walk b a) (hp : p.IsPath) (hq : q.IsPath)
    (hInt : ∀ x ∈ p.support, x ∈ q.support → x = a ∨ x = b)
    (hLen : 3 ≤ p.length + q.length) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = p.length + q.length := by
  have hd : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro x hxp hxq
    rcases hInt x (List.mem_of_mem_tail hxp) (List.mem_of_mem_tail hxq) with h | h
    · exact start_not_on_path_tail p hp (h ▸ hxp)
    · exact start_not_on_path_tail q hq (h ▸ hxq)
  exact ⟨p.append q, hp.isCycle_append hq hd (by omega), by simp⟩

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem faceDart_one_fst (d : G.Dart) : (R.faceDart 1 d).fst = d.snd := R.faceStep_fst d

theorem face_step_other_side_distinct (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : 3 ≤ R.faceSize d) : ¬ R.faceStep.SameCycle d d.symm := by
  intro hs
  have h₀ : R.faceStep d = d.symm :=
    hR.1 _ _ ((R.faceDart_sameCycle 1 d).symm.trans hs) (R.faceStep_fst d)
  have h₁ : R.faceStep d.symm = d :=
    hR.1 _ _ ((R.faceDart_sameCycle 1 d.symm).symm.trans hs.symm) (R.faceStep_fst d.symm)
  have hp : Function.IsPeriodicPt (⇑R.faceStep) 2 d := by
    change R.faceStep (R.faceStep d) = d
    rw [h₀, h₁]
  have hn := hp.minimalPeriod_le (by decide)
  change R.faceSize d ≤ 2 at hn
  omega

noncomputable def edgeComplement (d : G.Dart) (h : 1 ≤ R.faceSize d) : G.Walk d.snd d.fst :=
  (R.faceArc d 1 h).copy (R.faceDart_one_fst d) rfl

theorem edgeComplement_length (d : G.Dart) (h : 1 ≤ R.faceSize d) :
    (R.edgeComplement d h).length = R.faceSize d - 1 := by
  rw [edgeComplement, SimpleGraph.Walk.length_copy, R.faceArc_length]

theorem edgeComplement_isPath (hR : R.IsPolyhedral) (d : G.Dart) (h : 1 ≤ R.faceSize d) :
    (R.edgeComplement d h).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [edgeComplement, SimpleGraph.Walk.support_copy]
  exact (R.faceArc_isPath hR d 1 h (by decide)).support_nodup

theorem edgeComplement_mem_face (d : G.Dart) (h : 1 ≤ R.faceSize d)
    {x : V} (hx : x ∈ (R.edgeComplement d h).support) : R.faceHasVertex d x := by
  rw [edgeComplement, SimpleGraph.Walk.support_copy] at hx
  exact R.faceArc_mem_face d 1 h hx

theorem faceContains_dart_tail (d : G.Dart) : R.faceHasVertex d d.fst :=
  ⟨d, Equiv.Perm.SameCycle.refl _ _, rfl⟩

theorem faceContains_dart_head (d : G.Dart) : R.faceHasVertex d d.snd :=
  ⟨R.faceDart 1 d, R.faceDart_sameCycle 1 d, R.faceDart_one_fst d⟩

theorem dart_symm_tail (d : G.Dart) : d.symm.fst = d.snd := rfl
theorem dart_symm_head (d : G.Dart) : d.symm.snd = d.fst := rfl

theorem adjacent_faces_cycle (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : 3 ≤ R.faceSize d) (hE : 3 ≤ R.faceSize d.symm) :
    HasCycleLength G (R.faceSize d + R.faceSize d.symm - 2) := by
  have hSmallD : 1 ≤ R.faceSize d := by omega
  have hSmallE : 1 ≤ R.faceSize d.symm := by omega
  let p := R.edgeComplement d hSmallD
  let q := (R.edgeComplement d.symm hSmallE).copy (dart_symm_head d) (dart_symm_tail d)
  have hp := R.edgeComplement_isPath hR d hSmallD
  have hq : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp only [q, SimpleGraph.Walk.support_copy]
    exact (R.edgeComplement_isPath hR d.symm hSmallE).support_nodup)
  have hInt : ∀ x ∈ p.support, x ∈ q.support → x = d.snd ∨ x = d.fst := by
    simp only [p, q, SimpleGraph.Walk.support_copy]
    intro x hx hy
    have hn := R.face_step_other_side_distinct hR d hD
    exact (hR.2 _ _ hn _ _ d.adj.ne.symm (R.faceContains_dart_head d) (R.faceContains_dart_tail d)
      (R.faceContains_dart_tail d.symm) (R.faceContains_dart_head d.symm)).2.2 x
      (R.edgeComplement_mem_face d hSmallD hx) (R.edgeComplement_mem_face d.symm hSmallE hy)
  have hLen : p.length + q.length = R.faceSize d + R.faceSize d.symm - 2 := by
    simp only [p, q, SimpleGraph.Walk.length_copy, R.edgeComplement_length]
    omega
  obtain ⟨w, hw, hwLen⟩ := two_arc_boundary p q hp hq hInt (by omega)
  exact ⟨d.snd, w, hw, hwLen.trans hLen⟩

theorem adjacent_pentagons_C8 (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : R.faceSize d = 5) (hE : R.faceSize d.symm = 5) : HasCycleLength G 8 := by
  simpa [hD, hE] using R.adjacent_faces_cycle hR d (by omega) (by omega)

theorem adjacent_hexagon_dodecagon_C16 (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : R.faceSize d = 6) (hE : R.faceSize d.symm = 12) : HasCycleLength G 16 := by
  simpa [hD, hE] using R.adjacent_faces_cycle hR d (by omega) (by omega)

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceAdjacency
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceAnnulusSlots

/-!
# Gap restrictions for a touching 7/7/6 triple

At the central hexagon the two heptagon edges are consecutive or opposite.
At a central heptagon the hexagon edge is one or two slots from the other
heptagon. The corner and annulus alternatives are handled separately.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

namespace DartsApart

variable {x y : G.Dart}

theorem symm (h : DartsApart x y) : DartsApart y x :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem left_reverse (h : DartsApart x y) : DartsApart x.symm y :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

theorem right_reverse (h : DartsApart x y) : DartsApart x y.symm :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end DartsApart

theorem same_face_nonconsecutive_apart (hR : R.IsPolyhedral) {x y : G.Dart}
    (hS : R.faceStep.SameCycle x y) (hNe : x ≠ y)
    (hXY : R.faceStep x ≠ y) (hYX : R.faceStep y ≠ x) : DartsApart x y := by
  refine ⟨fun h => hNe (hR.1 _ _ hS h), ?_, ?_, R.sameCycle_distinct_head hR hS hNe⟩
  · intro h
    have hs := (R.faceDart_sameCycle 1 y).symm.trans hS.symm
    exact hYX (hR.1 _ _ hs ((R.faceStep_fst y).trans h.symm))
  · intro h
    have hs := (R.faceDart_sameCycle 1 x).symm.trans hS
    exact hXY (hR.1 _ _ hs ((R.faceStep_fst x).trans h))

private theorem third_spoke_apart_left (hR : R.IsPolyhedral) {x y z : G.Dart}
    (hSame : R.faceStep.SameCycle x y)
    (hOther : R.faceStep.SameCycle y.symm z.symm) (hAside : DartsApart x y)
    (hLen : 3 ≤ R.faceSize y) : DartsApart x z := by
  have hDiff : ¬ R.faceStep.SameCycle x y.symm := fun h =>
    R.face_step_other_side_distinct hR y hLen (hSame.symm.trans h)
  have hAvoid (v : V) (hv : v = x.fst ∨ v = x.snd)
      (hw : v = z.fst ∨ v = z.snd) : False := by
    have hA : R.faceHasVertex x v := hv.elim (fun h => h.symm ▸ R.faceContains_dart_tail x)
      (fun h => h.symm ▸ R.faceContains_dart_head x)
    have hC : R.faceHasVertex y.symm v := (R.faceHasVertex_congr hOther).2
      (hw.elim (fun h => h.symm ▸ R.faceContains_dart_head z.symm)
        (fun h => h.symm ▸ R.faceContains_dart_tail z.symm))
    have hB := R.face_meet_only_at_spoke y hR hDiff hSame (Equiv.Perm.SameCycle.refl _ _) hA hC
    rcases hv with rfl | rfl <;> rcases hB with he | he
    · exact hAside.1 he
    · exact hAside.2.1 he
    · exact hAside.2.2.1 he
    · exact hAside.2.2.2 he
  exact ⟨fun h => hAvoid _ (Or.inl rfl) (Or.inl h),
    fun h => hAvoid _ (Or.inl rfl) (Or.inr h),
    fun h => hAvoid _ (Or.inr rfl) (Or.inl h),
    fun h => hAvoid _ (Or.inr rfl) (Or.inr h)⟩

theorem three_shared_spokes_apart (hR : R.IsPolyhedral) {x y z : G.Dart}
    (hSame : R.faceStep.SameCycle x y) (hB : R.faceStep.SameCycle x.symm z)
    (hC : R.faceStep.SameCycle y.symm z.symm) (hApart : DartsApart x y)
    (hLen : 3 ≤ R.faceSize x) : DartsApart x z ∧ DartsApart y z := by
  have hxy := R.faceSize_sameCycle hSame
  have h₁ := R.third_spoke_apart_left hR hSame hC hApart (by omega)
  have h₂ : DartsApart y z.symm := by
    apply R.third_spoke_apart_left hR hSame.symm _ hApart.symm hLen
    rwa [SimpleGraph.Dart.symm_symm]
  exact ⟨h₁, by simpa only [SimpleGraph.Dart.symm_symm] using h₂.right_reverse⟩

private theorem face_consecutive_reverse_index {x y : G.Dart} {n : ℕ}
    (hSize : R.faceSize x = n + 1) (h : R.faceStep y = x) : R.faceDart n x = y := by
  apply R.faceStep.injective
  calc
    R.faceStep (R.faceDart n x) = R.faceDart (n + 1) x := R.faceDart_add n 1 x
    _ = x := by rw [← hSize, R.faceDart_close]
    _ = _ := h.symm

theorem heptagon_hex_sept_slot_gap (hR : R.IsPolyhedral) {x y : G.Dart}
    (hSame : R.faceStep.SameCycle x y) (hX : R.faceSize x = 7)
    (hB : R.faceSize x.symm = 6) (hC : R.faceSize y.symm = 7)
    (hTouch : R.FaceTouches x.symm y.symm)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8) :
    ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6) ∧ R.faceDart k x = y := by
  by_cases hXY : R.faceStep x = y
  · exact ⟨1, Or.inl rfl, hXY⟩
  by_cases hYX : R.faceStep y = x
  · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), R.face_consecutive_reverse_index hX hYX⟩
  have hNe : x ≠ y := by intro h; subst y; omega
  have hApart := R.same_face_nonconsecutive_apart hR hSame hNe hXY hYX
  obtain ⟨z, hzB, hzC⟩ := hTouch
  obtain ⟨hxz, hyz⟩ := R.three_shared_spokes_apart hR hSame hzB hzC hApart (by omega)
  have hz := (R.faceSize_sameCycle hzB).symm.trans hB
  have hAB : ¬ R.faceStep.SameCycle x z := by intro he; have he' := R.faceSize_sameCycle he; omega
  have hBC : ¬ R.faceStep.SameCycle z y.symm := by intro he; have he' := R.faceSize_sameCycle he; omega
  have hCA : ¬ R.faceStep.SameCycle y.symm x := fun h =>
    R.face_step_other_side_distinct hR y (by have := R.faceSize_sameCycle hSame; omega) (hSame.symm.trans h.symm)
  have hA' : R.faceStep.SameCycle x y.symm.symm := by rwa [SimpleGraph.Dart.symm_symm]
  have hB' : R.faceStep.SameCycle z x.symm := hzB.symm
  have hC' : R.faceStep.SameCycle y.symm z.symm := hzC
  rcases R.seven_seven_six_noncorner_slots hR x z y.symm hA' hB' hC' hAB hBC hCA
      hApart.right_reverse.right_reverse hxz.symm.right_reverse hyz.left_reverse.right_reverse
      hX hz hC hNo3 hNo4 hNo8 with h | h
  · exact ⟨2, Or.inr (Or.inl rfl), by simpa only [SimpleGraph.Dart.symm_symm] using h.1⟩
  · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), by simpa only [SimpleGraph.Dart.symm_symm] using h.1⟩

theorem hexagon_two_sept_slot_gap (hR : R.IsPolyhedral) {x y : G.Dart}
    (hSame : R.faceStep.SameCycle x y) (hX : R.faceSize x = 6) (hNe : x ≠ y)
    (hB : R.faceSize x.symm = 7) (hC : R.faceSize y.symm = 7)
    (hTouch : R.FaceTouches x.symm y.symm)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8) :
    ∃ k : ℕ, (k = 1 ∨ k = 3 ∨ k = 5) ∧ R.faceDart k x = y := by
  by_cases hXY : R.faceStep x = y
  · exact ⟨1, Or.inl rfl, hXY⟩
  by_cases hYX : R.faceStep y = x
  · exact ⟨5, Or.inr (Or.inr rfl), R.face_consecutive_reverse_index hX hYX⟩
  have hApart := R.same_face_nonconsecutive_apart hR hSame hNe hXY hYX
  obtain ⟨z, hzB, hzC⟩ := hTouch
  obtain ⟨hxz, hyz⟩ := R.three_shared_spokes_apart hR hSame hzB hzC hApart (by omega)
  have hy := (R.faceSize_sameCycle hSame).symm.trans hX
  have hz := (R.faceSize_sameCycle hzC).symm.trans hC
  have hAB : ¬ R.faceStep.SameCycle x.symm y := by intro he; have he' := R.faceSize_sameCycle he; omega
  have hBC : ¬ R.faceStep.SameCycle y z.symm := by intro he; have he' := R.faceSize_sameCycle he; omega
  have hCA : ¬ R.faceStep.SameCycle z.symm x.symm := fun h =>
    R.distinct_boundary_edges_have_distinct_opposite_faces hR (by omega) hSame hNe (h.symm.trans hzC.symm)
  have hA' : R.faceStep.SameCycle x.symm z.symm.symm := by rwa [SimpleGraph.Dart.symm_symm]
  have hB' : R.faceStep.SameCycle y x.symm.symm := by
    rw [SimpleGraph.Dart.symm_symm]
    exact hSame.symm
  have hC' : R.faceStep.SameCycle z.symm y.symm := hzC.symm
  have hApartA : DartsApart x.symm z.symm.symm := by simpa only [SimpleGraph.Dart.symm_symm]
    using hxz.left_reverse
  have hApartB : DartsApart y x.symm.symm := by simpa only [SimpleGraph.Dart.symm_symm]
    using hApart.symm
  have hApartC : DartsApart z.symm y.symm := hyz.symm.left_reverse.right_reverse
  have he : R.faceDart 3 y = x.symm.symm :=
    (R.seven_seven_six_noncorner_slots hR x.symm y z.symm hA' hB' hC' hAB hBC hCA
      hApartA hApartB hApartC hB hy hz hNo3 hNo4 hNo8).elim (fun h => h.2.2) (fun h => h.2.2)
  rw [SimpleGraph.Dart.symm_symm] at he
  refine ⟨3, Or.inr (Or.inl rfl), ?_⟩
  rw [← he, R.faceDart_add, show (3 : ℕ) + 3 = 6 by rfl, ← hy, R.faceDart_close]

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

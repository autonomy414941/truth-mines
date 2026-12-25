module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSplitFace
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceAnnulus

/-!
# Slots of shared edges in a noncorner 7/7/6 patch

The two rim cycles are extracted from the directed face boundaries of an
orientable rotation system. The heptagon slots differ by two or five; the
hexagon slots are opposite.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V}

theorem splitFaces_across_spoke {R : CyclicNeighbors G} {x y z : G.Dart}
    (A : SplitFace R x z) (B : SplitFace R y x.symm)
    (hR : R.IsPolyhedral) (hNo : ¬ R.faceStep.SameCycle x y)
    (hy : R.faceStep.SameCycle y x.symm) :
    (∀ v ∈ A.upper.support, v ∈ B.upper.support → v = x.snd) ∧
    (∀ v ∈ A.lower.support, v ∈ B.lower.support → v = x.fst) ∧
    A.upper.support.Disjoint B.lower.support ∧ B.upper.support.Disjoint A.lower.support := by
  have ha1 : x.snd ∈ A.upper.support := A.upper.start_mem_support
  have ha0 : x.fst ∈ A.lower.support := A.lower.end_mem_support
  have hb1 : x.snd ∈ B.upper.support := B.upper.end_mem_support
  have hb0 : x.fst ∈ B.lower.support := B.lower.start_mem_support
  have hMeet {v : V} (hD : R.faceHasVertex x v) (hE : R.faceHasVertex y v) :
      v = x.fst ∨ v = x.snd :=
    R.face_meet_only_at_spoke x hR hNo (Equiv.Perm.SameCycle.refl _ _) hy hD hE
  constructor
  · intro v hA hB
    rcases hMeet (A.up_face hA) (B.up_face hB) with rfl | rfl
    · exact False.elim (List.disjoint_left.1 A.support_disjoint hA ha0)
    · rfl
  constructor
  · intro v hA hB
    rcases hMeet (A.lo_face hA) (B.lo_face hB) with rfl | rfl
    · rfl
    · exact False.elim (List.disjoint_left.1 A.support_disjoint ha1 hA)
  constructor
  · rw [List.disjoint_left]
    intro v hA hB
    rcases hMeet (A.up_face hA) (B.lo_face hB) with rfl | rfl
    · exact List.disjoint_left.1 A.support_disjoint hA ha0
    · exact List.disjoint_left.1 B.support_disjoint hb1 hB
  · rw [List.disjoint_left]
    intro v hB hA
    rcases hMeet (A.lo_face hA) (B.up_face hB) with rfl | rfl
    · exact List.disjoint_left.1 B.support_disjoint hB hb0
    · exact List.disjoint_left.1 A.support_disjoint ha1 hA

theorem seven_seven_six_noncorner_slots (R : CyclicNeighbors G) (hR : R.IsPolyhedral)
    (x y z : G.Dart)
    (hA : R.faceStep.SameCycle x z.symm) (hB : R.faceStep.SameCycle y x.symm)
    (hC : R.faceStep.SameCycle z y.symm)
    (hAB : ¬ R.faceStep.SameCycle x y) (hBC : ¬ R.faceStep.SameCycle y z)
    (hCA : ¬ R.faceStep.SameCycle z x)
    (ha : DartsApart x z.symm) (hb : DartsApart y x.symm) (hc : DartsApart z y.symm)
    (hx : R.faceSize x = 7) (hy : R.faceSize y = 6) (hz : R.faceSize z = 7)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8) :
    (R.faceDart 2 x = z.symm ∧ R.faceDart 5 z = y.symm ∧ R.faceDart 3 y = x.symm) ∨
    (R.faceDart 5 x = z.symm ∧ R.faceDart 2 z = y.symm ∧ R.faceDart 3 y = x.symm) := by
  obtain ⟨A⟩ := R.exists_splitFace hR ha hA (by omega)
  obtain ⟨B⟩ := R.exists_splitFace hR hb hB (by omega)
  obtain ⟨C⟩ := R.exists_splitFace hR hc hC (by omega)
  obtain ⟨hABu, hABl, hABul, hABlu⟩ := splitFaces_across_spoke A B hR hAB hB
  obtain ⟨hBCu, hBCl, hBCul, hBClu⟩ := splitFaces_across_spoke B C hR hBC hC
  obtain ⟨hCAu, hCAl, hCAul, hCAlu⟩ := splitFaces_across_spoke C A hR hCA hA
  let T : ThreeArcRim G :=
    { a := x.snd, b := z.snd, c := y.snd
      p := A.upper, q := C.upper, r := B.upper
      hp := A.up_path, hq := C.up_path, hr := B.up_path
      hab := ha.2.2.1, hbc := hc.2.2.1, hca := hb.2.2.1
      hpos := ⟨A.up_pos, C.up_pos, B.up_pos⟩
      hpq := fun _ hp hq => hCAu _ hq hp
      hqr := fun _ hq hr => hBCu _ hr hq
      hrp := fun _ hr hp => hABu _ hp hr }
  let pU := A.lower.reverse.copy rfl (dart_symm_head z)
  let qU := C.lower.reverse.copy rfl (dart_symm_head y)
  let rU := B.lower.reverse.copy rfl (dart_symm_head x)
  let U : ThreeArcRim G :=
    { a := x.fst, b := z.fst, c := y.fst
      p := pU, q := qU, r := rU
      hp := by
        apply SimpleGraph.Walk.IsPath.mk'
        simpa only [pU, SimpleGraph.Walk.support_copy] using A.lo_path.reverse.support_nodup
      hq := by
        apply SimpleGraph.Walk.IsPath.mk'
        simpa only [qU, SimpleGraph.Walk.support_copy] using C.lo_path.reverse.support_nodup
      hr := by
        apply SimpleGraph.Walk.IsPath.mk'
        simpa only [rU, SimpleGraph.Walk.support_copy] using B.lo_path.reverse.support_nodup
      hab := ha.2.1, hbc := hc.2.1, hca := hb.2.1
      hpos := by
        have h : 0 < A.lower.length ∧ 0 < C.lower.length ∧ 0 < B.lower.length :=
          ⟨A.lo_pos, C.lo_pos, B.lo_pos⟩
        simpa only [pU, qU, rU, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse] using h
      hpq := by
        simp only [pU, qU, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        intro v hp hq
        exact hCAl _ hq hp
      hqr := by
        simp only [qU, rU, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        intro v hq hr
        exact hBCl _ hr hq
      hrp := by
        simp only [pU, rU, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        intro v hr hp
        exact hABl _ hp hr }
  have hSep : T.vertices.Disjoint U.vertices := by
    rw [List.disjoint_left]
    intro v ht hu
    simp only [ThreeArcRim.vertices, T, U, pU, qU, rU, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_reverse, List.mem_append, List.mem_reverse, or_assoc] at ht hu
    rcases ht with ht | ht | ht <;> rcases hu with hu | hu | hu
    · exact List.disjoint_left.1 A.support_disjoint ht hu
    · exact List.disjoint_left.1 hCAlu ht hu
    · exact List.disjoint_left.1 hABul ht hu
    · exact List.disjoint_left.1 hCAul ht hu
    · exact List.disjoint_left.1 C.support_disjoint ht hu
    · exact List.disjoint_left.1 hBClu ht hu
    · exact List.disjoint_left.1 hABlu ht hu
    · exact List.disjoint_left.1 hBCul ht hu
    · exact List.disjoint_left.1 B.support_disjoint ht hu
  have h0 : A.upper.length + A.lower.length = 5 := Nat.add_right_cancel (A.lengths.trans hx)
  have h1 : C.upper.length + C.lower.length = 5 := Nat.add_right_cancel (C.lengths.trans hz)
  have h2 : B.upper.length + B.lower.length = 4 := Nat.add_right_cancel (B.lengths.trans hy)
  have hLp : U.p.length = A.lower.length :=
    (SimpleGraph.Walk.length_copy A.lower.reverse rfl (dart_symm_head z)).trans
      (SimpleGraph.Walk.length_reverse A.lower)
  have hLq : U.q.length = C.lower.length :=
    (SimpleGraph.Walk.length_copy C.lower.reverse rfl (dart_symm_head y)).trans
      (SimpleGraph.Walk.length_reverse C.lower)
  have hLr : U.r.length = B.lower.length :=
    (SimpleGraph.Walk.length_copy B.lower.reverse rfl (dart_symm_head x)).trans
      (SimpleGraph.Walk.length_reverse B.lower)
  have hP : T.p.length + U.p.length = 5 := (congrArg (fun n => T.p.length + n) hLp).trans h0
  have hQ : T.q.length + U.q.length = 5 := (congrArg (fun n => T.q.length + n) hLq).trans h1
  have hR' : T.r.length + U.r.length = 4 := (congrArg (fun n => T.r.length + n) hLr).trans h2
  have hPat := T.seven_seven_six_rim_lengths (B := U) hSep x.adj.symm z.adj.symm y.adj.symm
    hNo3 hNo4 hNo8 hP hQ hR'
  have hAu := A.up_length
  have hBu := B.up_length
  have hCu := C.up_length
  rcases hPat with ⟨ha0, hc0, hb0, _, _, _⟩ | ⟨ha0, hc0, hb0, _, _, _⟩
  · left
    change A.upper.length = 1 at ha0
    change C.upper.length = 4 at hc0
    change B.upper.length = 2 at hb0
    exact ⟨(show A.index.val = 2 by omega) ▸ A.index_dart,
      (show C.index.val = 5 by omega) ▸ C.index_dart,
      (show B.index.val = 3 by omega) ▸ B.index_dart⟩
  · right
    change A.upper.length = 4 at ha0
    change C.upper.length = 1 at hc0
    change B.upper.length = 2 at hb0
    exact ⟨(show A.index.val = 5 by omega) ▸ A.index_dart,
      (show C.index.val = 2 by omega) ▸ C.index_dart,
      (show B.index.val = 3 by omega) ▸ B.index_dart⟩

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

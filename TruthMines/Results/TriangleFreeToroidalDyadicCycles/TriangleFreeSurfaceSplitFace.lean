module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceIntervals
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFacePair

/-!
# A facial boundary cut at two disjoint edges

The directed edges determine which two endpoints belong to each exterior
arc. Both walks lie in the original face and their supports are disjoint.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V}

def DartsApart (d e : G.Dart) : Prop :=
  d.fst ≠ e.fst ∧ d.fst ≠ e.snd ∧ d.snd ≠ e.fst ∧ d.snd ≠ e.snd

structure SplitFace (R : CyclicNeighbors G) (d e : G.Dart) where
  upper : G.Walk d.snd e.fst
  lower : G.Walk e.snd d.fst
  up_path : upper.IsPath
  lo_path : lower.IsPath
  up_pos : 0 < upper.length
  lo_pos : 0 < lower.length
  lengths : upper.length + lower.length + 2 = R.faceSize d
  index : Fin (R.faceSize d)
  index_dart : R.faceDart index.val d = e
  up_length : upper.length = index.val - 1
  lo_length : lower.length = R.faceSize d - (index.val + 1)
  up_face {v : V} : v ∈ upper.support → R.faceHasVertex d v
  lo_face {v : V} : v ∈ lower.support → R.faceHasVertex d v
  support_disjoint : upper.support.Disjoint lower.support

theorem exists_splitFace (R : CyclicNeighbors G) {d e : G.Dart} (hR : R.IsPolyhedral)
    (hApart : DartsApart d e) (hFace : R.faceStep.SameCycle d e) (hPos : 0 < R.faceSize d) :
    Nonempty (SplitFace R d e) := by
  obtain ⟨i, hi⟩ := R.exists_faceDart_of_sameCycle hPos hFace
  have hLt := i.isLt
  have hStart : 1 < i.val := by
    by_contra! hh
    have hx : i.val = 0 ∨ i.val = 1 := by omega
    rcases hx with hx | hx
    · rw [hx] at hi
      exact hApart.1 (congrArg (fun f : G.Dart => f.fst) hi)
    · rw [hx] at hi
      exact hApart.2.2.1 ((R.faceDart_one_fst d).symm.trans
        (congrArg (fun f : G.Dart => f.fst) hi))
  have hs : R.faceDart (i.val + 1) d = R.faceStep e := by
    rw [← R.faceDart_add, hi]
    rfl
  have he : i.val + 1 < R.faceSize d := by
    by_contra! hh
    have hn : i.val + 1 = R.faceSize d := by omega
    rw [hn, R.faceDart_close] at hs
    exact hApart.2.1 ((congrArg (fun f : G.Dart => f.fst) hs).trans (R.faceStep_fst e))
  have hOff : i.val + 1 ≤ R.faceSize d := by omega
  let p : G.Walk d.snd e.fst := (R.faceInterval d 1 (i.val - 1)).copy
    (R.faceDart_one_fst d) (by rw [Nat.add_sub_of_le (by omega : 1 ≤ i.val), hi])
  let q : G.Walk e.snd d.fst := (R.faceArc d (i.val + 1) hOff).copy
    ((congrArg (fun d : G.Dart => d.fst) hs).trans (R.faceStep_fst e)) rfl
  have hpLen : p.length = i.val - 1 := by
    rw [show p = _ by rfl, SimpleGraph.Walk.length_copy, R.faceInterval_length]
  have hqLen : q.length = R.faceSize d - (i.val + 1) := by
    rw [show q = _ by rfl, SimpleGraph.Walk.length_copy, R.faceArc_length]
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp only [p, SimpleGraph.Walk.support_copy]
    exact (R.faceInterval_isPath hR d 1 (i.val - 1) (by omega)).support_nodup)
  have hq : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp only [q, SimpleGraph.Walk.support_copy]
    exact (R.faceArc_isPath hR d _ hOff (by omega)).support_nodup)
  have hSep : p.support.Disjoint q.support := by
    rw [List.disjoint_left]
    intro v hpv hqv
    simp only [p, q, SimpleGraph.Walk.support_copy, R.faceInterval_support, R.faceArc_support,
      List.mem_ofFn] at hpv hqv
    obtain ⟨j, hj⟩ := hpv
    obtain ⟨k, hk⟩ := hqv
    have hjLt := j.isLt
    have hkLt := k.isLt
    have hu : 1 + j.val < R.faceSize d := by omega
    have hqLe : i.val + 1 + k.val ≤ R.faceSize d := by omega
    by_cases hLast : i.val + 1 + k.val = R.faceSize d
    · rw [hLast, R.faceDart_close] at hk
      have heq := R.faceIndex_eq_of_vertex_eq hR d hu (j := 0) hPos (hj.trans hk.symm)
      omega
    · have heq := R.faceIndex_eq_of_vertex_eq hR d hu (by omega) (hj.trans hk.symm)
      omega
  refine ⟨⟨p, q, hp, hq, by omega, by omega, by omega, i, hi, hpLen, hqLen, ?_, ?_, hSep⟩⟩
  · intro x hx
    simp only [p, SimpleGraph.Walk.support_copy] at hx
    exact R.faceInterval_mem_face d 1 _ hx
  · intro x hx
    simp only [q, SimpleGraph.Walk.support_copy] at hx
    exact R.faceArc_mem_face d _ hOff hx

theorem faceHasVertex_congr (R : CyclicNeighbors G) {d e : G.Dart} {v : V}
    (h : R.faceStep.SameCycle d e) : R.faceHasVertex d v ↔ R.faceHasVertex e v := by
  constructor
  · rintro ⟨f, hf, hv⟩
    exact ⟨f, h.symm.trans hf, hv⟩
  · rintro ⟨f, hf, hv⟩
    exact ⟨f, h.trans hf, hv⟩

theorem face_meet_only_at_spoke (R : CyclicNeighbors G) {d e : G.Dart} (sp : G.Dart)
    (hR : R.IsPolyhedral) (hNo : ¬ R.faceStep.SameCycle d e)
    (hA : R.faceStep.SameCycle d sp) (hB : R.faceStep.SameCycle e sp.symm)
    {v : V} (hD : R.faceHasVertex d v) (hE : R.faceHasVertex e v) :
    v = sp.fst ∨ v = sp.snd := by
  exact (hR.2 _ _ hNo _ _ sp.adj.ne
    ((R.faceHasVertex_congr hA).2 (R.faceContains_dart_tail sp))
    ((R.faceHasVertex_congr hA).2 (R.faceContains_dart_head sp))
    ((R.faceHasVertex_congr hB).2 (R.faceContains_dart_head sp.symm))
    ((R.faceHasVertex_congr hB).2 (R.faceContains_dart_tail sp.symm))).2.2 _ hD hE

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

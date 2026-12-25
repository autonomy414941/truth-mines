module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceIntervals

/-!
# The directed edge list of a facial boundary

The facial orbit supplies a closed walk with one occurrence of each
directed boundary edge. These occurrences can be chosen for detours.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem facePrefix_darts (k : ℕ) (d : G.Dart) :
    (R.facePrefix k d).darts = List.ofFn (fun i : Fin k => R.faceDart i.val d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    let e : G.Dart := ⟨(d.fst, (R.faceStep d).fst), by simpa only [R.faceStep_fst] using d.adj⟩
    have he : e = d := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext rfl (R.faceStep_fst d)
    change e :: (R.facePrefix k (R.faceStep d)).darts = _
    conv_rhs => rw [List.ofFn_succ]
    rw [he, ih]
    rfl

noncomputable def faceCycleWalk (d : G.Dart) : G.Walk d.fst d.fst :=
  (R.facePrefix (R.faceSize d) d).copy rfl
    (congrArg (fun s : G.Dart => s.fst) (R.faceDart_close d))

theorem faceCycleWalk_length (d : G.Dart) : (R.faceCycleWalk d).length = R.faceSize d := by
  rw [faceCycleWalk, SimpleGraph.Walk.length_copy, R.facePrefix_length]

theorem faceCycleWalk_darts (d : G.Dart) :
    (R.faceCycleWalk d).darts = List.ofFn (fun i : Fin (R.faceSize d) => R.faceDart i.val d) := by
  rw [faceCycleWalk, SimpleGraph.Walk.darts_copy, R.facePrefix_darts]

theorem faceCycleWalk_darts_nodup (hR : R.IsPolyhedral) (d : G.Dart) :
    (R.faceCycleWalk d).darts.Nodup := by
  rw [R.faceCycleWalk_darts, List.nodup_ofFn]
  intro i j h
  exact Fin.ext (R.faceIndex_eq_of_vertex_eq hR d i.isLt j.isLt
    (congrArg (fun s : G.Dart => s.fst) h))

theorem mem_faceCycleWalk_darts_sameCycle {d e : G.Dart} (he : e ∈ (R.faceCycleWalk d).darts) :
    R.faceStep.SameCycle d e := by
  rw [R.faceCycleWalk_darts, List.mem_ofFn] at he
  obtain ⟨i, hi⟩ := he
  exact hi ▸ R.faceDart_sameCycle i.val d

theorem sameCycle_mem_faceCycleWalk_darts {d e : G.Dart} (hPos : 0 < R.faceSize d)
    (he : R.faceStep.SameCycle d e) : e ∈ (R.faceCycleWalk d).darts := by
  obtain ⟨i, hi⟩ := R.exists_faceDart_of_sameCycle hPos he
  rw [R.faceCycleWalk_darts, List.mem_ofFn]
  exact ⟨i, hi⟩

theorem sameCycle_distinct_head (hR : R.IsPolyhedral) {d e : G.Dart}
    (hs : R.faceStep.SameCycle d e) (hne : d ≠ e) : d.snd ≠ e.snd := by
  intro h
  have hs' : R.faceStep.SameCycle (R.faceStep d) (R.faceStep e) :=
    (R.faceDart_sameCycle 1 d).symm.trans (hs.trans (R.faceDart_sameCycle 1 e))
  have he := hR.1 _ _ hs' (by simpa only [R.faceStep_fst] using h)
  exact hne (R.faceStep.injective he)

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

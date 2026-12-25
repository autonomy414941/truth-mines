module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceIntervals
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceCorner
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSplitFace

/-!
# External arcs around a cubic facial boundary

The face on the other side of an oriented edge follows two outward
spokes. The intervening interval is a simple path of length equal to the
neighboring face size minus three.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def spoke (d : G.Dart) : G.Dart := R.next d

theorem opposite_face_uses_next_spoke {d : G.Dart}
    (hCube : Function.minimalPeriod (⇑R.next) d.symm = 3) :
    R.faceStep (R.spoke (R.faceStep d)).symm = d.symm := by
  have hk := Function.isPeriodicPt_minimalPeriod (⇑R.next) d.symm
  rw [hCube] at hk
  change R.next (R.next (R.next d.symm)) = d.symm at hk
  rw [R.faceStep_symm]
  exact hk

structure SpokedBoundary (R : CyclicNeighbors G) (d : G.Dart) where
  outer : G.Walk (R.spoke d).snd (R.spoke (R.faceStep d)).snd
  isPath : outer.IsPath
  length_eq : outer.length = R.faceSize d.symm - 3
  getVert_eq {i : ℕ} (hi : i ≤ outer.length) : outer.getVert i = (R.faceDart (2 + i) d.symm).fst
  mem_face {v : V} : v ∈ outer.support → R.faceHasVertex d.symm v
  avoids_first : d.fst ∉ outer.support
  avoids_second : d.snd ∉ outer.support
  next_spoke_face : R.faceStep.SameCycle d.symm (R.spoke (R.faceStep d)).symm

theorem exists_spokedBoundary (hR : R.IsPolyhedral) (d : G.Dart)
    (hCube : Function.minimalPeriod (⇑R.next) d.symm = 3) (hLen : 3 ≤ R.faceSize d.symm) :
    Nonempty (SpokedBoundary R d) := by
  let e := d.symm
  let n := R.faceSize e
  have hn : 3 ≤ n := hLen
  have hNext := R.opposite_face_uses_next_spoke hCube
  have hAt : R.faceDart (n - 1) e = (R.spoke (R.faceStep d)).symm := by
    apply R.faceStep.injective
    calc
      R.faceStep (R.faceDart (n - 1) e) = R.faceDart (n - 1 + 1) e :=
        R.faceDart_add (n - 1) 1 e
      _ = e := by rw [Nat.sub_add_cancel (by omega), R.faceDart_close]
      _ = _ := hNext.symm
  have hb : (R.faceDart 2 e).fst = (R.spoke d).snd := R.cornerArc_fst d
  have he : (R.faceDart (2 + (n - 3)) e).fst = (R.spoke (R.faceStep d)).snd := by
    rw [show 2 + (n - 3) = n - 1 by omega, hAt, dart_symm_tail]
  let t := (R.faceInterval e 2 (n - 3)).copy hb he
  have hT : t.length = n - 3 := by
    simp only [t, SimpleGraph.Walk.length_copy, R.faceInterval_length]
  have ht : t.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simp only [t, SimpleGraph.Walk.support_copy]
    exact (R.faceInterval_isPath hR e 2 _ (by change n - 3 < n; omega)).support_nodup)
  have hMem {v : V} (hv : v ∈ t.support) : R.faceHasVertex e v := by
    simp only [t, SimpleGraph.Walk.support_copy] at hv
    exact R.faceInterval_mem_face e _ _ hv
  have hAvoid (j : ℕ) (hj : j < 2) : (R.faceDart j e).fst ∉ t.support := by
    intro hv
    simp only [t, SimpleGraph.Walk.support_copy, R.faceInterval_support, List.mem_ofFn] at hv
    obtain ⟨i, hi⟩ := hv
    have hiLt := i.isLt
    have hEq := R.faceIndex_eq_of_vertex_eq hR e (i := 2 + i.val) (j := j)
      (by change 2 + i.val < n; omega) (by change j < n; omega) hi
    omega
  refine ⟨⟨t, ht, hT, ?_, hMem, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [t.getVert_eq_support_getElem hi]
    simp only [t, SimpleGraph.Walk.support_copy, R.faceInterval_support, List.getElem_ofFn]
    rfl
  · have heq : (R.faceDart 1 e).fst = d.fst := R.faceDart_one_fst e
    have h := hAvoid 1 (by decide)
    rwa [heq] at h
  · exact hAvoid 0 (by decide)
  · exact hAt ▸ R.faceDart_sameCycle (n - 1) e

theorem outer_face_edge_consecutive (hR : R.IsPolyhedral) {d : G.Dart}
    (B : SpokedBoundary R d) (hMin : 3 ≤ R.faceSize d.symm) {i j : ℕ}
    (hi : i ≤ B.outer.length) (hj : j ≤ B.outer.length)
    (hEdge : R.faceHasEdge d.symm (B.outer.getVert i) (B.outer.getVert j)) :
    i + 1 = j ∨ j + 1 = i := by
  rw [B.getVert_eq hi, B.getVert_eq hj] at hEdge
  have hLen := B.length_eq
  obtain ⟨e, he, hEnds⟩ := hEdge
  obtain ⟨k, hk⟩ := R.exists_faceDart_of_sameCycle (by omega) he
  have hk' := k.isLt
  have hMove : (R.faceDart (k.val + 1) d.symm).fst = e.snd := by
    rw [← R.faceDart_add, hk, R.faceDart_one_fst]
  rcases hEnds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hkI := R.faceIndex_eq_of_vertex_eq hR d.symm hk' (show 2 + i < R.faceSize d.symm by omega)
      ((congrArg (fun a : G.Dart => a.fst) hk).trans h₁)
    have hkJ := R.faceIndex_mod_eq_of_vertex_eq hR d.symm (by omega) (hMove.trans h₂)
    rw [Nat.mod_eq_of_lt (show 2 + j < R.faceSize d.symm by omega)] at hkJ
    by_cases hr : k.val + 1 < R.faceSize d.symm
    · rw [Nat.mod_eq_of_lt hr] at hkJ
      omega
    · have hm : k.val + 1 = R.faceSize d.symm := by omega
      rw [hm, Nat.mod_self] at hkJ
      omega
  · have hkJ := R.faceIndex_eq_of_vertex_eq hR d.symm hk' (show 2 + j < R.faceSize d.symm by omega)
      ((congrArg (fun a : G.Dart => a.fst) hk).trans h₁)
    have hkI := R.faceIndex_mod_eq_of_vertex_eq hR d.symm (by omega) (hMove.trans h₂)
    rw [Nat.mod_eq_of_lt (show 2 + i < R.faceSize d.symm by omega)] at hkI
    by_cases hr : k.val + 1 < R.faceSize d.symm
    · rw [Nat.mod_eq_of_lt hr] at hkI
      omega
    · have hm : k.val + 1 = R.faceSize d.symm := by omega
      rw [hm, Nat.mod_self] at hkI
      omega

theorem spoked_boundaries_meet_at_shared_spoke (hR : R.IsPolyhedral) (d : G.Dart)
    (A : SpokedBoundary R d) (B : SpokedBoundary R (R.faceStep d))
    (hDiff : ¬ R.faceStep.SameCycle d.symm (R.faceStep d).symm) {v : V}
    (ha : v ∈ A.outer.support) (hb : v ∈ B.outer.support) :
    v = (R.spoke (R.faceStep d)).snd := by
  let e := R.faceStep d
  let s := R.spoke e
  have hLow : R.faceStep.SameCycle e.symm s := by
    have h := R.faceDart_sameCycle 1 e.symm
    change R.faceStep.SameCycle e.symm (R.faceStep e.symm) at h
    rwa [R.faceStep_symm] at h
  have hx := R.face_meet_only_at_spoke s.symm hR hDiff A.next_spoke_face
    (by simpa only [SimpleGraph.Dart.symm_symm] using hLow) (A.mem_face ha) (B.mem_face hb)
  rcases hx with h | h
  · exact h
  · have hV : s.fst = d.snd := (R.preservesTail e).trans (R.faceStep_fst d)
    exact False.elim (A.avoids_second ((h.trans hV) ▸ ha))

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

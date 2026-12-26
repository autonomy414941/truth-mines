module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceDarts
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSplitFace
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFacePair
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceElevenTransfer
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSubdivisions

/-!
# Detours across faces adjoining an oriented boundary

The orientations and the proper face intersections imply that any two
replacement paths have disjoint tails, provided that their common
vertices belong to the original face. Thus pentagon contributions
force the length 16 at both the heptagon and the decagon budgets.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

private theorem no_repetition_of_start {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h q =>
    have hn := hp.support_nodup
    change (_ :: q.support).Nodup at hn
    exact (List.nodup_cons.1 hn).1

theorem face_detour_tails_disjoint (hR : R.IsPolyhedral) (d : G.Dart)
    (rep : (e : G.Dart) → G.Walk e.fst e.snd)
    (hPath : ∀ e ∈ (R.faceCycleWalk d).darts, (rep e).IsPath)
    (hOnly : ∀ e ∈ (R.faceCycleWalk d).darts, ∀ v ∈ (rep e).support,
      R.faceHasVertex d v → v = e.fst ∨ v = e.snd)
    (hMeet : ∀ e ∈ (R.faceCycleWalk d).darts, ∀ f ∈ (R.faceCycleWalk d).darts, e ≠ f →
      ∀ v ∈ (rep e).support, v ∈ (rep f).support → R.faceHasVertex d v) :
    (R.faceCycleWalk d).darts.Pairwise (fun e f => (rep e).support.tail.Disjoint (rep f).support.tail) := by
  apply List.Pairwise.imp_of_mem _ (R.faceCycleWalk_darts_nodup hR d)
  intro e f he hf hn
  rw [List.disjoint_left]
  intro v hvE hvF
  have hve := List.mem_of_mem_tail hvE
  have hvf := List.mem_of_mem_tail hvF
  have hVF := hMeet e he f hf hn v hve hvf
  have hEndE : v = e.snd := by
    rcases hOnly e he v hve hVF with h | h
    · exact False.elim (no_repetition_of_start _ (hPath e he) (h ▸ hvE))
    · exact h
  have hEndF : v = f.snd := by
    rcases hOnly f hf v hvf hVF with h | h
    · exact False.elim (no_repetition_of_start _ (hPath f hf) (h ▸ hvF))
    · exact h
  have hsE := R.mem_faceCycleWalk_darts_sameCycle he
  have hsF := R.mem_faceCycleWalk_darts_sameCycle hf
  exact R.sameCycle_distinct_head hR (hsE.symm.trans hsF) hn (hEndE.symm.trans hEndF)

noncomputable def boundaryPentagonDetour (pick : G.Dart → Bool) (e : G.Dart) :
    G.Walk e.fst e.snd := by
  classical
  exact if h : pick e = true ∧ R.faceSize e.symm = 5 then
    (R.edgeComplement e.symm (by omega)).copy (dart_symm_head e) (dart_symm_tail e)
  else e.adj.toWalk

theorem boundary_pentagon_detours_cycle (hR : R.IsPolyhedral) (d : G.Dart) (hLen : 3 ≤ R.faceSize d)
    (pick : G.Dart → Bool)
    (hPent : ∀ e ∈ (R.faceCycleWalk d).darts, pick e = true → R.faceSize e.symm = 5)
    (hSep : ∀ e ∈ (R.faceCycleWalk d).darts, ∀ f ∈ (R.faceCycleWalk d).darts, e ≠ f →
      pick e = true → pick f = true → ∀ v, R.faceHasVertex e.symm v → ¬ R.faceHasVertex f.symm v) :
    HasCycleLength G (R.faceSize d + 3 * (R.faceCycleWalk d).darts.countP pick) := by
  classical
  let rep := R.boundaryPentagonDetour pick
  have hPath (e : G.Dart) (he : e ∈ (R.faceCycleWalk d).darts) : (rep e).IsPath := by
    by_cases h : pick e = true
    · apply SimpleGraph.Walk.IsPath.mk'
      have hP := hPent e he h
      have hT : pick e = true ∧ R.faceSize e.symm = 5 := ⟨h, hP⟩
      simp only [rep, boundaryPentagonDetour, dite_eq_left hT, SimpleGraph.Walk.support_copy]
      exact (R.edgeComplement_isPath hR e.symm (by omega)).support_nodup
    · have hF : ¬ (pick e = true ∧ R.faceSize e.symm = 5) := fun h' => h h'.1
      simpa only [rep, boundaryPentagonDetour, dite_eq_right hF] using e.adj.isPath_toWalk
  have hFace e he := R.mem_faceCycleWalk_darts_sameCycle (d := d) (e := e) he
  have hArc (e : G.Dart) (he : e ∈ (R.faceCycleWalk d).darts) (hb : pick e = true) {v : V}
      (hv : v ∈ (rep e).support) : R.faceHasVertex e.symm v := by
    have hE : pick e = true ∧ R.faceSize e.symm = 5 := ⟨hb, hPent e he hb⟩
    simp only [rep, boundaryPentagonDetour, dite_eq_left hE, SimpleGraph.Walk.support_copy] at hv
    exact R.edgeComplement_mem_face _ _ hv
  have hTrivial (e : G.Dart) (he : e ∈ (R.faceCycleWalk d).darts) (hb : pick e ≠ true) {v : V}
      (hv : v ∈ (rep e).support) : (v = e.fst ∨ v = e.snd) ∧ R.faceHasVertex d v := by
    have hF : ¬ (pick e = true ∧ R.faceSize e.symm = 5) := fun h' => hb h'.1
    simp only [rep, boundaryPentagonDetour, dite_eq_right hF] at hv
    change v ∈ [e.fst, e.snd] at hv
    have hh : v = e.fst ∨ v = e.snd := by simpa using hv
    refine ⟨hh, (R.faceHasVertex_congr (hFace e he)).2 ?_⟩
    rcases hh with rfl | rfl
    · exact R.faceContains_dart_tail e
    · exact R.faceContains_dart_head e
  have hOnly (e : G.Dart) (he : e ∈ (R.faceCycleWalk d).darts) (v : V) (hv : v ∈ (rep e).support)
      (hF : R.faceHasVertex d v) : v = e.fst ∨ v = e.snd := by
    by_cases hb : pick e = true
    · have hs := hFace e he
      have hSize := R.faceSize_sameCycle hs
      exact R.face_meet_only_at_spoke e hR (R.face_step_other_side_distinct hR e (by omega))
        (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _)
        ((R.faceHasVertex_congr hs).1 hF) (hArc e he hb hv)
    · exact (hTrivial e he hb hv).1
  have hMeet (e : G.Dart) (he : e ∈ (R.faceCycleWalk d).darts)
      (f : G.Dart) (hf : f ∈ (R.faceCycleWalk d).darts) (hn : e ≠ f)
      (v : V) (hv : v ∈ (rep e).support) (hw : v ∈ (rep f).support) : R.faceHasVertex d v := by
    by_cases hE : pick e = true
    · by_cases hF : pick f = true
      · exact False.elim (hSep e he f hf hn hE hF v (hArc e he hE hv) (hArc f hf hF hw))
      · exact (hTrivial f hf hF hw).2
    · exact (hTrivial e he hE hv).2
  have hLengths (e : G.Dart) (he : e ∈ (R.faceCycleWalk d).darts) :
      (rep e).length = if pick e then 4 else 1 := by
    by_cases hb : pick e = true
    · have hP := hPent e he hb
      simp [rep, boundaryPentagonDetour, SimpleGraph.Walk.length_copy,
        R.edgeComplement_length, hP, hb]
    · simp [rep, boundaryPentagonDetour, hb]
  have hD := R.face_detour_tails_disjoint hR d rep hPath hOnly hMeet
  have hl : 3 ≤ (R.faceCycleWalk d).length + 3 * (R.faceCycleWalk d).darts.countP pick := by
    rw [R.faceCycleWalk_length]
    omega
  have hCy := pentagon_detours_cycle (R.faceCycleWalk d) rep pick
    (fun e he => (hPath e he).support_nodup.tail) hD hLengths hl
  rwa [R.faceCycleWalk_length] at hCy

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

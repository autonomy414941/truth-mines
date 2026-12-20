module

public import TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurfaceOrbitCounts

/-!
# Short face boundaries and elementary short cycles
-/

@[expose] public section

namespace TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface

theorem triangle_of_adjacencies {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : HasCycleLength G 3 := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hn : w.support.tail.Nodup := by
    change [b, c, a].Nodup
    simp [hab.ne, hab.ne.symm, hbc.ne, hbc.ne.symm, hca.ne, hca.ne.symm]
  exact ⟨a, w, cycle_of_supportTail_nodup w hn (by change 3 ≤ 3; omega), rfl⟩

theorem quadrangle_of_adjacencies {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : HasCycleLength G 4 := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hn : w.support.tail.Nodup := by
    change [b, c, d, a].Nodup
    simp [hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  exact ⟨a, w, cycle_of_supportTail_nodup w hn (by change 3 ≤ 4; omega), rfl⟩

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem proper_face_has_boundary_cycle (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : 3 ≤ R.faceSize d) : HasCycleLength G (R.faceSize d) := by
  let p := d.adj.toWalk
  let q := R.edgeComplement d (by omega)
  have hmeet : ∀ x ∈ p.support, x ∈ q.support → x = d.fst ∨ x = d.snd := by
    intro x hx _
    change x ∈ [d.fst, d.snd] at hx
    simpa using hx
  have hp : p.length = 1 := rfl
  have hq : q.length = R.faceSize d - 1 := R.edgeComplement_length d _
  have hs : p.length + q.length = R.faceSize d := by omega
  rw [← hs]
  obtain ⟨w, hw, hwLen⟩ := two_arc_boundary p q d.adj.isPath_toWalk
    (R.edgeComplement_isPath hR d _) hmeet (by omega)
  exact ⟨d.fst, w, hw, hwLen⟩

theorem faceSize_at_least_three [Fintype V] [DecidableRel G.Adj] (d : G.Dart)
    (hMin : ∀ v, 3 ≤ G.degree v) : 3 ≤ R.faceSize d := by
  have hPos := perm_period_positive R.faceStep d
  change 0 < R.faceSize d at hPos
  by_contra h
  have hn : R.faceSize d = 1 ∨ R.faceSize d = 2 := by omega
  rcases hn with h₁ | h₂
  · have hf := R.faceDart_close d
    rw [h₁] at hf
    have he := congrArg (fun e : G.Dart => e.fst) hf
    change (R.faceStep d).fst = d.fst at he
    rw [R.faceStep_fst] at he
    exact d.adj.ne he.symm
  · have hf := R.faceDart_close d
    rw [h₂] at hf
    have hEnd : (R.faceStep d).snd = d.fst :=
      (R.faceStep_fst (R.faceStep d)).symm.trans (congrArg (fun e : G.Dart => e.fst) hf)
    have hFlip : R.faceStep d = d.symm := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext (R.faceStep_fst d) hEnd
    have hFixed : Function.IsPeriodicPt (⇑R.next) 1 d.symm := by
      change R.next d.symm = d.symm
      exact hFlip
    have he := hFixed.minimalPeriod_le (by decide)
    rw [R.next_period_eq_degree] at he
    have hdeg := hMin d.symm.fst
    omega

theorem faceSize_at_least_five [Fintype V] [DecidableRel G.Adj] (hR : R.IsPolyhedral)
    (d : G.Dart) (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3)
    (hNo4 : ¬ HasCycleLength G 4) : 5 ≤ R.faceSize d := by
  have h₀ := R.faceSize_at_least_three d hMin
  have hCycle := R.proper_face_has_boundary_cycle hR d h₀
  by_contra hN
  have hCases : R.faceSize d = 3 ∨ R.faceSize d = 4 := by omega
  exact hCases.elim (fun h => hNo3 (h ▸ hCycle)) (fun h => hNo4 (h ▸ hCycle))

end CyclicNeighbors
end TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface

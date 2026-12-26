module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCollarChart

/-!
# Proper intersections in a pentagonal collar

Distinct exterior arcs have restricted overlaps. Consecutive arcs meet
only at their common spoke; of two nonconsecutive arcs, the first cannot
meet the second at its final point, nor the second at its initial point.
Two distinct contact points on the same pair of arcs must be adjacent
on both arcs, and exhaust their intersection.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem pentagon_distinct_opposites (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) {i j : Fin 5} (hIJ : i ≠ j) :
    ¬ R.faceStep.SameCycle (R.pentagonDart d i).symm (R.pentagonDart d j).symm := by
  let e := R.pentagonDart d
  have hS := (R.faceDart_sameCycle i.val d).symm.trans (R.faceDart_sameCycle j.val d)
  refine R.distinct_boundary_edges_have_distinct_opposite_faces hR ?_ hS ?_
  · change 3 ≤ R.faceSize (R.faceDart i.val d)
    rw [R.faceSize_sameCycle (R.faceDart_sameCycle i.val d).symm, hLen]
    decide
  · intro h
    have h' : (R.faceDart i.val d).fst = (R.faceDart j.val d).fst :=
      congrArg (fun a : G.Dart => a.fst) h
    exact hIJ (Fin.ext (R.faceIndex_eq_of_vertex_eq hR d (by rw [hLen]; exact i.isLt)
      (by rw [hLen]; exact j.isLt) h'))

theorem pentagon_outer_avoids_centers (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i)) (i j : Fin 5) :
    (R.pentagonDart d j).fst ∉ (B i).outer.support := by
  intro h
  let e := R.pentagonDart d i
  have hs := (R.faceDart_sameCycle i.val d).symm.trans (R.faceDart_sameCycle j.val d)
  have hE : 3 ≤ R.faceSize e := by
    change 3 ≤ R.faceSize (R.faceDart i.val d)
    rw [R.faceSize_sameCycle (R.faceDart_sameCycle i.val d).symm, hLen]
    decide
  have hx := R.face_meet_only_at_spoke e hR (R.face_step_other_side_distinct hR e hE)
    (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _)
    ⟨R.pentagonDart d j, hs, rfl⟩ ((B i).mem_face h)
  rcases hx with hx | hx
  · exact (B i).avoids_first (hx ▸ h)
  · exact (B i).avoids_second (hx ▸ h)

private theorem spoked_boundary_meet_of_step (hR : R.IsPolyhedral) {c e : G.Dart}
    (hStep : R.faceStep c = e) (A : SpokedBoundary R c) (B : SpokedBoundary R e)
    (hDiff : ¬ R.faceStep.SameCycle c.symm e.symm) {v : V}
    (hA : v ∈ A.outer.support) (hB : v ∈ B.outer.support) :
    v = (R.spoke e).snd := by
  subst e
  exact R.spoked_boundaries_meet_at_shared_spoke hR c A B hDiff hA hB

theorem pentagon_outer_adjacent_meet (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i)) (i : Fin 5) {v : V}
    (h₁ : v ∈ (B i).outer.support) (h₂ : v ∈ (B (i + 1)).outer.support) :
    v = (R.spoke (R.pentagonDart d (i + 1))).snd := by
  have hStep := (R.pentagonDart_step d hLen i).symm
  have hDiff := R.pentagon_distinct_opposites hR d hLen (show i ≠ i + 1 from (by decide : ∀ i : Fin 5, i ≠ i + 1) i)
  exact spoked_boundary_meet_of_step R hR hStep (B i) (B (i + 1)) hDiff h₁ h₂

theorem pentagon_outer_skip_endpoints (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) (hCube : R.IsCubicFace d)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i)) (i : Fin 5) :
    (R.spoke (R.pentagonDart d (i + 1))).snd ∉ (B (i + 2)).outer.support ∧
      (R.spoke (R.pentagonDart d (i + 2))).snd ∉ (B i).outer.support := by
  let A := R.cleanPentagonArms hR d hLen hCube
  have hSkip : (i + 1) + 1 = i + 2 := by rw [add_assoc]; rfl
  have hDiff : i + 1 ≠ i + 2 := (by decide : ∀ i : Fin 5, i + 1 ≠ i + 2) i
  constructor
  · intro h
    have h₀ := (B (i + 1)).outer.start_mem_support
    rw [← hSkip] at h
    have he := R.pentagon_outer_adjacent_meet hR d hLen B (i + 1) h₀ h
    rw [hSkip] at he
    exact hDiff (A.outer_injective hNo3 hNo4 he)
  · intro h
    have hPos : R.faceStep (R.pentagonDart d (i + 1)) = R.pentagonDart d (i + 2) := by
      rw [← R.pentagonDart_step d hLen (i + 1), hSkip]
    have hPos' := congrArg (fun a : G.Dart => (R.spoke a).snd) hPos
    have h₁ : (R.spoke (R.pentagonDart d (i + 2))).snd ∈ (B (i + 1)).outer.support :=
      Eq.mp (congrArg (fun v : V => v ∈ (B (i + 1)).outer.support) hPos')
        (B (i + 1)).outer.end_mem_support
    have he := R.pentagon_outer_adjacent_meet hR d hLen B i h h₁
    exact hDiff.symm (A.outer_injective hNo3 hNo4 he)

theorem pentagon_outer_two_contacts (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i)) {i j : Fin 5}
    (hIJ : i ≠ j) (hMinI : 3 ≤ R.faceSize (R.pentagonDart d i).symm)
    (hMinJ : 3 ≤ R.faceSize (R.pentagonDart d j).symm)
    {a b c e : ℕ} (ha : a ≤ (B i).outer.length) (hb : b ≤ (B j).outer.length)
    (hc : c ≤ (B i).outer.length) (he : e ≤ (B j).outer.length) (hNe : a ≠ c)
    (h₁ : (B i).outer.getVert a = (B j).outer.getVert b)
    (h₂ : (B i).outer.getVert c = (B j).outer.getVert e) :
    (a + 1 = c ∨ c + 1 = a) ∧ (b + 1 = e ∨ e + 1 = b) ∧
      ∀ p q, p ≤ (B i).outer.length → q ≤ (B j).outer.length →
        (B i).outer.getVert p = (B j).outer.getVert q →
        (p = a ∧ q = b) ∨ (p = c ∧ q = e) := by
  have hv : (B i).outer.getVert a ≠ (B i).outer.getVert c :=
    fun h => hNe ((B i).isPath.getVert_injOn ha hc h)
  have h₁I := (B i).mem_face ((B i).outer.getVert_mem_support a)
  have h₂I := (B i).mem_face ((B i).outer.getVert_mem_support c)
  have h₁J := (B j).mem_face ((B j).outer.getVert_mem_support b)
  have h₂J := (B j).mem_face ((B j).outer.getVert_mem_support e)
  have hcF := hR.2 _ _ (R.pentagon_distinct_opposites hR d hLen hIJ) _ _ hv h₁I h₂I
    (h₁.symm ▸ h₁J) (h₂.symm ▸ h₂J)
  refine ⟨R.outer_face_edge_consecutive hR (B i) hMinI ha hc hcF.1,
    R.outer_face_edge_consecutive hR (B j) hMinJ hb he (by rw [← h₁, ← h₂]; exact hcF.2.1), ?_⟩
  intro p q hp hq hPQ
  have hP := (B i).mem_face ((B i).outer.getVert_mem_support p)
  have hQ := (B j).mem_face ((B j).outer.getVert_mem_support q)
  rcases hcF.2.2 _ hP (hPQ.symm ▸ hQ) with hA | hC
  · exact Or.inl ⟨(B i).isPath.getVert_injOn hp ha hA,
      (B j).isPath.getVert_injOn hq hb (hPQ.symm.trans (hA.trans h₁))⟩
  · exact Or.inr ⟨(B i).isPath.getVert_injOn hp hc hC,
      (B j).isPath.getVert_injOn hq he (hPQ.symm.trans (hC.trans h₂))⟩

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

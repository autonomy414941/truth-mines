module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSmallFaces
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSpokedBoundary

/-!
# Distinct spokes of a clean pentagon

In a graph without triangles or squares, the five third neighbors of a
cubic pentagon are distinct and outside the pentagon.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

structure PentagonArms {V : Type*} (G : SimpleGraph V) where
  center : Fin 5 → V
  outer : Fin 5 → V
  center_injective : Function.Injective center
  center_next (i : Fin 5) : G.Adj (center i) (center (i + 1))
  spoke_adj (i : Fin 5) : G.Adj (center i) (outer i)
  not_next (i : Fin 5) : outer i ≠ center (i + 1)
  not_prev (i : Fin 5) : outer i ≠ center (i + 4)

private theorem pent_index_steps :
    ∀ i j : Fin 5, i ≠ j → j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide

private theorem pent_prev_of_next : ∀ i j : Fin 5, i = j + 1 → j = i + 4 := by decide

namespace PentagonArms

variable {V : Type*} {G : SimpleGraph V} (A : PentagonArms G)

theorem outer_not_center (hNo3 : ¬ HasCycleLength G 3) (i j : Fin 5) : A.outer i ≠ A.center j := by
  intro h
  by_cases hEq : i = j
  · subst j
    exact (A.spoke_adj i).ne h.symm
  rcases pent_index_steps i j hEq with hJ | hI | hJ | hI
  · exact A.not_next i (hJ ▸ h)
  · have he := pent_prev_of_next i j hI
    exact A.not_prev i (he ▸ h)
  · have h₁ := A.center_next i
    have h₂ : G.Adj (A.center (i + 1)) (A.center j) := by
      rw [hJ]
      simpa only [add_assoc, show (1 : Fin 5) + 1 = 2 by decide] using A.center_next (i + 1)
    exact hNo3 (triangle_of_adjacencies h₁ h₂ (h ▸ (A.spoke_adj i).symm))
  · have h₁ := A.center_next j
    have h₂ : G.Adj (A.center (j + 1)) (A.center i) := by
      rw [hI]
      simpa only [add_assoc, show (1 : Fin 5) + 1 = 2 by decide] using A.center_next (j + 1)
    exact hNo3 (triangle_of_adjacencies h₁ h₂ (h ▸ A.spoke_adj i))

theorem outer_injective (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) :
    Function.Injective A.outer := by
  intro i j he
  by_contra hNe
  rcases pent_index_steps i j hNe with hJ | hI | hJ | hI
  · have hC : G.Adj (A.center i) (A.center j) := by rw [hJ]; exact A.center_next i
    exact hNo3 (triangle_of_adjacencies hC (A.spoke_adj j) (he ▸ (A.spoke_adj i).symm))
  · have hC : G.Adj (A.center j) (A.center i) := by rw [hI]; exact A.center_next j
    exact hNo3 (triangle_of_adjacencies hC (A.spoke_adj i) (he.symm ▸ (A.spoke_adj j).symm))
  · have hC : G.Adj (A.center (i + 1)) (A.center j) := by
      rw [hJ]
      simpa only [add_assoc, show (1 : Fin 5) + 1 = 2 by decide] using A.center_next (i + 1)
    exact hNo4 (quadrangle_of_adjacencies (A.center_next i) hC (A.spoke_adj j)
      (he ▸ (A.spoke_adj i).symm) (fun h => hNe (A.center_injective h))
      (A.outer_not_center hNo3 j (i + 1)).symm)
  · have hC : G.Adj (A.center (j + 1)) (A.center i) := by
      rw [hI]
      simpa only [add_assoc, show (1 : Fin 5) + 1 = 2 by decide] using A.center_next (j + 1)
    exact hNo4 (quadrangle_of_adjacencies (A.center_next j) hC (A.spoke_adj i)
      (he.symm ▸ (A.spoke_adj j).symm) (fun h => hNe (A.center_injective h).symm)
      (A.outer_not_center hNo3 i (j + 1)).symm)

end PentagonArms

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def pentagonDart (d : G.Dart) (i : Fin 5) : G.Dart := R.faceDart i.val d

theorem pentagonDart_step (d : G.Dart) (hLen : R.faceSize d = 5) (i : Fin 5) :
    R.pentagonDart d (i + 1) = R.faceStep (R.pentagonDart d i) := by
  have hMod : ∀ i : Fin 5, (i + 1).val = (i.val + 1) % 5 := by decide
  change R.faceDart (i + 1).val d = R.faceStep (R.faceDart i.val d)
  have h : (i + 1).val = (i.val + 1) % R.faceSize d := by rw [hLen]; exact hMod i
  rw [h, R.faceDart_mod]
  exact (R.faceDart_add i.val 1 d).symm

theorem next_period_three_not_fixed (e : G.Dart)
    (h : Function.minimalPeriod (⇑R.next) e = 3) : R.next e ≠ e := by
  intro he
  have hp : Function.IsPeriodicPt (⇑R.next) 1 e := he
  have hl := hp.minimalPeriod_le (by decide)
  omega

theorem next_period_three_not_two (e : G.Dart)
    (h : Function.minimalPeriod (⇑R.next) e = 3) : R.next (R.next e) ≠ e := by
  intro he
  have hp : Function.IsPeriodicPt (⇑R.next) 2 e := he
  have hl := hp.minimalPeriod_le (by decide)
  omega

def cleanPentagonArms (hR : R.IsPolyhedral) (d : G.Dart) (hLen : R.faceSize d = 5)
    (hCube : R.IsCubicFace d) : PentagonArms G := by
  let e := R.pentagonDart d
  have hPeriod (i : Fin 5) := hCube (e i) (R.faceDart_sameCycle i.val d)
  have hCenter (i : Fin 5) : (e (i + 1)).fst = (e i).snd := by
    change (R.pentagonDart d (i + 1)).fst = (R.pentagonDart d i).snd
    rw [R.pentagonDart_step d hLen, R.faceStep_fst]
  have hPrev (i : Fin 5) : R.faceStep (e (i + 4)) = e i := by
    have h := (R.pentagonDart_step d hLen (i + 4)).symm
    rw [add_assoc, show (4 : Fin 5) + 1 = 0 by decide, add_zero] at h
    exact h
  exact
    { center := fun i => (e i).fst
      outer := fun i => (R.spoke (e i)).snd
      center_injective := by
        intro i j h
        exact Fin.ext (R.faceIndex_eq_of_vertex_eq hR d (by rw [hLen]; exact i.isLt)
          (by rw [hLen]; exact j.isLt) h)
      center_next := fun i => (hCenter i).symm ▸ (e i).adj
      spoke_adj := by
        intro i
        simpa only [spoke, R.preservesTail] using (R.spoke (e i)).adj
      not_next := by
        intro i h
        have he : R.spoke (e i) = e i := by
          apply SimpleGraph.Dart.ext
          exact Prod.ext (R.preservesTail _) (h.trans (hCenter i))
        exact R.next_period_three_not_fixed _ (hPeriod i) he
      not_prev := by
        intro i h
        have hfst : (R.spoke (e i)).fst = (e (i + 4)).snd :=
          (R.preservesTail _).trans ((congrArg (fun d : G.Dart => d.fst) (hPrev i)).symm.trans
            (R.faceStep_fst (e (i + 4))))
        have he : R.spoke (e i) = (e (i + 4)).symm := by
          apply SimpleGraph.Dart.ext
          exact Prod.ext hfst h
        apply R.next_period_three_not_two _ (hPeriod i)
        change R.next (R.spoke (e i)) = _
        rw [he]
        exact hPrev i }

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

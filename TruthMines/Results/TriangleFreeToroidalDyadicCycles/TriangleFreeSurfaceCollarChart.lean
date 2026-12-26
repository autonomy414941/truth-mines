module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfacePentagonArms
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfacePaths

/-!
# Mapping an actual pentagon collar to the local chart

The arithmetic labels index a clean pentagon, its five spokes, and the
three steps around each adjacent hexagon. If the first neighbor is not a
hexagon, its three exterior edges are omitted.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

noncomputable def spokedFamily [Fintype V] [DecidableRel G.Adj]
    (hR : R.IsPolyhedral) (d : G.Dart) (hLen : R.faceSize d = 5) (hCube : R.IsCubicFace d)
    (hMin : ∀ i : Fin 5, 3 ≤ R.faceSize (R.pentagonDart d i).symm) :
    ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i) := by
  intro i
  let e := R.pentagonDart d i
  have hJ := hCube (R.pentagonDart d (i + 1)) (R.faceDart_sameCycle _ _)
  have hEq : (R.pentagonDart d (i + 1)).fst = e.symm.fst := by
    rw [R.pentagonDart_step d hLen, R.faceStep_fst]
    rfl
  have hC : Function.minimalPeriod (⇑R.next) e.symm = 3 := by
    rwa [R.next_period_eq_degree, ← hEq, ← R.next_period_eq_degree]
  exact Classical.choice (R.exists_spokedBoundary hR e hC (hMin i))

def pentInnerLabel (i : Fin 5) : Fin 20 := ⟨i.val, by have := i.isLt; omega⟩

def pentRimLabel (i : Fin 5) (j : Fin 3) : Fin 20 :=
  ⟨5 + 3 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

def pentChart (d : G.Dart) (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (v : Fin 20) : V :=
  if hv : v.val < 5 then (R.pentagonDart d ⟨v.val, hv⟩).fst
  else
    let i : Fin 5 := ⟨(v.val - 5) / 3, by have := v.isLt; omega⟩
    (B i).outer.getVert ((v.val - 5) % 3)

theorem pentChart_inner (d : G.Dart) (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (i : Fin 5) :
    R.pentChart d B (pentInnerLabel i) = (R.pentagonDart d i).fst := by
  simp [pentChart, pentInnerLabel, i.isLt]

theorem pentChart_rim (d : G.Dart) (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (i : Fin 5) (j : Fin 3) :
    R.pentChart d B (pentRimLabel i j) = (B i).outer.getVert j.val := by
  have hj := j.isLt
  have hI : (5 + 3 * i.val + j.val - 5) / 3 = i.val := by omega
  have hJ : (5 + 3 * i.val + j.val - 5) % 3 = j.val := by omega
  have hNo : ¬ (5 + 3 * i.val + j.val < 5) := by omega
  simp only [pentChart, pentRimLabel, dite_eq_right hNo, hJ]
  have he : (⟨(5 + 3 * i.val + j.val - 5) / 3, by have := i.isLt; omega⟩ : Fin 5) = i :=
    Fin.ext hI
  rw [he]

theorem pentChart_rim_start (d : G.Dart) (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (i : Fin 5) : R.pentChart d B (pentRimLabel i 0) = (R.spoke (R.pentagonDart d i)).snd := by
  rw [R.pentChart_rim, show (0 : Fin 3).val = 0 by rfl, SimpleGraph.Walk.getVert_zero]

theorem pentChart_forward (d : G.Dart) (hLen : R.faceSize d = 5) (closed : Bool)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hB : ∀ i, closed = true ∨ i ≠ 0 → (B i).outer.length = 3)
    {u v : Fin 20} (h : pentagonRingForward closed u v = true) :
    G.Adj (R.pentChart d B u) (R.pentChart d B v) := by
  simp only [pentagonRingForward, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
  rcases h with ⟨hu, hv, hNext⟩ | ⟨hu, hv⟩ | ⟨hu, hv, hAct, hNext⟩
  · let i : Fin 5 := ⟨u.val, hu⟩
    have he₁ : pentInnerLabel i = u := Fin.ext rfl
    have hd : ∀ i : Fin 5, (i + 1).val = (i.val + 1) % 5 := by decide
    have he₂ : pentInnerLabel (i + 1) = v := Fin.ext ((hd i).trans hNext)
    rw [← he₁, ← he₂, R.pentChart_inner, R.pentChart_inner, R.pentagonDart_step d hLen i, R.faceStep_fst]
    exact (R.pentagonDart d i).adj
  · let i : Fin 5 := ⟨u.val, hu⟩
    have he₁ : pentInnerLabel i = u := Fin.ext rfl
    have he₂ : pentRimLabel i 0 = v := Fin.ext (by simpa [pentRimLabel, i] using hv.symm)
    rw [← he₁, ← he₂, R.pentChart_inner, R.pentChart_rim_start]
    simpa only [spoke, R.preservesTail] using (R.spoke (R.pentagonDart d i)).adj
  · have huLt := u.isLt
    let i : Fin 5 := ⟨(u.val - 5) / 3, by omega⟩
    let j : Fin 3 := ⟨(u.val - 5) % 3, Nat.mod_lt _ (by decide)⟩
    have hi : i.val = (u.val - 5) / 3 := rfl
    have hj : j.val = (u.val - 5) % 3 := rfl
    have he₁ : pentRimLabel i j = u := Fin.ext (by change 5 + 3 * i.val + j.val = _; omega)
    have hBLen : (B i).outer.length = 3 := by
      apply hB
      rcases hAct with h | h
      · exact Or.inl h
      · right
        intro hz
        have hI := congrArg Fin.val hz
        change i.val = 0 at hI
        omega
    have hjLt := j.isLt
    have hAdj := (B i).outer.adj_getVert_succ (i := j.val) (by omega)
    rw [← he₁, R.pentChart_rim]
    by_cases hSmall : j.val < 2
    · let jp : Fin 3 := ⟨j.val + 1, by omega⟩
      have hmod : (u.val - 4) % 15 = u.val - 4 := by
        apply Nat.mod_eq_of_lt
        omega
      have he₂ : pentRimLabel i jp = v := Fin.ext (by
        change 5 + 3 * i.val + (j.val + 1) = v.val
        omega)
      rw [← he₂, R.pentChart_rim]
      exact hAdj
    · have hJ : j.val + 1 = 3 := by omega
      have hI : ∀ i : Fin 5, (i + 1).val = (i.val + 1) % 5 := by decide
      have he₂ : pentRimLabel (i + 1) 0 = v := Fin.ext (by
        change 5 + 3 * (i + 1).val + 0 = v.val
        rw [hI]
        omega)
      rw [← he₂, R.pentChart_rim_start, R.pentagonDart_step d hLen]
      have hJ' : j.val + 1 = (B i).outer.length := hJ.trans hBLen.symm
      rw [hJ', SimpleGraph.Walk.getVert_length] at hAdj
      exact hAdj

theorem pentChart_adj (d : G.Dart) (hLen : R.faceSize d = 5) (closed : Bool)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hB : ∀ i, closed = true ∨ i ≠ 0 → (B i).outer.length = 3)
    (u v : Fin 20) (h : pentagonRingEdge closed u v = true) :
    G.Adj (R.pentChart d B u) (R.pentChart d B v) := by
  simp only [pentagonRingEdge, Bool.or_eq_true] at h
  rcases h with h | h
  · exact R.pentChart_forward d hLen closed B hB h
  · exact (R.pentChart_forward d hLen closed B hB h).symm

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

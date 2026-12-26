module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFourCollar
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceContact

/-!
# The four-hexagon collar on its eighteen actual labels

The two unused labels of the five-hexagon diagram are removed. The 7-
and 9-face contact checks do not require assigning those labels to
additional vertices of the ambient graph.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

def liveFourLabel (i : Fin 18) : Fin 20 :=
  if h : i.val < 6 then ⟨i.val, by omega⟩ else ⟨i.val + 2, by have := i.isLt; omega⟩

def compressFourLabel (t : Fin 20) : Fin 18 :=
  if h : t.val < 6 then ⟨t.val, by omega⟩ else ⟨t.val - 2, by have := t.isLt; omega⟩

theorem liveFourLabel_used (i : Fin 18) : FourHexUsed (liveFourLabel i) := by
  fin_cases i <;> decide

theorem liveFourLabel_injective : Function.Injective liveFourLabel := by
  have he : Function.LeftInverse compressFourLabel liveFourLabel := by
    intro i
    fin_cases i <;> decide
  exact he.injective

def liveFourEdge (u v : Fin 18) : Bool :=
  pentagonRingEdge false (liveFourLabel u) (liveFourLabel v)

def LiveFourSites (t : Fin 18) : Prop := 10 ≤ t.val ∧ t.val ≤ 14

theorem liveFourLabel_site (t : Fin 18) (h : FourHexSites (liveFourLabel t)) : LiveFourSites t := by
  fin_cases t <;> norm_num [FourHexSites, liveFourLabel] at h <;> norm_num [LiveFourSites]

private theorem from_five_live_row (i : Fin 5) (j : Fin 3) :
    ClosesDyadic liveFourEdge 5 ⟨14 - i.val, by omega⟩ (j.val + 1)
      ((fourHexContactPath i j).map compressFourLabel) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem from_six_live_row (i : Fin 5) (j : Fin 3) :
    ClosesDyadic liveFourEdge 6 ⟨14 - i.val, by omega⟩ (j.val + 1)
      ((fourHexMirroredPath i j).map compressFourLabel) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem live_four_table {start : Fin 18} (paths : Fin 5 → Fin 3 → List (Fin 20))
    (hpaths : ∀ i : Fin 5, ∀ j : Fin 3,
      ClosesDyadic liveFourEdge start ⟨14 - i.val, by omega⟩ (j.val + 1)
        ((paths i j).map compressFourLabel)) :
    HasContactTable liveFourEdge start LiveFourSites := by
  rintro t ⟨htlo, hthi⟩ k hk₀ hk₃
  let i : Fin 5 := ⟨14 - t.val, by omega⟩
  let j : Fin 3 := ⟨k - 1, by omega⟩
  have hit : (⟨14 - i.val, by omega⟩ : Fin 18) = t := Fin.ext (by dsimp [i]; omega)
  have hjk : j.val + 1 = k := by dsimp [j]; omega
  exact ⟨(paths i j).map compressFourLabel, by simpa only [hit, hjk] using hpaths i j⟩

private theorem live_four_terminal_row (i : Fin 2) :
    ClosesDyadic liveFourEdge 5 6 (4 + 2 * i.val)
      ((soleLongNeighborPaths i).map compressFourLabel) := by
  fin_cases i <;> decide

theorem four_hex_short_neighbor_on_used_labels {V : Type*} {G : SimpleGraph V}
    (f : Fin 20 → V)
    (hInj : ∀ {u v : Fin 20}, FourHexUsed u → FourHexUsed v → f u = f v → u = v)
    (hEdge : ∀ u v, pentagonRingEdge false u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f 8) (f 5)) (hp : p.IsPath)
    (hSites : ∀ k, 0 < k → k < p.length → ∀ t, FourHexUsed t →
      p.getVert k = f t → FourHexSites t)
    (i : Fin 2) (hLen : p.length = 4 + 2 * i.val) : HasShortDyadicCycle G := by
  let g := f ∘ liveFourLabel
  have hg : Function.Injective g := fun i j h =>
    liveFourLabel_injective (hInj (liveFourLabel_used i) (liveFourLabel_used j) h)
  have he : ∀ u v, liveFourEdge u v = true → G.Adj (g u) (g v) := by
    intro u v h
    exact hEdge _ _ h
  have hA : HasAllowedContacts g p LiveFourSites := by
    intro k hk hi t ht
    exact liveFourLabel_site t (hSites _ hk hi _ (liveFourLabel_used t) ht)
  have hRev : HasAllowedContacts g p.reverse LiveFourSites := by
    intro k hk hi t ht
    have hki : k < p.length := by simpa only [SimpleGraph.Walk.length_reverse] using hi
    rw [SimpleGraph.Walk.getVert_reverse] at ht
    exact hA _ (by omega) (by omega) _ ht
  have hTab5 := live_four_table fourHexContactPath from_five_live_row
  have hTab6 := live_four_table fourHexMirroredPath from_six_live_row
  have hmax : p.length ≤ 7 := by have := i.isLt; omega
  by_contra hNo
  have hn : ¬ ∃ k, 0 < k ∧ k < p.length ∧ p.getVert k ∈ Set.range g := fun h =>
    hNo (two_sided_contact_forces_dyadic (s := 6) (t := 5) g hg he p hp hmax hTab6 hTab5 hA hRev h)
  have hnRev : ∀ k, 0 < k → k < p.reverse.length → p.reverse.getVert k ∉ Set.range g := by
    intro k hk hK hCt
    apply hn
    rw [SimpleGraph.Walk.getVert_reverse] at hCt
    have hKl : k < p.length := by simpa only [SimpleGraph.Walk.length_reverse] using hK
    exact ⟨p.length - k, by omega, by omega, hCt⟩
  have hpLen : p.reverse.length = 4 + 2 * i.val := by rw [SimpleGraph.Walk.length_reverse, hLen]
  have hEnd : g 6 = p.reverse.getVert p.reverse.length := (SimpleGraph.Walk.getVert_length _).symm
  have hCt : HasShortDyadicCycle G := first_contact_forces_dyadic (s := 5) (t := 6) g hg he p.reverse hp.reverse
    p.reverse.length le_rfl hEnd hnRev (by rw [hpLen]; exact live_four_terminal_row i)
  exact hNo hCt

end TruthMines.Results.TriangleFreeToroidalDyadicCycles

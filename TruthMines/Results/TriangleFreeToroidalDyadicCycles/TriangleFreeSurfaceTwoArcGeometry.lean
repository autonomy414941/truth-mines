module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCollarOverlaps
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceTwoArcMatch

/-!
# Nonconsecutive hexagon overlaps in an actual collar

A two-arc test is read directly from the pentagon chart at a selected
base edge. The exterior adjacency and the proper contact hypotheses
used by the test follow from the real facial orbits.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def ringArcLabel (i : Fin 5) (k : Fin 4) : Fin 20 :=
  if h : k.val < 3 then pentRimLabel i ⟨k.val, h⟩ else pentRimLabel (i + 1) 0

theorem ringArcLabel_image (d : G.Dart) (hLen : R.faceSize d = 5)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (i : Fin 5) (hB : (B i).outer.length = 3) (k : Fin 4) :
    R.pentChart d B (ringArcLabel i k) = (B i).outer.getVert k.val := by
  unfold ringArcLabel
  split
  · exact R.pentChart_rim d B i _
  · have hk : k.val = 3 := by have := k.isLt; omega
    rw [R.pentChart_rim_start, R.pentagonDart_step d hLen]
    calc
      _ = (B i).outer.getVert (B i).outer.length := (SimpleGraph.Walk.getVert_length _).symm
      _ = (B i).outer.getVert k.val := congrArg ((B i).outer.getVert) (hB.trans hk.symm)

def twoHexLabel (i : Fin 5) : Fin 14 → Fin 20 :=
  ![pentInnerLabel i, pentInnerLabel (i + 1), pentInnerLabel (i + 2),
    pentInnerLabel (i + 3), pentInnerLabel (i + 4),
    ringArcLabel i 0, ringArcLabel i 3, ringArcLabel (i + 2) 0, ringArcLabel (i + 2) 3,
    pentRimLabel (i + 4) 0, ringArcLabel i 1, ringArcLabel i 2,
    ringArcLabel (i + 2) 1, ringArcLabel (i + 2) 2]

private theorem twoHexLabel_left : ∀ i k, twoHexLabel i (firstHexArc k) = ringArcLabel i k := by decide
private theorem twoHexLabel_right : ∀ i k, twoHexLabel i (secondHexArc k) = ringArcLabel (i + 2) k := by decide
private theorem twoHexLabel_center : ∀ i k, twoHexLabel i (twoHexCenterLabel k) =
    pentInnerLabel (i + k) := by decide
private theorem twoHexLabel_edge :
    ∀ (closed : Bool) (i : Fin 5), closed = true ∨ i ≠ 0 → closed = true ∨ i + 2 ≠ 0 →
    ∀ a b, twoHexArcEdge a b = true → pentagonRingEdge closed (twoHexLabel i a) (twoHexLabel i b) = true := by
  decide

theorem actual_hex_pair_has_only_extreme_contacts (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) (hCube : R.IsCubicFace d)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (closed : Bool) (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hB : ∀ i, closed = true ∨ i ≠ 0 → (B i).outer.length = 3)
    (i : Fin 5) (hi : closed = true ∨ i ≠ 0) (hj : closed = true ∨ i + 2 ≠ 0)
    (a b : Fin 4) (h : (B i).outer.getVert a.val = (B (i + 2)).outer.getVert b.val) :
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) := by
  let f := R.pentChart d B ∘ twoHexLabel i
  let A := R.cleanPentagonArms hR d hLen hCube
  have li := hB i hi
  have lj := hB (i + 2) hj
  have hL (a : Fin 4) : f (firstHexArc a) = (B i).outer.getVert a.val := by
    change R.pentChart d B (twoHexLabel i (firstHexArc a)) = _
    rw [twoHexLabel_left, R.ringArcLabel_image d hLen B i li]
  have hR' (b : Fin 4) : f (secondHexArc b) = (B (i + 2)).outer.getVert b.val := by
    change R.pentChart d B (twoHexLabel i (secondHexArc b)) = _
    rw [twoHexLabel_right, R.ringArcLabel_image d hLen B (i + 2) lj]
  have hC (c : Fin 5) : f (twoHexCenterLabel c) = (R.pentagonDart d (i + c)).fst := by
    change R.pentChart d B (twoHexLabel i (twoHexCenterLabel c)) = _
    rw [twoHexLabel_center, R.pentChart_inner]
  have hLi (a : Fin 4) : a.val ≤ (B i).outer.length := by rw [li]; have := a.isLt; omega
  have hLj (b : Fin 4) : b.val ≤ (B (i + 2)).outer.length := by rw [lj]; have := b.isLt; omega
  have D : TwoHexCollisionData G f := by
    constructor
    · intro a b hAct
      exact R.pentChart_adj d hLen closed B hB _ _ (twoHexLabel_edge closed i hi hj a b hAct)
    · intro a b h
      change f (twoHexCenterLabel a) = f (twoHexCenterLabel b) at h
      rw [hC, hC] at h
      exact add_left_cancel (A.center_injective h)
    · intro a b h
      change f (firstHexArc a) = f (firstHexArc b) at h
      rw [hL, hL] at h
      exact Fin.ext ((B i).isPath.getVert_injOn (hLi a) (hLi b) h)
    · intro a b h
      change f (secondHexArc a) = f (secondHexArc b) at h
      rw [hR', hR'] at h
      exact Fin.ext ((B (i + 2)).isPath.getVert_injOn (hLj a) (hLj b) h)
    · intro a b h
      rw [hC, hL] at h
      exact R.pentagon_outer_avoids_centers hR d hLen B i (i + a)
        (h.symm ▸ (B i).outer.getVert_mem_support b.val)
    · intro a b h
      rw [hC, hR'] at h
      exact R.pentagon_outer_avoids_centers hR d hLen B (i + 2) (i + a)
        (h.symm ▸ (B (i + 2)).outer.getVert_mem_support b.val)
    · intro a b h
      rw [hL, hR'] at h
      have hv := R.pentagon_outer_skip_endpoints hR d hLen hCube hNo3 hNo4 B i
      constructor
      · by_contra hn
        have ha : a.val = (B i).outer.length := by have := a.isLt; omega
        rw [ha, SimpleGraph.Walk.getVert_length] at h
        have hStep := congrArg (fun g : G.Dart => (R.spoke g).snd) (R.pentagonDart_step d hLen i)
        exact hv.1 ((h.symm.trans hStep.symm) ▸ (B (i + 2)).outer.getVert_mem_support b.val)
      · by_contra hn
        have hb : b.val = 0 := by omega
        rw [hb, SimpleGraph.Walk.getVert_zero] at h
        exact hv.2 (h ▸ (B i).outer.getVert_mem_support a.val)
    · intro a b c e hNe h₁ h₂
      rw [hL, hR'] at h₁ h₂
      have hMi : 3 ≤ R.faceSize (R.pentagonDart d i).symm := by
        have hi := (B i).length_eq
        omega
      have hMj : 3 ≤ R.faceSize (R.pentagonDart d (i + 2)).symm := by
        have hj := (B (i + 2)).length_eq
        omega
      obtain ⟨hLeft, hRight, hEnd⟩ := R.pentagon_outer_two_contacts hR d hLen B
        ((by decide : ∀ i : Fin 5, i ≠ i + 2) i) hMi hMj (hLi a) (hLj b) (hLi c) (hLj e)
        (fun h => hNe (Fin.ext h)) h₁ h₂
      refine ⟨hLeft, hRight, ?_⟩
      intro p q h
      rw [hL, hR'] at h
      rcases hEnd p.val q.val (hLi p) (hLj q) h with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact Or.inl ⟨Fin.ext hp, Fin.ext hq⟩
      · exact Or.inr ⟨Fin.ext hp, Fin.ext hq⟩
  exact D.only_extreme_single_contacts hNo8 (by simpa only [hL, hR'] using h)

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

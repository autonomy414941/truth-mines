module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceTwoArcGeometry
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFourContactGeometry

/-!
# Injective five- and four-hexagon collars

A third neighboring hexagon rules out each remaining extreme contact of
two arcs. With only four hexagons one possible arc is absent; the two
residual contacts are excluded by the corresponding full-collar octagons.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

private theorem ringArcLabel_spoke :
    ∀ i, ringArcLabel i 3 = ringArcLabel (i + 1) 0 := by decide

private theorem collar_label_cover :
    ∀ (closed : Bool) (u : Fin 20), closed = true ∨ FourHexUsed u →
      (∃ i, pentInnerLabel i = u) ∨
      ∃ (i : Fin 5) (k : Fin 4), (closed = true ∨ i ≠ 0) ∧ ringArcLabel i k = u := by
  decide

private theorem collar_relative_slots :
    ∀ i j : Fin 5, i = j ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide

private theorem ring_exterior_end (d : G.Dart) (hLen : R.faceSize d = 5)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (i : Fin 5) (hi : (B i).outer.length = 3) :
    (B i).outer.getVert 3 = (R.spoke (R.pentagonDart d (i + 1))).snd := by
  calc
    _ = (B i).outer.getVert (B i).outer.length := congrArg ((B i).outer.getVert) hi.symm
    _ = _ := by rw [SimpleGraph.Walk.getVert_length, R.pentagonDart_step d hLen]

theorem collar_skip_matches (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) (hC : R.IsCubicFace d)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (closed : Bool) (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hB : ∀ i, closed = true ∨ i ≠ 0 → (B i).outer.length = 3)
    (i : Fin 5) (hi : closed = true ∨ i ≠ 0) (hj : closed = true ∨ i + 2 ≠ 0)
    (a b : Fin 4) (h : (B i).outer.getVert a.val = (B (i + 2)).outer.getVert b.val) :
    closed = false ∧ ((ringArcLabel i a = 8 ∧ ringArcLabel (i + 2) b = 15) ∨
      (ringArcLabel i a = 13 ∧ ringArcLabel (i + 2) b = 5)) := by
  rcases R.actual_hex_pair_has_only_extreme_contacts hR d hLen hC hNo3 hNo4 hNo8 closed B hB i hi hj a b h with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hA : a = 0 := Fin.ext ha
    have hB₁ : b = 1 := Fin.ext hb
    have hPlus : (i + 4) + 1 = i := by rw [add_assoc, show (4 : Fin 5) + 1 = 0 by decide, add_zero]
    have hs : (i + 2) + 2 = i + 4 := by rw [add_assoc]; rfl
    have hAbsent : ¬ (closed = true ∨ i + 4 ≠ 0) := by
      intro hExist
      have h₀ := R.ring_exterior_end d hLen B (i + 4) (hB _ hExist)
      rw [hPlus] at h₀
      have hMatch : (B (i + 2)).outer.getVert 1 = (B (i + 4)).outer.getVert 3 := by
        rw [ha, hb, SimpleGraph.Walk.getVert_zero] at h
        exact h.symm.trans h₀.symm
      have hExist' : closed = true ∨ (i + 2) + 2 ≠ 0 := by rwa [hs]
      have hMatch' : (B (i + 2)).outer.getVert (1 : Fin 4).val =
          (B ((i + 2) + 2)).outer.getVert (3 : Fin 4).val := by rwa [hs]
      have hn := R.actual_hex_pair_has_only_extreme_contacts hR d hLen hC hNo3 hNo4 hNo8
        closed B hB (i + 2) hj hExist' 1 3 hMatch'
      norm_num at hn
    have hClosed : closed = false := by cases closed <;> simp_all
    have hMissing : i + 4 = 0 := by by_contra hn; exact hAbsent (Or.inr hn)
    have hI : i = 1 := (by decide : ∀ i : Fin 5, i + 4 = 0 → i = 1) i hMissing
    exact ⟨hClosed, Or.inl (by rw [hI, hA, hB₁]; decide)⟩
  · have hA : a = 2 := Fin.ext ha
    have hB₁ : b = 3 := Fin.ext hb
    have hPlus : (i + 2) + 1 = i + 3 := by rw [add_assoc]; rfl
    have hs : (i + 3) + 2 = i := by rw [add_assoc, show (3 : Fin 5) + 2 = 0 by decide, add_zero]
    have hAbsent : ¬ (closed = true ∨ i + 3 ≠ 0) := by
      intro hExist
      have h₀ := R.ring_exterior_end d hLen B (i + 2) (hB _ hj)
      rw [hPlus] at h₀
      have hMatch : (B (i + 3)).outer.getVert 0 = (B i).outer.getVert 2 := by
        rw [ha, hb, h₀] at h
        simpa only [SimpleGraph.Walk.getVert_zero] using h.symm
      have hExist' : closed = true ∨ (i + 3) + 2 ≠ 0 := by rwa [hs]
      have hMatch' : (B (i + 3)).outer.getVert (0 : Fin 4).val =
          (B ((i + 3) + 2)).outer.getVert (2 : Fin 4).val := by rwa [hs]
      have hn := R.actual_hex_pair_has_only_extreme_contacts hR d hLen hC hNo3 hNo4 hNo8
        closed B hB (i + 3) hExist hExist' 0 2 hMatch'
      norm_num at hn
    have hClosed : closed = false := by cases closed <;> simp_all
    have hMissing : i + 3 = 0 := by by_contra hn; exact hAbsent (Or.inr hn)
    have hI : i = 2 := (by decide : ∀ i : Fin 5, i + 3 = 0 → i = 2) i hMissing
    exact ⟨hClosed, Or.inr (by rw [hI, hA, hB₁]; decide)⟩

theorem collar_consecutive_matches (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i)) (i : Fin 5)
    (hi : (B i).outer.length = 3) (hj : (B (i + 1)).outer.length = 3)
    (a b : Fin 4) (h : (B i).outer.getVert a.val = (B (i + 1)).outer.getVert b.val) :
    ringArcLabel i a = ringArcLabel (i + 1) b := by
  have ha := (B i).outer.getVert_mem_support a.val
  have hb := (B (i + 1)).outer.getVert_mem_support b.val
  have eA := R.pentagon_outer_adjacent_meet hR d hLen B i ha (h.symm ▸ hb)
  have eB := h.symm.trans eA
  have ha' : a.val ∈ {k | k ≤ (B i).outer.length} := by change a.val ≤ _; rw [hi]; have := a.isLt; omega
  have hb' : b.val ∈ {k | k ≤ (B (i + 1)).outer.length} := by change b.val ≤ _; rw [hj]; have := b.isLt; omega
  have h3 : 3 ∈ {k | k ≤ (B i).outer.length} := by change 3 ≤ _; omega
  have h0 : 0 ∈ {k | k ≤ (B (i + 1)).outer.length} := Nat.zero_le _
  have hA := (B i).isPath.getVert_injOn ha' h3 (eA.trans (R.ring_exterior_end d hLen B i hi).symm)
  have hB := (B (i + 1)).isPath.getVert_injOn hb' h0
    (eB.trans (SimpleGraph.Walk.getVert_zero _).symm)
  rw [show a = 3 from Fin.ext hA, show b = 0 from Fin.ext hB, ringArcLabel_spoke]

def CollarMatch (closed : Bool) (u v : Fin 20) : Prop :=
  u = v ∨ closed = false ∧ ((u = 5 ∧ v = 13) ∨ (u = 13 ∧ v = 5) ∨
    (u = 8 ∧ v = 15) ∨ (u = 15 ∧ v = 8))

theorem CollarMatch.symm {closed : Bool} {u v : Fin 20} (h : CollarMatch closed u v) :
    CollarMatch closed v u := by
  unfold CollarMatch at *
  aesop

theorem actual_collar_matches (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) (hC : R.IsCubicFace d)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (closed : Bool) (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hB : ∀ i, closed = true ∨ i ≠ 0 → (B i).outer.length = 3)
    {u v : Fin 20} (hu : closed = true ∨ FourHexUsed u) (hv : closed = true ∨ FourHexUsed v)
    (h : R.pentChart d B u = R.pentChart d B v) : CollarMatch closed u v := by
  let A := R.cleanPentagonArms hR d hLen hC
  rcases collar_label_cover closed u hu with ⟨i, rfl⟩ | ⟨i, a, hi, rfl⟩ <;>
    rcases collar_label_cover closed v hv with ⟨j, rfl⟩ | ⟨j, b, hj, rfl⟩
  · rw [R.pentChart_inner, R.pentChart_inner] at h
    exact Or.inl (congrArg pentInnerLabel (A.center_injective h))
  · rw [R.pentChart_inner, R.ringArcLabel_image d hLen B j (hB j hj)] at h
    exact False.elim (R.pentagon_outer_avoids_centers hR d hLen B j i
      (h.symm ▸ (B j).outer.getVert_mem_support b.val))
  · rw [R.ringArcLabel_image d hLen B i (hB i hi), R.pentChart_inner] at h
    exact False.elim (R.pentagon_outer_avoids_centers hR d hLen B i j
      (h ▸ (B i).outer.getVert_mem_support a.val))
  · rw [R.ringArcLabel_image d hLen B i (hB i hi), R.ringArcLabel_image d hLen B j (hB j hj)] at h
    rcases collar_relative_slots i j with rfl | rfl | rfl | rfl | rfl
    · have ha : a.val ∈ {k | k ≤ (B i).outer.length} := by change a.val ≤ _; rw [hB i hi]; have := a.isLt; omega
      have hb : b.val ∈ {k | k ≤ (B i).outer.length} := by change b.val ≤ _; rw [hB i hi]; have := b.isLt; omega
      exact Or.inl (congrArg (ringArcLabel i) (Fin.ext ((B i).isPath.getVert_injOn ha hb h)))
    · exact Or.inl (R.collar_consecutive_matches hR d hLen B i (hB i hi) (hB (i + 1) hj) a b h)
    · exact Or.inl (R.collar_consecutive_matches hR d hLen B j (hB j hj) (hB (j + 1) hi) b a h.symm).symm
    · obtain ⟨hc, hr | hr⟩ := R.collar_skip_matches hR d hLen hC hNo3 hNo4 hNo8 closed B hB i hi hj a b h
      · exact Or.inr ⟨hc, Or.inr (Or.inr (Or.inl hr))⟩
      · exact Or.inr ⟨hc, Or.inr (Or.inl hr)⟩
    · obtain ⟨hc, hr | hr⟩ := R.collar_skip_matches hR d hLen hC hNo3 hNo4 hNo8 closed B hB j hj hi b a h.symm
      · exact (show CollarMatch closed (ringArcLabel j b) (ringArcLabel (j + 2) a)
          from Or.inr ⟨hc, Or.inr (Or.inr (Or.inl hr))⟩).symm
      · exact (show CollarMatch closed (ringArcLabel j b) (ringArcLabel (j + 2) a)
          from Or.inr ⟨hc, Or.inr (Or.inl hr)⟩).symm

theorem actual_five_hex_collar_injective (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) (hC : R.IsCubicFace d)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hB : ∀ i, (B i).outer.length = 3) : Function.Injective (R.pentChart d B) := by
  intro u v h
  have hm := R.actual_collar_matches hR d hLen hC hNo3 hNo4 hNo8 true B
    (fun i _ => hB i) (Or.inl rfl) (Or.inl rfl) h
  simpa [CollarMatch] using hm

theorem actual_four_hex_collar_residual (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) (hC : R.IsCubicFace d)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hB : ∀ i ≠ 0, (B i).outer.length = 3) : FourHexResidualOnly (R.pentChart d B) := by
  intro u v hu hv h
  have hm := R.actual_collar_matches hR d hLen hC hNo3 hNo4 hNo8 false B
    (fun i hi => hB i (hi.resolve_left (by decide))) (Or.inr hu) (Or.inr hv) h
  simpa [CollarMatch] using hm

theorem sole_septagon_or_nonagon_neighbor_has_dyadic [Fintype V] [DecidableRel G.Adj]
    (hR : R.IsPolyhedral) (d : G.Dart)
    (hLen : R.faceSize d = 5) (hC : R.IsCubicFace d)
    (hNo3 : ¬ HasCycleLength G 3) (hMin : ∀ v, 3 ≤ G.degree v)
    (hHex : ∀ j ≠ 0, R.faceSize (R.pentagonDart d j).symm = 6) (i : Fin 2)
    (hOther : R.faceSize d.symm = 7 + 2 * i.val) : HasShortDyadicCycle G := by
  by_cases h₄ : HasCycleLength G 4
  · exact Or.inl h₄
  by_cases h₈ : HasCycleLength G 8
  · exact Or.inr (Or.inl h₈)
  let B := R.spokedFamily hR d hLen hC (fun j => R.faceSize_at_least_three _ hMin)
  have hB (j : Fin 5) (hj : j ≠ 0) : (B j).outer.length = 3 := by rw [(B j).length_eq, hHex j hj]
  exact R.clean_pentagon_with_four_hexagons_and_short_neighbor hR d hLen B hHex
    (R.actual_four_hex_collar_residual hR d hLen hC hNo3 h₄ h₈ B hB) i hOther

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

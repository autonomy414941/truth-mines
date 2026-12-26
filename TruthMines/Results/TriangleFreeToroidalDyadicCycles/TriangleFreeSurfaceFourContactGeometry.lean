module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCollarChart
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFourLive

/-!
# Actual contact sites of a sole nonhexagonal pentagon neighbor

The exterior walk of the sole nonhexagonal neighbor cannot meet the
pentagon or the other vertices of its immediately adjoining hexagons.
Only the five used labels of the two remote hexagons can be contacts.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

private theorem spoked_meet_next {d e : G.Dart} (hR : R.IsPolyhedral)
    (hNext : R.faceStep d = e) (A : SpokedBoundary R d) (B : SpokedBoundary R e)
    (hDiff : ¬ R.faceStep.SameCycle d.symm e.symm) {v : V}
    (hA : v ∈ A.outer.support) (hB : v ∈ B.outer.support) :
    v = (R.spoke e).snd := by
  subst e
  exact R.spoked_boundaries_meet_at_shared_spoke hR d A B hDiff hA hB

private theorem interior_index_not_endpoints {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (k : ℕ) (hk : 0 < k) (hk' : k < p.length) :
    p.getVert k ≠ u ∧ p.getVert k ≠ v := by
  constructor
  · intro h
    have he : p.getVert k = p.getVert 0 := h.trans p.getVert_zero.symm
    have h0 := hp.getVert_injOn hk'.le (Nat.zero_le _) he
    omega
  · intro h
    have he : p.getVert k = p.getVert p.length := h.trans p.getVert_length.symm
    have hEnd : p.length ∈ {i | i ≤ p.length} := Nat.le_refl _
    have hL := hp.getVert_injOn hk'.le hEnd he
    omega

theorem four_collar_exterior_site (hR : R.IsPolyhedral) (d : G.Dart) (hLen : R.faceSize d = 5)
    (B : ∀ i : Fin 5, SpokedBoundary R (R.pentagonDart d i))
    (hLong : R.faceSize (R.pentagonDart d 0).symm ≠ 6)
    (hHex : ∀ i ≠ 0, R.faceSize (R.pentagonDart d i).symm = 6)
    (k : ℕ) (hk₀ : 0 < k) (hk : k < (B 0).outer.length)
    (t : Fin 20) (hU : FourHexUsed t) (hCt : (B 0).outer.getVert k = R.pentChart d B t) :
    FourHexSites t := by
  let e := R.pentagonDart d
  let f := R.pentChart d B
  let v := (B 0).outer.getVert k
  have ht : v = f t := hCt
  have hv := (B 0).outer.getVert_mem_support k
  have hV := (B 0).mem_face hv
  have hends := interior_index_not_endpoints (B 0).outer (B 0).isPath k hk₀ hk
  have he0 : e 0 = d := rfl
  have hStep0 : R.faceStep (e 0) = e 1 := (R.pentagonDart_step d hLen 0).symm
  have hStep1 : R.faceStep (e 1) = e 2 := (R.pentagonDart_step d hLen 1).symm
  have hStep4 : R.faceStep (e 4) = e 0 := (R.pentagonDart_step d hLen 4).symm
  have hDiff1 : ¬ R.faceStep.SameCycle (e 0).symm (e 1).symm := by
    intro h
    exact hLong ((R.faceSize_sameCycle h).trans (hHex 1 (by decide)))
  have hDiff4 : ¬ R.faceStep.SameCycle (e 4).symm (e 0).symm := by
    intro h
    exact hLong ((R.faceSize_sameCycle h).symm.trans (hHex 4 (by decide)))
  by_cases hInner : t.val < 5
  · let i : Fin 5 := ⟨t.val, hInner⟩
    have hTi : pentInnerLabel i = t := Fin.ext rfl
    have hve : (e i).fst = v := by
      rw [ht, ← hTi]
      exact (R.pentChart_inner d B i).symm
    have hMem : R.faceHasVertex (e 0) v := by
      rw [he0]
      exact ⟨e i, R.faceDart_sameCycle i.val d, hve⟩
    have hE0 : 3 ≤ R.faceSize (e 0) := by rw [he0, hLen]; decide
    have hM := R.face_meet_only_at_spoke (e 0) hR (R.face_step_other_side_distinct hR _ hE0)
      (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _) hMem hV
    rcases hM with h | h
    · exact False.elim ((B 0).avoids_first (h ▸ hv))
    · exact False.elim ((B 0).avoids_second (h ▸ hv))
  by_cases hFive : t.val = 5
  · have hT : pentRimLabel 0 0 = t := Fin.ext hFive.symm
    rw [← hT] at ht
    exact False.elim (hends.1 (ht.trans (R.pentChart_rim_start d B 0)))
  by_cases hBlock : 8 ≤ t.val ∧ t.val ≤ 11
  · have hB1 : v ∈ (B 1).outer.support := by
      by_cases hK : t.val < 11
      · let j : Fin 3 := ⟨t.val - 8, by omega⟩
        have he : pentRimLabel 1 j = t := Fin.ext (by change 8 + (t.val - 8) = t.val; omega)
        rw [← he] at ht
        have htv := ht.trans (R.pentChart_rim d B 1 j)
        exact htv.symm ▸ (B 1).outer.getVert_mem_support j.val
      · have he : pentRimLabel 2 0 = t := Fin.ext (by change 11 = t.val; omega)
        rw [← he] at ht
        have htv := ht.trans (R.pentChart_rim_start d B 2)
        have hs : (R.spoke (e 2)).snd = (R.spoke (R.faceStep (e 1))).snd :=
          congrArg (fun f : G.Dart => (R.spoke f).snd) hStep1.symm
        exact (htv.trans hs).symm ▸ (B 1).outer.end_mem_support
    have he := R.spoked_meet_next hR hStep0 (B 0) (B 1) hDiff1 hv hB1
    exact False.elim (hends.2 (he.trans (congrArg (fun f : G.Dart => (R.spoke f).snd) hStep0.symm)))
  by_cases hBlock' : 17 ≤ t.val
  · have htLt := t.isLt
    let j : Fin 3 := ⟨t.val - 17, by omega⟩
    have he : pentRimLabel 4 j = t := Fin.ext (by change 17 + (t.val - 17) = t.val; omega)
    rw [← he] at ht
    have htv := ht.trans (R.pentChart_rim d B 4 j)
    have hB4 : v ∈ (B 4).outer.support := htv.symm ▸ (B 4).outer.getVert_mem_support j.val
    exact False.elim (hends.1 (R.spoked_meet_next hR hStep4 (B 4) (B 0) hDiff4 hB4 hv))
  have h6 : t.val ≠ 6 := fun h => hU.1 (Fin.ext h)
  have h7 : t.val ≠ 7 := fun h => hU.2 (Fin.ext h)
  change 12 ≤ t.val ∧ t.val ≤ 16
  omega


/-- The remaining hypothesis isolates precisely the collar overlap classification:
no other geometric conditions are assumed about the actual seven- or nine-face. -/
theorem clean_pentagon_with_four_hexagons_and_short_neighbor (hR : R.IsPolyhedral)
    (d : G.Dart) (hLen : R.faceSize d = 5)
    (B : ∀ k : Fin 5, SpokedBoundary R (R.pentagonDart d k))
    (hHex : ∀ j ≠ 0, R.faceSize (R.pentagonDart d j).symm = 6)
    (hOnly : FourHexResidualOnly (R.pentChart d B)) (i : Fin 2)
    (hOther : R.faceSize d.symm = 7 + 2 * i.val) : HasShortDyadicCycle G := by
  classical
  by_cases h₈ : HasCycleLength G 8
  · exact Or.inr (Or.inl h₈)
  let f := R.pentChart d B
  have hEdges : ∀ u v, pentagonRingEdge false u v = true → G.Adj (f u) (f v) := by
    apply R.pentChart_adj d hLen false B
    intro j hj
    rw [(B j).length_eq, hHex j (hj.resolve_left (by decide))]
  have hFive : (R.spoke (R.pentagonDart d 0)).snd = f 5 := (R.pentChart_rim_start d B 0).symm
  have hEight : (R.spoke (R.faceStep (R.pentagonDart d 0))).snd = f 8 := by
    rw [← R.pentagonDart_step d hLen 0]
    exact (R.pentChart_rim_start d B 1).symm
  let p := ((B 0).outer.reverse).copy hEight hFive
  have hLenP : p.length = 4 + 2 * i.val := by
    simp only [p, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse, (B 0).length_eq]
    change R.faceSize d.symm - 3 = _
    omega
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa only [p, SimpleGraph.Walk.support_copy] using (B 0).isPath.reverse.support_nodup)
  refine four_hex_short_neighbor_on_used_labels f (four_hex_used_labels_injective f hOnly hEdges h₈)
    hEdges p hp ?_ i hLenP
  intro k hk hkp t hUse hEq
  have hRev : p.length = (B 0).outer.length := by simp [p]
  have hOther' : R.faceSize (R.pentagonDart d 0).symm ≠ 6 := by
    change R.faceSize d.symm ≠ 6
    omega
  have hEq' : (B 0).outer.getVert ((B 0).outer.length - k) = f t := by
    simpa only [p, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse] using hEq
  exact R.four_collar_exterior_site hR d hLen B hOther' hHex _ (by omega) (by omega) _ hUse hEq'

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

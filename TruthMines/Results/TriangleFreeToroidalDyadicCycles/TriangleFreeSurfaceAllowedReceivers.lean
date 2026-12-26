module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSemireceiver
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceRedistribution
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceElevenTransfer

/-!
# Admissible recipients of a clean pentagon's discharging

The size-seven, nine, eleven and twelve direct recipients cannot be
the sole large neighbor. A semitransfer at a cubic spoke endpoint
cannot be received by a face of size five, six, seven or nine.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (R : CyclicNeighbors G)

omit [Fintype V] [DecidableRel G.Adj] in
theorem cubic_face_sameCycle {d e : G.Dart} (h : R.faceStep.SameCycle d e) :
    R.IsCubicFace d ↔ R.IsCubicFace e :=
  ⟨fun hd x hx => hd x (h.trans hx), fun he x hx => he x (h.symm.trans hx)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem classCubic_iff_isCubicFace {d : G.Dart} {f : R.Face} (h : R.faceDartClass d = f) :
    R.ClassCubic f ↔ R.IsCubicFace d :=
  R.cubic_face_sameCycle (R.faceDartClass_eq_iff.1 ((R.repFaceDart_class f).trans h.symm))

theorem pentagon_opposite_hex_if_short (hR : R.IsPolyhedral) (d : G.Dart) (hD : R.faceSize d = 5)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4)
    (hNo8 : ¬ HasCycleLength G 8) (hShort : R.faceSize d.symm < 7) : R.faceSize d.symm = 6 := by
  have hl := R.faceSize_at_least_five hR d.symm hMin hNo3 hNo4
  by_contra hne
  have hLen : R.faceSize d.symm = 5 := by omega
  exact hNo8 (R.adjacent_pentagons_C8 hR d hD hLen)

theorem sole_long_dart_other_side_is_hex (hR : R.IsPolyhedral) (d : G.Dart) (hD : R.faceSize d = 5)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4)
    (hNo8 : ¬ HasCycleLength G 8) (hLarge : 7 ≤ R.faceSize d.symm)
    (hOnly : (R.faceLongDarts (R.faceDartClass d)).card = 1) {e : G.Dart}
    (hSame : R.faceStep.SameCycle d e) (hNe : e ≠ d) : R.faceSize e.symm = 6 := by
  classical
  have hd := (R.mem_faceLongDarts (R.faceDartClass d) d).2 ⟨rfl, hLarge⟩
  have hLenE := (R.faceSize_sameCycle hSame).symm.trans hD
  apply R.pentagon_opposite_hex_if_short hR e hLenE hMin hNo3 hNo4 hNo8
  by_contra! hLong
  have he := (R.mem_faceLongDarts (R.faceDartClass d) e).2
    ⟨R.faceDartClass_eq_iff.2 hSame.symm, hLong⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hOnly
  rw [hx, Finset.mem_singleton] at hd he
  exact hNe (he.trans hd.symm)

theorem sole_long_receiver_not_7_9_11_12 (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : R.faceSize d = 5) (hC : R.IsCubicFace d) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G)
    (hLarge : 7 ≤ R.faceSize d.symm) (hOnly : (R.faceLongDarts (R.faceDartClass d)).card = 1) :
    R.faceSize d.symm ≠ 7 ∧ R.faceSize d.symm ≠ 9 ∧ R.faceSize d.symm ≠ 11 ∧ R.faceSize d.symm ≠ 12 := by
  have hNo4 : ¬ HasCycleLength G 4 := fun h => hShort (Or.inl h)
  have hNo8 : ¬ HasCycleLength G 8 := fun h => hShort (Or.inr (Or.inl h))
  have hHex (e : G.Dart) (hSame : R.faceStep.SameCycle d e) (hNe : e ≠ d) :
      R.faceSize e.symm = 6 :=
    R.sole_long_dart_other_side_is_hex hR d hD hMin hNo3 hNo4 hNo8 hLarge hOnly hSame hNe
  have hiHex (i : Fin 5) (hi : i ≠ 0) : R.faceSize (R.pentagonDart d i).symm = 6 := by
    refine hHex _ (R.faceDart_sameCycle i.val d) ?_
    intro h
    have he := R.faceIndex_eq_of_vertex_eq hR d (i := i.val) (j := 0)
      (by rw [hD]; exact i.isLt) (by omega) (congrArg (fun x : G.Dart => x.fst) h)
    exact hi (Fin.ext he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact hShort (R.sole_septagon_or_nonagon_neighbor_has_dyadic hR d hD hC hNo3 hMin hiHex 0 h)
  · intro h
    exact hShort (R.sole_septagon_or_nonagon_neighbor_has_dyadic hR d hD hC hNo3 hMin hiHex 1 h)
  · intro h
    have ht := Function.isPeriodicPt_minimalPeriod (⇑R.next) d
    rw [hC d (Equiv.Perm.SameCycle.refl _ _)] at ht
    exact hShort (Or.inr (Or.inr (R.pentagon_eleven_unique_nonhex_neighbor_C16 hR d hD h ht hHex)))
  · intro h
    let B := R.spokedFamily hR d hD hC (fun j => R.faceSize_at_least_three _ hMin)
    let s := R.spoke (R.pentagonDart d 1)
    have hS : R.faceStep.SameCycle d.symm s.symm := (B 0).next_spoke_face
    have hS' : R.faceStep.SameCycle (R.pentagonDart d 1).symm s :=
      R.faceDart_sameCycle 1 (R.pentagonDart d 1).symm
    have hs : R.faceSize s = 6 := (R.faceSize_sameCycle hS').symm.trans (hiHex 1 (by decide))
    have hss : R.faceSize s.symm = 12 := (R.faceSize_sameCycle hS).symm.trans h
    exact hShort (Or.inr (Or.inr (R.adjacent_hexagon_dodecagon_C16 hR s hs hss)))

theorem no_large_neighbors_all_hex (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : R.faceSize d = 5) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G)
    (hEmpty : (R.faceLongDarts (R.faceDartClass d)).card = 0) :
    ∀ j : Fin 5, R.faceSize (R.pentagonDart d j).symm = 6 := by
  classical
  intro j
  let e := R.pentagonDart d j
  have hc := R.faceDart_sameCycle j.val d
  apply R.pentagon_opposite_hex_if_short hR e ((R.faceSize_sameCycle hc).symm.trans hD) hMin hNo3
    (fun h => hShort (Or.inl h)) (fun h => hShort (Or.inr (Or.inl h)))
  by_contra! hLong
  have hM := (R.mem_faceLongDarts (R.faceDartClass d) e).2 ⟨R.faceDartClass_eq_iff.2 hc.symm, hLong⟩
  rw [Finset.card_eq_zero.mp hEmpty] at hM
  exact Finset.notMem_empty _ hM

theorem short_faces_do_not_receive_semitransfer (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : R.faceSize d = 5) (hC : R.IsCubicFace d) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G)
    (hEmpty : (R.faceLongDarts (R.faceDartClass d)).card = 0)
    {f : R.Face} (hTo : R.semireceiver d = Sum.inr f) :
    R.classFaceLength f ≠ 5 ∧ R.classFaceLength f ≠ 6 ∧ R.classFaceLength f ≠ 7 ∧ R.classFaceLength f ≠ 9 := by
  have hB := R.no_large_neighbors_all_hex hR d hD hMin hNo3 hShort hEmpty
  have hDg : G.degree (R.spoke d).snd = 3 := by
    unfold semireceiver at hTo
    split at hTo <;> simp_all
  have hf : R.faceDartClass (R.next (R.spoke d).symm).symm = f := by
    simpa [semireceiver, hDg] using hTo
  have hs := R.classFaceLength_of_class hf
  have hNone (i : Fin 4) (h : R.classFaceLength f = semiNeighborFaceLengths i) : False :=
    hShort (R.clean_pentagon_short_semireceiver_has_dyadic hR d hD hC hMin hNo3 hB hDg i (hs.trans h))
  exact ⟨fun h => hNone 0 h, fun h => hNone 1 h, fun h => hNone 2 h, fun h => hNone 3 h⟩

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

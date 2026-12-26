module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceMixedNeutral

/-!
# The alternating four faces at a neutral noncubic vertex

The four darts are enumerated in cyclic order about the actual vertex.
Their opposite-side faces alternate 5, 6, 5, 6, and each radial neighbor
is cubic. No extra hypothesis about how these faces meet is introduced.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def fourDart (d : G.Dart) (i : Fin 4) : G.Dart := (R.next ^ i.val) d

def FourDartPeriod (R : CyclicNeighbors G) (d : G.Dart) : Prop :=
  Function.minimalPeriod (⇑R.next) d = 4

theorem fourDart_step {d : G.Dart} (h : R.FourDartPeriod d) (i : Fin 4) :
    R.next (R.fourDart d i) = R.fourDart d (i + 1) := by
  have hM := (by decide : ∀ i : Fin 4, (i + 1).val = (i.val + 1) % 4) i
  unfold fourDart
  rw [hM, perm_pow_apply_eq_iterate, perm_pow_apply_eq_iterate]
  have he : (⇑R.next)^[(i.val + 1) % Function.minimalPeriod (⇑R.next) d] d =
      (⇑R.next)^[i.val + 1] d := Function.iterate_mod_minimalPeriod_eq
  have hper : Function.minimalPeriod (⇑R.next) d = 4 := h
  simp only [hper] at he
  rw [he, Function.iterate_succ_apply']

theorem fourDart_injective {d : G.Dart} (h : R.FourDartPeriod d) :
    Function.Injective (R.fourDart d) := by
  intro i j hD
  unfold fourDart at hD
  rw [perm_pow_apply_eq_iterate, perm_pow_apply_eq_iterate] at hD
  have hi : i.val < Function.minimalPeriod (⇑R.next) d := h.symm ▸ i.isLt
  have hj : j.val < Function.minimalPeriod (⇑R.next) d := h.symm ▸ j.isLt
  exact Fin.ext (le_antisymm (Function.le_of_lt_minimalPeriod_of_iterate_eq hi hD)
    (Function.le_of_lt_minimalPeriod_of_iterate_eq hj hD.symm))

theorem fourDart_covers [Fintype V] [DecidableRel G.Adj] {d e : G.Dart}
    (h : R.FourDartPeriod d) (hTail : e.fst = d.fst) : ∃ i, R.fourDart d i = e := by
  let I := permOrbitEquiv R.next d
  obtain ⟨j, hj⟩ := I.surjective ⟨e, R.orbitOnTail d e hTail.symm⟩
  exact ⟨j.cast h, congrArg Subtype.val hj⟩

theorem fourDart_sameTail (d : G.Dart) (i : Fin 4) : (R.fourDart d i).fst = d.fst :=
  R.next_pow_preservesTail i.val d

def hubFace (d : G.Dart) (i : Fin 4) : R.Face := R.faceDartClass (R.fourDart d i).symm

def hubFaceSize : Fin 4 → ℕ := ![5, 6, 5, 6]

theorem hubFace_outgoing_class {d : G.Dart} (h : R.FourDartPeriod d) (i : Fin 4) :
    R.faceDartClass (R.fourDart d (i + 1)) = R.hubFace d i := by
  have hNext : R.faceStep (R.fourDart d i).symm = R.fourDart d (i + 1) := R.fourDart_step h i
  have he := R.faceDart_sameCycle 1 (R.fourDart d i).symm
  change R.faceStep.SameCycle (R.fourDart d i).symm (R.faceStep (R.fourDart d i).symm) at he
  rw [hNext] at he
  exact R.faceDartClass_eq_iff.2 he.symm

theorem hubFace_touches_next {d : G.Dart} (h : R.FourDartPeriod d) (i : Fin 4) :
    R.ClassTouches (R.hubFace d i) (R.hubFace d (i + 1)) :=
  ⟨R.fourDart d (i + 1), R.hubFace_outgoing_class h i, rfl⟩

theorem hubFace_has_center {d : G.Dart} (h : R.FourDartPeriod d) (i : Fin 4) :
    R.ClassHasVertex (R.hubFace d i) d.fst := by
  apply (R.classHasVertex_iff (R.hubFace_outgoing_class h i) d.fst).2
  exact ⟨_, Equiv.Perm.SameCycle.refl _ _, R.fourDart_sameTail d (i + 1)⟩

theorem hubFace_inj {d : G.Dart} (hR : R.IsPolyhedral) (h : R.FourDartPeriod d) :
    Function.Injective (R.hubFace d) := by
  intro i j he
  have hc := (R.hubFace_outgoing_class h i).trans (he.trans (R.hubFace_outgoing_class h j).symm)
  have hEQ := hR.1 _ _ (R.faceDartClass_eq_iff.1 hc)
    ((R.fourDart_sameTail d (i + 1)).trans (R.fourDart_sameTail d (j + 1)).symm)
  exact add_right_cancel (R.fourDart_injective h hEQ)

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Fintype R.Face]

theorem neutral_high_vertex_alternating_hub (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (hZero : ∀ a, R.finalCharge a = 0) {v : V} (hv : 4 ≤ G.degree v) :
    ∃ d : G.Dart, d.fst = v ∧ R.FourDartPeriod d ∧
      (∀ i, R.faceSize (R.fourDart d i).symm = hubFaceSize i) ∧
      (∀ i, G.degree (R.fourDart d i).snd = 3) := by
  classical
  obtain ⟨hDeg, hCard, _⟩ := R.neutral_high_vertex_data hR hMin hNo3 hNo hv (hZero (Sum.inl v))
  obtain ⟨p, q, hpq, hPair⟩ := Finset.card_eq_two.mp hCard
  have hpMem : p ∈ R.incomingDirty v := by rw [hPair]; simp
  have hqMem : q ∈ R.incomingDirty v := by rw [hPair]; simp
  have hp := R.incomingDirty_spec hpMem
  have hq := R.incomingDirty_spec hqMem
  have hDirty := ((R.mem_incomingDirty v p).1 hpMem).1
  let x := R.vertexCorner p v
  let d := R.next.symm x
  have hx : R.faceDartClass x = p ∧ x.fst = v := R.vertexCorner_spec hp.2.1
  have hd : d.fst = v := (R.prevVertex_port_tail x).trans hx.2
  have hper : R.FourDartPeriod d := (R.next_period_eq_degree d).trans ((congrArg (fun u : V => G.degree u) hd).trans hDeg)
  have h0 : R.hubFace d 0 = p :=
    (R.faceDartClass_eq_iff.2 (R.preceding_reverse_edge_same_orbit x)).trans hx.1
  have hClose (i : Fin 4) (hTouch : R.ClassTouches p (R.hubFace d i)) :
      R.classFaceLength (R.hubFace d i) = 6 := by
    have hSizes := R.neutral_mixed_face_sizes hR hMin hNo3 hNo hZero (R.hubFace d i)
    rcases hSizes with h5 | h6 | h7
    · exact False.elim (R.no_two_touching_pentagon_classes hR (fun h => hNo (Or.inr (Or.inl h))) hp.1 h5 hTouch)
    · exact h6
    · exact False.elim (R.neutral_heptagon_avoids_dirty_pentagon hR hMin hNo3 hNo _
        h7 (hZero (Sum.inr _)) p hDirty hTouch)
  have h1 : R.classFaceLength (R.hubFace d 1) = 6 :=
    hClose 1 (h0 ▸ R.hubFace_touches_next hper 0)
  have h3 : R.classFaceLength (R.hubFace d 3) = 6 := by
    have hT : R.ClassTouches (R.hubFace d 3) (R.hubFace d 0) := R.hubFace_touches_next hper 3
    exact hClose 3 (R.classTouches_symm (h0 ▸ hT))
  let w := R.next.symm (R.vertexCorner q v)
  have hw : w.fst = v := (R.prevVertex_port_tail _).trans (R.vertexCorner_spec hq.2.1).2
  obtain ⟨i, hi⟩ := R.fourDart_covers hper (hw.trans hd.symm)
  have hiQ : R.hubFace d i = q := by
    unfold hubFace
    rw [hi]
    exact (R.faceDartClass_eq_iff.2 (R.preceding_reverse_edge_same_orbit (R.vertexCorner q v))).trans
      (R.vertexCorner_spec hq.2.1).1
  have hiL := congrArg R.classFaceLength hiQ
  have h2 : R.classFaceLength (R.hubFace d 2) = 5 := by
    fin_cases i
    · exact False.elim (hpq (h0.symm.trans hiQ))
    · have hn : (6 : ℕ) = 5 := h1.symm.trans (hiL.trans hq.1)
      omega
    · exact hiL.trans hq.1
    · have hn : (6 : ℕ) = 5 := h3.symm.trans (hiL.trans hq.1)
      omega
  have hSize (i : Fin 4) : R.classFaceLength (R.hubFace d i) = hubFaceSize i := by
    fin_cases i
    · exact (congrArg R.classFaceLength h0).trans hp.1
    · exact h1
    · exact h2
    · exact h3
  refine ⟨d, hd, hper, hSize, ?_⟩
  intro i
  have hdiff : v ≠ (R.fourDart d i).snd :=
    fun h => (R.fourDart d i).adj.ne ((R.fourDart_sameTail d i).trans (hd.trans h))
  have hOn (j : Fin 4) (hj : hubFaceSize j = 5)
      (hN : R.ClassHasVertex (R.hubFace d j) (R.fourDart d i).snd) : G.degree (R.fourDart d i).snd = 3 :=
    R.neutral_pentagon_other_vertices_cubic hR hMin hNo3 hNo hZero _ ((hSize j).trans hj) hv hdiff
      (hd ▸ R.hubFace_has_center hper j) hN
  have hNext (j : Fin 4) : R.ClassHasVertex (R.hubFace d j) (R.fourDart d (j + 1)).snd :=
    (R.classHasVertex_iff (R.hubFace_outgoing_class hper j) _).2 (R.faceContains_dart_head _)
  have hSame (j : Fin 4) : R.ClassHasVertex (R.hubFace d j) (R.fourDart d j).snd :=
    (R.classHasVertex_iff rfl _).2 (R.faceContains_dart_tail (R.fourDart d j).symm)
  fin_cases i
  · exact hOn 0 rfl (hSame 0)
  · exact hOn 0 rfl (hNext 0)
  · exact hOn 2 rfl (hSame 2)
  · exact hOn 2 rfl (hNext 2)

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles

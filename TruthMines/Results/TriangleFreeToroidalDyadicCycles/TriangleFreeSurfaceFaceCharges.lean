module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFacePorts

/-!
# Actual charge received by nonpentagonal faces

The receiving-slot inequality is combined with the cyclic detour
bounds at size seven and ten, and with the light-weight bounds at size
seven, nine, eleven and twelve. Only hexagons and saturated heptagons
can have nonnegative final charge among the nonpentagons.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (R : CyclicNeighbors G)

theorem incomingDirect_count_detours (hR : R.IsPolyhedral) (hNo8 : ¬ HasCycleLength G 8)
    (f : R.Face) (hMin : 3 ≤ R.classFaceLength f) (k : ℕ)
    (hk : k ≤ (R.incomingDirect f).card) : HasCycleLength G (R.classFaceLength f + 3 * k) := by
  classical
  let d := R.repFaceDart f
  have hSize : R.faceSize d = R.classFaceLength f := R.classFaceLength_of_class (R.repFaceDart_class f)
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hk
  let pick : G.Dart → Bool := fun e => decide (e.symm ∈ s)
  have hPick {e : G.Dart} : pick e = true ↔ e.symm ∈ s := by simp [pick]
  have hOn (e : G.Dart) (_ : e ∈ (R.faceCycleWalk d).darts) (h : pick e = true) :
      R.faceSize e.symm = 5 ∧ R.IsCubicFace e.symm := by
    have hSrc := ((R.mem_incomingDirect f e.symm).1 (hs (hPick.1 h))).1.1
    exact ⟨hSrc.1, (R.classCubic_iff_isCubicFace rfl).1 hSrc.2⟩
  have hS : ((R.faceCycleWalk d).darts.filter pick).toFinset = s.image SimpleGraph.Dart.symm := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, hPick]
    constructor
    · exact fun h => ⟨e.symm, h.2, e.symm_symm⟩
    · rintro ⟨w, hw, rfl⟩
      have he := ((R.mem_incomingDirect f w).1 (hs hw)).2
      have hC := R.faceDartClass_eq_iff.1 ((R.repFaceDart_class f).trans he.symm)
      obtain ⟨i, hi⟩ := R.exists_faceDart_of_sameCycle (d := d) (by omega) hC
      exact ⟨by rw [R.faceCycleWalk_darts, List.mem_ofFn]; exact ⟨i, hi⟩,
        by simpa only [SimpleGraph.Dart.symm_symm] using hw⟩
  have hSymm : Function.Injective (SimpleGraph.Dart.symm : G.Dart → G.Dart) :=
    (reverseDart (G := G)).injective
  have hCount : (R.faceCycleWalk d).darts.countP pick = k := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((R.faceCycleWalk_darts_nodup hR d).filter pick),
      hS, Finset.card_image_of_injective _ hSymm, hc]
  have h := R.clean_pentagon_detours_cycle hR hNo8 d (by omega) pick hOn
  rwa [hSize, hCount] at h

theorem heptagon_incomingDirect_bound (hR : R.IsPolyhedral) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.classFaceLength f = 7) : (R.incomingDirect f).card ≤ 2 := by
  by_contra! h
  have h16 := R.incomingDirect_count_detours hR (fun h => hNo (Or.inr (Or.inl h))) f (by omega) 3 h
  rw [hf] at h16
  exact hNo (Or.inr (Or.inr h16))

theorem decagon_incomingDirect_bound (hR : R.IsPolyhedral) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.classFaceLength f = 10) : (R.incomingDirect f).card ≤ 1 := by
  by_contra! h
  have h16 := R.incomingDirect_count_detours hR (fun h => hNo (Or.inr (Or.inl h))) f (by omega) 2 h
  rw [hf] at h16
  exact hNo (Or.inr (Or.inr h16))

theorem face_incoming_direct_zero_if_short (f : R.Face) (hf : R.classFaceLength f < 7) :
    R.incomingDirect f = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro x hx
  have hh := (R.mem_incomingDirect f x).1 hx
  have hSize := R.classFaceLength_of_class hh.2
  have h7 := hh.1.2
  omega

theorem face_incoming_semi_zero_if_short (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (h3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.classFaceLength f = 5 ∨ R.classFaceLength f = 6 ∨
      R.classFaceLength f = 7 ∨ R.classFaceLength f = 9) :
    R.incomingSemi (Sum.inr f) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro d hd
  have hh := (R.mem_incomingSemi (Sum.inr f) d).1 hd
  have hS := R.short_faces_do_not_receive_semitransfer hR d hh.1.1.1
    ((R.classCubic_iff_isCubicFace rfl).1 hh.1.1.2) hMin h3 hNo hh.1.2 hh.2
  tauto

theorem directGet_exact_if_light (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G) (f : R.Face)
    (hf : R.classFaceLength f = 7 ∨ R.classFaceLength f = 9 ∨
      R.classFaceLength f = 11 ∨ R.classFaceLength f = 12) :
    R.directGet (Sum.inr f) = ((R.incomingDirect f).card : ℤ) * 2 := by
  classical
  rw [R.directGet_eq_sum]
  calc
    _ = ∑ _d ∈ R.incomingDirect f, (2 : ℤ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hh := (R.mem_incomingDirect f d).1 hd
      have hs := R.classFaceLength_of_class hh.2
      unfold directValue
      split
      · next hOnly =>
        have hn := R.sole_long_receiver_not_7_9_11_12 hR d hh.1.1.1
          ((R.classCubic_iff_isCubicFace rfl).1 hh.1.1.2) hMin hNo3 hNo hh.1.2 hOnly
        exfalso
        rw [hs] at hn
        tauto
      · rfl
    _ = _ := by simp

theorem directGet_at_most_four (f : R.Face) :
    R.directGet (Sum.inr f) ≤ ((R.incomingDirect f).card : ℤ) * 4 := by
  classical
  rw [R.directGet_eq_sum]
  calc
    _ ≤ ∑ _d ∈ R.incomingDirect f, (4 : ℤ) := by
      apply Finset.sum_le_sum
      intro d _
      unfold directValue
      split <;> omega
    _ = _ := by simp

variable [DecidableEq V]

theorem nonpent_face_charge_before (f : R.Face) (hf : R.classFaceLength f ≠ 5) :
    R.dartFinalCharge (Sum.inr f) =
      24 - 4 * (R.classFaceLength f : ℤ) + R.directGet (Sum.inr f) + ((R.incomingSemi (Sum.inr f)).card : ℤ) := by
  have hSend := R.nonclean_face_sends_zero f (fun h => hf h.1)
  simp [dartFinalCharge, surfaceCharge, hSend.1, hSend.2, R.semiGet_eq_card]

theorem heptagon_final_charge (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G) (f : R.Face)
    (hf : R.classFaceLength f = 7) :
    R.dartFinalCharge (Sum.inr f) = 2 * ((R.incomingDirect f).card : ℤ) - 4 := by
  rw [R.nonpent_face_charge_before f (by omega), R.directGet_exact_if_light hR hMin hNo3 hNo f (Or.inl hf),
    R.face_incoming_semi_zero_if_short hR hMin hNo3 hNo f (Or.inr (Or.inr (Or.inl hf)))]
  simp [hf, mul_comm]
  omega

theorem nonpent_face_charge (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G) (f : R.Face)
    (hf : R.classFaceLength f ≠ 5) :
    R.dartFinalCharge (Sum.inr f) ≤ 0 ∧ (7 < R.classFaceLength f → R.dartFinalCharge (Sum.inr f) < 0) := by
  have hLen := R.classFaceLength_of_class (R.repFaceDart_class f)
  have hFmin := R.faceSize_at_least_five hR (R.repFaceDart f) hMin hNo3 (fun h => hNo (Or.inl h))
  have hF8 : R.classFaceLength f ≠ 8 := by
    intro h
    have hc := R.proper_face_has_boundary_cycle hR (R.repFaceDart f) (by omega)
    rw [hLen, h] at hc
    exact hNo (Or.inr (Or.inl hc))
  have hP := R.direct_semi_ports_bound hR hMin hNo3 hNo f
  have hG := R.nonpent_face_charge_before f hf
  have hW := R.directGet_at_most_four f
  have hCases : R.classFaceLength f = 6 ∨ R.classFaceLength f = 7 ∨ R.classFaceLength f = 9 ∨
      R.classFaceLength f = 10 ∨ R.classFaceLength f = 11 ∨ R.classFaceLength f = 12 ∨
      13 ≤ R.classFaceLength f := by omega
  rcases hCases with hn | hn | hn | hn | hn | hn | hn
  · rw [R.face_incoming_semi_zero_if_short hR hMin hNo3 hNo f (Or.inr (Or.inl hn))] at hG
    have hi := R.directGet_eq_sum f
    rw [R.face_incoming_direct_zero_if_short f (by omega), Finset.sum_empty] at hi
    simp [hG, hi, hn]
  · have hi := R.heptagon_incomingDirect_bound hR hNo f hn
    have hq := R.heptagon_final_charge hR hMin hNo3 hNo f hn
    omega
  · have hi := R.directGet_exact_if_light hR hMin hNo3 hNo f (Or.inr (Or.inl hn))
    rw [R.face_incoming_semi_zero_if_short hR hMin hNo3 hNo f (Or.inr (Or.inr (Or.inr hn)))] at hG hP
    simp only [Finset.card_empty, Nat.cast_zero] at hG hP
    omega
  · have hi := R.decagon_incomingDirect_bound hR hNo f hn
    omega
  · have hi := R.directGet_exact_if_light hR hMin hNo3 hNo f (Or.inr (Or.inr (Or.inl hn)))
    omega
  · have hi := R.directGet_exact_if_light hR hMin hNo3 hNo f (Or.inr (Or.inr (Or.inr hn)))
    omega
  · omega

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
